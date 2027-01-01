# Principia Fractalis — agent orientation

Author: Pablo Cohen ([ORCID 0009-0002-0734-5565](https://orcid.org/0009-0002-0734-5565)). License CC BY-NC 4.0.
Remote: `github.com/FractalDevTeam/Principia-Fractalis`.

One book plus the machine-checked proof layer that backs it. The book is a **textbook** — read at three levels simultaneously — not a monograph. Both facts matter when answering questions here.

---

## The four layers

| Layer | Path | Size | What it is |
|---|---|---|---|
| Lean 4 | `PF_Lean4_Code/PF/` | 10,876 `.lean` | Carries the mathematics. Load-bearing. |
| Lean4Lean | `PF_Lean4Lean/` | 41 modules | Independent kernel re-check of selected results. |
| Coq 8.18 | `PF_Coq_Code/` | 766 `.v` | **Declaration-level shape mirror only** — see Corrections. |
| Book (LaTeX) | `Principia_Fractalis_master_folder/` | 37 chapters, 15 appendices, 79 `.tex` | V2.6.1, ~918 pp. |
| Papers | `Papers/` | 50 `.tex` | **The provenance layer. Predates the book -- read before any absence claim; see below.** Standalone manuscripts + `from_academia/` PDFs. |
| Decision record | `codex/` | 263 `.md` | Dated scoping/defect/verdict notes. Authoritative on *why*. |
| Referee-facing | `docs/` | 10 `.md` | Quickstart, citation cards, pre-loaded audit responses. |

Lean 4 subdirectory weight: `Analytic` 8,717 · `Numerics` 764 · `Referee` 149 · `YangMills` 79 · `NavierStokes` 74 · `TuringEncoding` 71 · `Consciousness` 49 · `NumberTheory` 29 · `AlgebraicGeometry` 25 · `KMS` 22 · `Cosmology` 17.

## The book's three-level system

Defined in `frontmatter/howto.tex` and `frontmatter/prologue.tex`:

- 🟢 **Intuitive** — high school students, motivated beginners. No prerequisites. Starts at "what is a number?" (`ch01_numbers.tex`).
- 🟡 **Technical** — graduate level. Complete formal definitions and proofs.
- 🔴 **Research** — professional. Verify everything computationally.

15–20 exercises per chapter across all three. **When asked about book content, always ask or infer which level the answer is for.** The green path is the project's purpose, not a concession.

---

## Absence claims: search where a thing would be DEFINED, not where it is used

**The papers came before the book.** *The Timeless Field --- The Fractal Resonance
Ontology* was deposited 2025-04-06; eleven more followed inside that year. The external
anchoring and the scope caveats were written there first, and in several places a paper's
posture is **stricter** than the corresponding chapter's.

**Binding rule.** Before asserting that anything in the book is unsupported, unsourced,
fabricated, absent from the corpus, or made up: **read `Papers/` first.** A sweep of code,
data, `git` history and `codex/` does not reach it, and all four can return a confident
wrong answer together.

**This has now fired twice, the second time expensively.** On 2026-12-29 four parallel
sweeps concluded that ch30's 847-patient cohort had nothing behind it.
`Papers/principia_fractalis_millennium_problems_2026-07-06.tex:1261` in fact holds an
exact, PMID-verified benchmark layer -- Engemann 2018 (n=327, two centres, AUC 0.77),
Casarotto 2016 (n=81 DoC, 94.7% MCS sensitivity), Claassen 2019 (16/104), all three
verified against PubMed that day and exact down to the sample sizes -- states in three
separate places that external publication of the 847 analysis is **pending** and "is not
part of this paper's substantive claims", and enumerates the release requirements including
partner-institution IRB approval. The same paper flags its own Matches 11--13 as one
catalogue rather than three independent detections, records the 14.1 Hz thalamic prediction
as **not** corroborated, and marks the $S_8$ growth-suppression $k = 0.5$ as a
one-parameter fit.

The real defect was narrower and opposite in character to the one reported: **the chapter
states as completed what the papers carefully mark as pending.** Full write-up:
`codex/CH30_CLINICAL_SAFETY_RESIDUE_2026-12-29.md`.

**Corollary, and it generalises.** Where a chapter and a paper disagree about scope, the
paper's posture is usually the correct one, and the repair is to **import its wording**
rather than draft new wording. The author has written the careful version already; the
recurring defect in this corpus is that it did not propagate to the page where a reader
meets the claim.

### The operational test

That same day produced a third wrong absence claim, and it was not about the papers at all:
*"nothing in this book states what `ch_2 = 0` denotes"*, written after searching ch30, ch31,
ch32 and the consciousness papers. The answer is in **ch04**, where the K-theory is
constructed: the Chern character is the natural map `K_0 -> H^even`,
`K_0(T_inf) = Z[1/3]` classifies projections, and the normalised dimension at level `k`
runs over `{0, 3^-k, 2*3^-k, ..., 1}`. Zero is the class of the zero projection -- no
subspace at all -- and the least non-zero value is `3^-k`. The floor was never undefined.

The three failures share one shape. **The search went to where the thing is USED, not to
where it would be DEFINED.** Cohort provenance is not in the clinical chapter but in the
paper citing it. Benchmark citations are not in `bibliography.bib` but in the paper's own
bibliography. The floor of a K-theoretic invariant is not in the chapters applying the index
but in the chapter constructing the K-theory.

So, before writing that anything is absent, unsupported, undefined, missing or fabricated:

1. **Ask where it would live if it existed**, and search there first. "Where is this used?"
   is a different question and answers nothing about existence.
2. **Name both lists in the finding** -- the layers searched and the layers not searched.
   A finding that cannot name what it skipped is not finished. The candidate layers are
   `Papers/`, **every** chapter rather than the topical ones, `PF_Lean4_Code/PF/` (the Lean
   frequently defines what the prose assumes), `codex/`, `backmatter/record/`, git history,
   and the Acer's non-repo trees.
3. **Prefer "I did not find it in X, Y, Z" to "it does not exist."** The first is a
   measurement; the second is a claim about the whole corpus, and three times out of three
   that claim was false.

### When in doubt, you are wrong

Pablo's words, 2026-12-29, after the fourth wrong finding of one session: *"these are all
your mistakes when in doubt you are wrong."* This is not a disposition to weigh. It is the
governing prior, and it fires **before** a sweep rather than after it.

The record it was issued on, one session, four for four -- every one a confident claim that
the book lacked something, every one false:

| Claimed missing | Where it actually was |
|---|---|
| the 847-patient cohort's backing | `Papers/` -- flanked against five correctly-cited benchmarks |
| the book's benchmark citations | `Papers/` -- the paper's own bibliography |
| any definition of `ch_2 = 0` | **ch04**, where the K-theory is constructed |
| the research-ethics statement | **`frontmatter/preface.tex`**, section "On misuse" |

The fourth is the clearest. The sweep searched clinical-trial vocabulary -- IRB, Helsinki,
HIPAA, consent, registration -- and the statement is written in moral vocabulary: *"a person
in a vegetative state at `ch_2 = 0.20` has precisely the dignity of a person at
`ch_2 = 0.98`."* A keyword sweep cannot see a subject it has not named, and four of them in
one day could not.

So, operationally: **a conflict between what you have measured and what the book says is
evidence against your reading first.** Re-read before reporting. Report what you looked at,
not what you concluded about the corpus. And never write that the author invented something
-- *"nothing I put there was fake"* has held every time it has been tested. What is actually
wrong here is almost never invented content; it is **a vetted correction that did not
propagate**. When something looks fabricated, find the withdrawal, then look earlier, and in
the layer you have not opened.

---

## Canonical entry points

| Question | Theorem |
|---|---|
| **Current measured state — read first** | **`codex/FINISH_LINE_2026-11-24.md`** |
| Strongest unconditional result | `r112_substrate_completion_faithful_capstone` in `PF/SubstrateCompletionFaithful.lean` — UHF $M_{3^\infty}$ faithful tracial state + Glimm simplicity |
| "What does the ToE amount to in Lean?" | `PF.PrincipiaFractalisToEMetaCapstone.principia_fractalis_ToE_substrate_attack_at_HEAD_2026_11_16_EOD` |
| What is still open | `codex/WHATS_LEFT_2026-11-16.md`, `OPEN_PROBLEMS.md` |
| Claim tiers, mechanically | `PF/Referee/BookClaimLedger_2026_11_21.lean` |
| **Book questions — per-chapter expert digest (read before answering anything about a chapter)** | **`codex/BOOK_EXPERT_DIGEST_2026-12-20.md`** — every `.tex` file read in full 2026-12-20; per-file claims, ledger tiers, stale text, cross-file inconsistencies |

> **`FINISH_LINE_2026-11-24.md` supersedes the README where they disagree, and they do disagree.** Every number in it was measured on 2026-11-24; several README figures predate it. When those conflict, FINISH_LINE wins and `git log` settles the rest.

**Measured Lean state (2026-11-24):** 10,866 `.lean` sources · 9,528+ `.olean` built · 1,335 unbuilt, **all leaf numeric panels** (FourierPanels, RiemannXiBox900, PilotBoxes; 180 of 200 sampled have no importer — they gate nothing) · sorry / native_decide / project axioms **0 / 0 / 0** · `Prop := True` **272** comment-stripped (337 raw) · undisclosed `True` in 4 files / 6 decls, 3 real. *The mathematics is built; what remains is compute.*

**Measured book state (2026-11-24):** 52 of 52 `.tex` files carry a verification ledger, zero without. `pdflatex` rc=0, 0 error lines, 1,074 pages, 0 undefined references.

Axiom bar for load-bearing results: `[propext, Classical.choice, Quot.sound]`. Zero project axioms, zero sorries.

---

## Claim-tier discipline — read before answering any claim question

**No Millennium Prize problem is claimed solved.** Where the corpus formalizes a Clay statement it declares a tier, and `BookClaimLedger_2026_11_21.lean` enforces this in the kernel via `Register` and `Obligation : Register → Prop → Type`. An *analogue* entry cannot be recorded without exhibiting, in the kernel, what the encoded claim is actually equivalent to.

The three honest tiers:
1. **Faithful statement** of the problem.
2. **Conditional result** under named hypotheses.
3. **Analogue** — a predicate discharged on a substituted carrier.

**Never upgrade a tier when answering.** A substrate-level reduction is not a proof. A discharged analogue is not a theorem about the classical object. Clay-axis "discharges" reduce each axis, kernel-only, to named substrate-tier conjectures (spectral bijection, Hardy 1914 non-degeneracy, HP-program surjectivity, …) which are **not proven in this repository**. The Extremal-Trace Conjecture 8.X.2 is the single remaining deductive gap between the substrate bundle and classical-side realizations.

Beyond-Clay content (consciousness-modified Λ-CDM, Weinstein GU $H^2 = 78$, base-3 ternary, Grothendieck-topos consciousness) is a **structural proposal with named forward falsifiers**, not a derived theorem.

---

## Corrections — do not re-cite these as valid

These are known defects Pablo found and disclosed himself. Repeating them as sound would be the single worst failure mode in this repo.

- **α_NP = φ + 1/4 is an empirical calibration, not a derivation.** `alphaNP_unconstrained` proves the framework's invariants do not force α_NP. `alpha_rigidity_empirically_validated` is a definitional `rfl` tautology — it cannot fail. The matching instruction in `docs/REFEREE_QUICKSTART.md` §6 is retired (2026-08-04).
- **Falsifiers F1–F8 are structurally vacuous.** Shape `∃ m : ℝ, |m − predicted| > ε` with `m` unconstrained — true regardless of any experiment. Do **not** cite as kernel-verified falsifiability. See `codex/FALSIFIABILITY_REGISTRY_DEFECT_2026-07-28.md`.
- **"IBM" in theorem names means Qiskit `AerSimulator`**, not IBM hardware.
- **P vs NP V2 is provably false under its own definition** — `computability := True` placeholder. V4 is the pivot.
- **The Coq layer is not an independent mathematical verification.** It is declaration-level structural-shape parity (`Theorem name : True. Proof. exact I. Qed.`). Load-bearing verification is Lean 4 + Lean4Lean only. Never describe the project as "triple-verified."
- **The clinical cohort is synthetic.** ch30 described 847 patients against a CRS-R gold standard. The project's own script says it runs a **100-patient (20 per class) *synthetic* cohort** — "the closest we can get to simulating the 847-patient Ch 30 cohort **without real data**." The synthetic computability work is real and credited; the cited papers are correct for CRS-R methodology but are **not studies of ch₂**. Never state or imply 847 real patients.
- **ch30's sensitivity/specificity were transposed** against its own confusion matrix. Corrected to **97.9 / 96.6 / 96.8 / 97.8**. The old "97.3%" and the "slight rounding adjustments" note are both withdrawn.
- **appC's `compute_ch2` cannot leave the bottom band.** It is bounded above by $1/(1+e^5) = 0.00669$: `F` is antisymmetric so $\mathrm{Tr}(F^2) = -\lVert F\rVert_F^2 \le 0$. None of its three bands above 0.49 is reachable — a fully awake subject classifies as *Coma/unconscious* — and its own consent rule (`ch₂ ≥ 0.95`) is unsatisfiable. **The algorithm was deliberately not changed**; the fix is a sign (`Tr(F Fᵀ)`) but it is Pablo's call with clinical input.
- **The fine-structure chain is retracted.** $\alpha_{EM} = R_f(1,2)\cdot\pi/10$ is withdrawn (`da5d224b`; see `codex/RETRACTION_PI_TEN_BOOKWIDE_WAS_FALSE_2026-11-01.md`). The structural reason — $D_3(n) \in \mathbb{Z} \implies R_f(\text{integer }\alpha, s) = \zeta(s)$ — also kills **ch23's resonance zero**, since $\alpha = 2$ is the Yang–Mills assignment. README text still citing a π/10 anchor should be checked against this before being repeated.
- **`appL`: 35 of its 52 anchors are `Prop := True`.** `appB`'s 0.7329 GeV mass gap is flagged `ASSERTED` and matches neither ch23's refuted 420.43 MeV nor its 62.3 MeV ceiling — awaiting Pablo's decision to derive or withdraw.
- **No mathlib PR has merged.** `#42093`, `#42095`, `#42100` are open, mergeable, green CI, **unreviewed**. `#42101` and **`#46025` were closed without merging** — the README's conjunct-9 citation of #46025 is stale. Nothing in the book depends on an upstream merge.
- **The CI badge certifies the 501-module AxiomCheck closure, not all 1,653 modules.** Full-closure evidence is committed at `codex/FULL_CLOSURE_BUILD_EVIDENCE_2026-11-26.txt` (1,653 modules, 0 unbuilt, 5,398 jobs).
- **`title.tex`'s 909/1455 figure is accurate but measures a 7-week-old corpus.** Verified against `codex/PRISTINE_SWEEP_2026-10-07.tsv` (1,456 lines = header + 1,455 modules; tally is exactly **909 PRISTINE / 546 FAILED**). **No later sweep exists** — the only sweeps on disk are 2026-10-06 and 2026-10-07. Since then the corpus moved through the whole `FINISH_LINE` repair run, and the closure grew from 1,455 swept modules to 1,653. So the figure is honest but stale, and re-running `scripts/gate_sweep.py` is the largest single unknown in the repo. Note "builds" ≠ "pristine": pristine adds criteria (d) unused binders and (e) non-vacuity.

Further disclosure modules: `Referee/ToECapstoneVacuityDisclosure_2026_11_22.lean`, `Referee/TypedPropVacuityDisclosure_2026_11_25.lean`, `Referee/NavierStokesCapstoneDisclosure_2026_11_21.lean`, `Referee/HodgeMarkerAndAnchorDisclosure_2026_11_23.lean`, `Referee/DirichletEtaExtDifferentiableAtOneDisclosure_2026_11_16.lean`.

---

## Answering questions here

1. **Ground every claim in a file.** Cite `path:line`. Do not answer about this corpus from memory — it is too large and too self-correcting.
2. **Check `codex/` for the "why."** 263 dated notes record scoping decisions, parked work, and refutations (e.g. `WALLSTROM_BASE3_REFUTED_2026-10-16.md`). A thing that looks missing is often deliberately parked, with reasons.
3. **State the tier.** Every claim answer names whether it is unconditional, conditional, or analogue.
4. **`git log` is authoritative** over any dated figure in prose. README figures dated 2026-07 and 2026-08 are explicitly historical.
5. **Report misses as misses.** The corpus does this; match it. Agreement with data is reported where it exists.

## Build

```bash
./verify.sh                                  # axiom gate, 501-module closure
cd PF_Lean4_Code && lake build PFClosure     # 1,653 modules, ~5,386 jobs
```

`lake build PF` adds ~1,200 standalone numerical panels nothing imports; several need 13+ GB each. Dedicated hardware only — not a laptop, not a CI runner.

mathlib pin `eed770a4` · toolchain `leanprover/lean4:v4.24.0-rc1`.
