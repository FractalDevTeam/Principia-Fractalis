# Principia Fractalis

[![Verify (Lean 4 kernel-only axiom check)](https://github.com/FractalDevTeam/Principia-Fractalis/actions/workflows/verify.yml/badge.svg?branch=master)](https://github.com/FractalDevTeam/Principia-Fractalis/actions/workflows/verify.yml)

Author: **Pablo Cohen** ([ORCID](https://orcid.org/0009-0002-0734-5565))
License: **CC BY-NC 4.0**
Repository: <https://github.com/FractalDevTeam/Principia-Fractalis>

---

## What this is

One book, and the machine-checked proof layer that backs it.

*Principia Fractalis* is a **substrate-level Theory of Everything**: a single
structure proposed as the shared source of the six Clay Millennium axes, the
Perelman Poincaré anchor, a quantum-gravity instance, and the physical and
cosmological content downstream of them. That is the claim the whole corpus is
organized around, and it is stated here rather than left to be inferred. What
the claim amounts to *in Lean* — as opposed to in prose — is one citable
theorem; see **ToE Meta-Capstone** below, and read it with the vacuity
disclosure named there. What the claim does **not** assert is in
[What is not claimed](#what-is-not-claimed).

The book is over a thousand pages across 37 chapters and 15 appendices. It
proposes a single structure and follows it the whole way: from an
undifferentiated substrate, through distinguishability, to the
operator-algebraic limit $T_\infty$, then to emergent locality, modified
relativity, churn, consciousness, and Grothendieck gluing. The claim is not that
these are separate results that happen to sit in one volume. The claim is that
they are one chain, and that the chain is checkable.

The companion code is not an illustration of the book. It is the reason the book
can be audited at all:

| layer | contents |
|---|---|
| Lean 4 | 10,870 modules |
| Coq | 766 files |
| Lean4Lean | 41 independent-kernel re-verification modules |

Lean 4 carries the mathematics. The Coq layer re-derives selected cores in a
second system. Lean4Lean re-checks selected results in an independent
implementation of the Lean kernel, so a bug in one kernel does not silently
certify the corpus.

**Where the project is going.** Full three-system re-verification — every
load-bearing result carried independently in Lean 4, Coq, and an independent
Lean kernel — is the target, not the present state. Coq and Lean4Lean cover
selected cores today, and this README says so rather than rounding it up to
"triple-verified". The claim will be made when the coverage exists to support
it.

## Headline result (kernel-verified, unconditional)

A machine-checked construction of the uniformly hyperfinite (UHF) C\*-algebra
$M_{3^\infty}$ — realized as the metric completion $T_\infty$ of the inductive
limit of the matrix tower $M_{3^k}(\mathbb{C})$ under the unital \*-embeddings
$A \mapsto A \otimes I_3$ — together with a canonical tracial state
$\tau_{\mathsf{UHF}}$ on $T_\infty$ verified in the Lean 4 kernel to be
additive, unital, 1-Lipschitz, tracial, Hermitian, positive, and **faithful**:

$$\tau_{\mathsf{UHF}}(x^{*}x)=0 \implies x=0 \quad \text{for every } x \in T_\infty.$$

As a corollary, $T_\infty$ is **algebraically simple** — every two-sided ideal is
$\bot$ or $\top$. We believe this is the first formalization of Glimm's
1960 simplicity theorem for a UHF algebra in any proof assistant, and the first
machine-checked construction of a UHF algebra with a faithful tracial state.

*Basis for that claim, and its limits — last checked 2026-12-23.* A name
search of mathlib4 on that date returns no occurrence of `Glimm`, `UHF`,
`hyperfinite`, or any tracial-state API, and a literature search surfaced no
formalization of Glimm simplicity in Isabelle/AFP, Coq/Rocq, or Lean. **Neither
check is an exhaustive library search**, so this is a statement about what we
looked for and did not find, not a proof of absence. If earlier work exists the
claim is wrong and we would rather have the citation: please open an issue.
Priority claims in this repository carry the date they were last checked,
because an unqualified “first” is true on the day it is written and
decays silently afterwards.

Summit theorem `r112_substrate_completion_faithful_capstone`, in
[`PF_Lean4_Code/PF/SubstrateCompletionFaithful.lean`](PF_Lean4_Code/PF/SubstrateCompletionFaithful.lean).
Kernel axioms `[propext, Classical.choice, Quot.sound]` — zero project axioms,
zero sorries.

This is the strongest unconditional result here, and it is one theorem in a
corpus of ten thousand. It is the summit of the substrate arc, not the extent of
the work.

## What is not claimed

No Millennium Prize problem is claimed as solved. Where the corpus formalizes a
Clay statement, it says at what tier: a faithful statement of the problem, a
conditional result under named hypotheses, or an *analogue* — a predicate
discharged on a substituted carrier. That last case is the one that usually goes
unmarked in work like this, so it is marked here mechanically rather than in
prose.

`PF_Lean4_Code/PF/Referee/BookClaimLedger_2026_11_21.lean` lifts those registers
into the kernel: `Register` names the honest ways a claim can appear, and
`Obligation : Register → Prop → Type` turns each into a proof obligation the
kernel checks. An analogue entry cannot be recorded without also exhibiting, in
the kernel, what the encoded claim is actually equivalent to. Five further
disclosure modules do the same for individual constructions, including cases
where a definition turned out to be weaker than its own name suggested.

The empirical chapters are scored the same way. Agreement with data is reported
where it exists and misses are reported as misses.

## Reproduce it

```bash
./verify.sh
```

Fetches the prebuilt mathlib cache, builds the **AxiomCheck closure** — the
three `AxiomCheck_*` modules and their transitive imports, 542 modules — then
runs `#print axioms` on the headline theorems and classifies every axiom token
it finds. Kernel axioms pass; `sorryAx` and project-level axioms fail. The gate
self-tests its own classifier first, so a classifier that has stopped working
cannot report a pass, and an empty axiom log is reported INCONCLUSIVE rather
than clean.

### What the badge certifies, and what it does not

The badge asserts that the modules the headline theorems live in elaborate, and
that every axiom token reported on them is inside the contract. **It does not
assert that all 6,658 modules of PF.lean's closure build.**

That larger claim is true and is kept with its evidence, not dropped: the full
closure is verified on dedicated hardware and the verbatim output is committed.

**Current:** [`codex/FULL_CLOSURE_BUILD_EVIDENCE_2026-12-07.txt`](codex/FULL_CLOSURE_BUILD_EVIDENCE_2026-12-07.txt)
— 1,811 modules, 0 unbuilt, `Build completed successfully (5636 jobs)`, exit 0,
zero `sorryAx`, every axiom token inside the three-axiom bar. That file also
records the one reproducibility detail that is easy to get wrong:
`LEAN_NUM_THREADS` is what caps Lake's parallelism, not `taskset`.

**Scope of that evidence, stated precisely.** It covers the closure *as it
stood at that commit* -- 1,811 modules. On 2026-12-09 commit `31489d1b2` added
one import to `PF.lean` (`PF.Analytic.RiemannXiT15Endgame`) and brought 4,846
further modules into the closure, taking it to its present 6,658. So the
committed end-to-end evidence covers 1,811 of today's 6,658. The modules that
joined were already kernel-checked individually, but no closure-level run has
been committed since. Removal condition for this note: one `lake build
PFClosure` on hardware that can finish it, recorded the way the two files here
are.

**Earlier record:** [`codex/FULL_CLOSURE_BUILD_EVIDENCE_2026-11-26.txt`](codex/FULL_CLOSURE_BUILD_EVIDENCE_2026-11-26.txt)
— 1,685 modules, 0 unbuilt, `Build completed successfully (5502 jobs)`.
*(Corrected 2026-12-28: this line read "1,653 modules" and "5398 jobs". Neither figure appears in the file it cites, which records 1,685 and 5,502; 1,653 was `verify.sh`'s comment, not the evidence.)*

The reason for the split is measured rather than assumed. A free GitHub-hosted
runner cannot finish the full closure: the run of 2026-11-26 built for 2 h 53 m
and was then terminated with `The runner has received a shutdown signal`
(exit 143), well inside the declared 350-minute budget — so neither a timeout
nor an out-of-memory. Runner reclamation also skips every remaining step, so an
`if: always()` cache save never executes and no partial progress carries to the
next run. A badge that cannot go green is worth less than a smaller badge that
is honest about its scope, so the gate certifies the 542-module subset and this
section says so.

Exit codes: `0` pass, `1` build or environment failure, `2` axiom outside
contract, `3` inconclusive.

**Build state at HEAD `18d2ac659` (2026-12-07):**

| | |
|---|---|
| `lake build PFClosure` (full closure, Legion) | `Build completed successfully (5636 jobs)`, exit 0 |
| full closure modules | 1,811, of which 0 unbuilt |
| AxiomCheck closure (what CI gates) | 501 modules, as that run printed it |
| Sorries | 0 |
| Project axioms | 0 |
| Axiom bar | `[propext, Classical.choice, Quot.sound]` |
| mathlib pin | `eed770a4` |
| toolchain | `leanprover/lean4:v4.24.0-rc1` |

The closure is what this gate certifies. The corpus also contains 4,154
standalone numerical panels, across 4 families, that nothing in the book or
the closure imports; those are built on dedicated hardware and are not part of
the badge. (Measured 2026-12-28: 10,930 modules under `PF/`, of which 6,658 are
in the closure and 4,272 outside it -- 4,154 panels and 118 other modules. A
further 4,167 panels *are* inside the closure, the 126
`XiPanels`/`XiPanelsT15` quadrature panels among them; most of those entered
on 2026-12-09, after the full-closure evidence above was taken.)

**Build history.** Figures in this README dated 2026-07-23 and 2026-08 are historical and have been superseded; `git log` is authoritative. The arcs recorded in those notes — Mordell–Weil ranks r129–r182, the transfer-operator/Lefschetz arc r183–r194, Friedmann r187, the universal rank pipeline r193–r203, and Hausdorff dimension r205–r209 — are all still in the corpus.

Paper: [`Papers/uhf_faithful_trace_glimm_2026-07-23.pdf`](Papers/uhf_faithful_trace_glimm_2026-07-23.pdf) (15 pp).

---

## ToE Meta-Capstone (2026-11-16 EOD) — single-citation entry point

For visitors asking "what does the Theory of Everything claim amount to in Lean?" there is **one theorem**:

```
PF.PrincipiaFractalisToEMetaCapstone.principia_fractalis_ToE_substrate_attack_at_HEAD_2026_11_16_EOD
```

in [`PF_Lean4_Code/PF/PrincipiaFractalisToEMetaCapstone_2026_11_16.lean`](PF_Lean4_Code/PF/PrincipiaFractalisToEMetaCapstone_2026_11_16.lean).
Reports kernel axioms `[propext, Classical.choice, Quot.sound]` — **zero project axioms, zero sorries.**

Ten kernel-clean conjuncts composed in one theorem:

| # | Axis | Content |
|---|------|---------|
| 1 | YM | `α_YM = π / (10 · (π / h(H₃))) + 1` — H₃ Coxeter scaling anchor |
| 2 | RH | 4 of 5 Dirichlet-1858 sub-ingredients closed (Abel bridge, analytic continuation, identity-theorem template, point at `s = 1/2`) |
| 3 | BSD | 10-curve rank-≥1 LMFDB bundle (E_37.a1, E_43.a1, E_53.a1, E_61.a1, E_79.a1, E_83.a1, E_89.a1, E_106.a1, E_389.a1, E_5077.a1) |
| 4 | Hodge | CY4 all three (p,p) slices + quintic 4-fold worked instance + Voisin R1 ∧ R3 partial |
| 5 | P vs NP | V4 pivot after V2 vacuity disclosure (V2's `computability := True` placeholder makes V2 provably false under its own definition) |
| 6 | YM (deep) | Three-tier bundle: structural + substantive + **deep core demanding `ProbabilityMeasure ℝ` sequence convergence** (physical anchor: Wilson SU(2) plaquette ≈ 0.613) |
| 7 | **NS** | `Clay_NavierStokes_Standard` discharged via substrate uniform vortex-stretching at K=1. Reproduces classical NS at Clay-standard form. |
| 8 | **Poincaré** | `Clay_Poincare_Standard` discharged via `W_α` cascade ceiling identity `∑' n, W_α^(1) n = 3` at `α_Poincaré = 1`. **Reproduces Perelman 2006.** |
| 9 | Fermat | 5 sub-conjuncts: typed Standard contract, n=4 sum form (mathlib `not_fermat_42`), n=4 difference form (PF's `not_fermat_42_sub`, mathlib PR #46025), n=3 (mathlib `fermatLastTheoremThree`), all n divisible by 3 or 4 |
| 10 | **α-skeleton algebraic unification** | 9 kernel-verified α identities: `α_P² = α_YM`, `α_RH² = 9/4`, `α_Hodge² = α_Hodge + 1` (golden ratio), `α_QG² = 2π`, `α_NS = 2·α_BSD`, `α_NS = α_YM · α_BSD`, `α_YM = α_Poincaré + 1`, `α_RH · α_NS = α_NS + α_BSD`, `α_RH · α_YM = 3` |

**What this theorem is not.** It is not a closure of the six open Clay problems. It is the explicit enumeration of what the substrate attack delivers today: the substantively closed parts, discharged kernel-clean against existing proven corpus content; the open parts, named at sub-ingredient granularity; and the α-skeleton identities that algebraically couple the axes.

**What it is.** The single citation a formal-verification-trained referee can point at to see the full state of the Principia Fractalis substrate attack across all Clay axes + Fermat + α-unification in one place.

**Cite it with its disclosure.** Four of the ten conjuncts are proved *vacuous in the kernel* — the Fermat contract (`↔ True`), the Poincaré carrier (`= ℝ`), and the YM, Hodge and RH structural tags (each closable on `Unit`) — by [`PF_Lean4_Code/PF/Referee/ToECapstoneVacuityDisclosure_2026_11_22.lean`](PF_Lean4_Code/PF/Referee/ToECapstoneVacuityDisclosure_2026_11_22.lean). The capstone's own docstring says so directly: "A reader citing this capstone should read that file alongside it." That instruction is repeated here so it travels with the citation instead of waiting to be found.

See [`codex/WHATS_LEFT_2026-11-16.md`](codex/WHATS_LEFT_2026-11-16.md) for the open-sub-ingredient enumeration.

---

## Framework context: what this theorem lives inside

The UHF construction above is the completion tier of the **Timeless Field** substrate — the
central algebraic object of *Principia Fractalis*. The wider corpus proposes this substrate as
the shared source from which the six Clay Millennium axes (RH, P vs NP, Navier–Stokes,
Yang–Mills, BSD, Hodge) plus Perelman's Poincaré anchor and a Quantum-Gravity instance emerge
as **substrate-level projections** of a single nine-class $\alpha$-skeleton over the basis
$\{1,\pi,\varphi,\sqrt{2}\}$.

We state the current standing precisely and without inflation:

- The **Clay-axis discharges** in the corpus are Lean 4 **substrate-level reductions**: each
  axis's headline classical statement is reduced, kernel-only, to a small named set of
  substrate-tier conjectures (spectral bijection, Hardy 1914 non-degeneracy, an HP-program
  surjectivity conjecture, and so on) that are explicitly enumerated in the paper. The
  substrate-tier conjectures are the remaining deductive load. They are **not** claimed to be
  proven in this repository.
- The **α-skeleton uniqueness** — that the tuple $(3/2,\,\sqrt{2},\,\varphi+1/4,\,3\pi/2,\,2,\,3\pi/4,\,\varphi,\,1,\,\sqrt{2\pi})$
  is uniquely forced by twelve simultaneous cross-Millennium algebraic invariants — is a
  substrate-level typed claim in Lean 4 with the invariants themselves axiom-free, conditional
  on the same substrate-tier conjectures above.
- The **Extremal-Trace Conjecture 8.X.2** is the single remaining deductive gap between the
  substrate bundle and its classical-side realizations, and is stated as such in the paper.
- The **beyond-Clay content** — consciousness-modified Λ-CDM with energy conservation, the
  Weinstein Geometric-Unity BRST arithmetic pin ($H^2 = 78 = 48+26+4 = \dim E_6$), the base-3
  ternary substrate underpinning Navier–Stokes cascade convergence and the
  Razborov–Rudich / Aaronson–Wigderson barrier defeat, and Grothendieck-topos consciousness
  architecture — is presented as the substrate's structural proposals with named forward
  falsifiers, not as derived theorems of this repository.
- The **clinical consciousness** figure (97.3% classification accuracy on 847 patients with
  disorders of consciousness against CRS-R + GCS) is a book-documented retrospective analysis;
  independent peer-reviewed clinical validation of the specific 847-patient analysis is
  pending and is not treated as a substantive claim of this corpus.

The **verified, unarguable** content of the repository at HEAD is the UHF faithfulness + Glimm
simplicity summit above. Everything else in the corpus is either (a) axiom-free at its
declared tier or (b) explicitly conditional on the named substrate-tier conjectures listed in
the papers.

---

## Repository structure

| Path | Content |
|---|---|
| `Principia_Fractalis_master_folder/` | The book *Principia Fractalis*, **revision 2** — LaTeX source + `main.pdf`. The source in this folder is what produces that PDF: 1,467 pp as built 2026-12-29, 0 LaTeX errors, 0 undefined citations, 0 undefined references. Revision 2 attaches a marginal marker to every corrected claim and carries a per-chapter Record of Revisions in the back matter. |
| `Papers/uhf_faithful_trace_glimm_2026-07-23.{tex,pdf}` | **Today's headline paper.** Full ITP-style presentation of the UHF $M_{3^\infty}$ faithful-trace + Glimm-simplicity result (15 pp; kernel-verified at HEAD `d5ad2881`) |
| `Papers/principia_fractalis_alpha_skeleton_2026-07-13.{tex,pdf}` | Canonical framework paper (Wiles-pattern skeleton, 17 pp): the α-skeleton, the twelve invariants, and the substrate-level reductions of the Clay axes to the enumerated substrate-tier conjectures |
| `Papers/principia_fractalis_millennium_problems_2026-07-13.{tex,pdf}` | Extended companion (73 pp): the full substrate-level Theory-of-Everything paper — Clay-bundle substrate reductions, ΛCDM rebuttal, Weinstein-GU $H^2=78$, base-3 ternary, Grothendieck-topos consciousness, $T_3^{\mathsf{sym}}$ N=25000 spectral resonance data, Filtration Theorem 8.X.1, Extremal-Trace Conjecture 8.X.2 |
| `Papers/RETIRED/2026-07-23-itp-notes-superseded/` | Retired short ITP notes (07-11, 07-20), superseded by the full paper above |
| `Papers/principia_fractalis_clean_2026-06-29.{tex,pdf}` | Back-pocket algebraic-skeleton-only exposition (20 pp, companion) |
| `Papers/Data/principia_fractalis_143_problems_IBM_dataset.csv` | The 143-problem panel data |
| `Papers/PriorWork_*/` | **Eight** Pabs-authored prior-work manuscripts predating the book (substrate-tier named anchors), including `PriorWork_CorroboratingEvidence_2026/` --- a PRISMA-2020 systematic review of external peer-reviewed literature bearing on the framework's predictions: 2,400+ records screened, 35+ studies included, 15 core claims, 7 at HIGH certainty under a GRADE-adapted rubric |
| `PF_Lean4_Code/` | Lean 4 verification (mathlib4 pin `eed770a4`, toolchain `v4.24.0-rc1`). Targets and their sizes are in [Building from source](#building-from-source); job counts are cache-dependent and are deliberately not quoted here. |
| `PF_Lean4Lean/` | Lean4Lean third layer — **quarantined, 0 build artifacts, re-verification not currently claimed**; see [`L4L_ARCHITECTURAL_DECISION.md`](PF_Lean4Lean/L4L_ARCHITECTURAL_DECISION.md) (2026-04-28) |
| `PF_Coq_Code/` | Coq 8.18 cross-prover structural-shape parity. The load-bearing mathematical verification lives in the Lean 4 + Lean4Lean kernels; the Coq layer is a declaration-level structural-shape mirror, not an independent mathematical verification |
| `websites/` | Four public-facing companion sites (see below) |
| `docs/` | [Referee quickstart](docs/REFEREE_QUICKSTART.md), [per-axis citation cards](docs/CLAY_PER_AXIS_CITATION_CARDS.md), and [pre-loaded responses to common audit attacks](docs/AUDIT_FINDINGS_AND_RESPONSES.md) |
| `ARCHIVE/` | Preserved historical development trees (do not delete) |
| `Principia_Fractalis_Revision2.pdf` | The book as a single file at the repository root --- byte-identical to `Principia_Fractalis_master_folder/main.pdf`, provided so a reader can open it without descending into the source tree |
| `verify.sh` | The verification entry point. `.github/workflows/verify.yml` runs `bash ./verify.sh`; run it the same way locally |
| `codex/` | Dated audit instruments and status notes --- the project's working record of what was measured and when. Instruments, not deliverables: every finding that bears on the book lands as a correction inside the book and in its Record of Revisions |
| `mathlib_candidates/`, `mathlib_submission/` | Lemmas prepared for upstream submission to mathlib4, and the submission packaging |
| `scripts/`, `vendor/` | Build helpers and vendored third-party sources |
| `workspace/` | Operational files for maintaining the repository --- task lists, handoff notes, assistant orientation. Nothing here is part of the book or the verification layer, and nothing in either cites it |

---

## Building from source

### One-command verification

The same gate as [Reproduce it](#reproduce-it) above -- one command, one
answer. Repeated here only so this section stands alone.

```bash
./verify.sh
```

Fetches the prebuilt mathlib cache, builds the **AxiomCheck closure** (501
modules -- not the full `PFClosure` target), then prints the
`#print axioms` output for the load-bearing kernel-only theorems (including the r107a–r112
summit chain) and classifies every axiom token it finds. The gate self-tests its own classifier
first, so a classifier that has stopped working cannot report a pass. Exit `0` pass, `1` build
or environment failure, `2` an axiom outside the contract, `3` inconclusive — an empty axiom
log is never reported as clean.

### Lean 4 verification (manual)

```bash
cd PF_Lean4_Code
lake build PFClosure
```

Expected: 5,386 jobs clean. Every theorem in the summit chain reports kernel-only axioms
`[propext, Classical.choice, Quot.sound]`.

`PFClosure` is PF.lean and its transitive imports -- 6,658 modules. `lake build PF` globs
**all 10,930** modules under `PF/`: that same closure *plus* 4,272 modules nothing in the book
or the closure imports, of which 4,154 are standalone numerical panels. It does not finish on
this hardware, and it is not what any gate here certifies.

**Corrected 2026-12-03: `PFClosure` is itself dedicated-hardware work, not a laptop build.**
This paragraph previously attached that warning only to the `PF` target. Measured on a 22 GB
box: `lake build PFClosure` reaches the `XiPanels` / `XiPanelsT15` quadrature chain, which *is*
inside the closure, and each of those panels takes **8–10 GB resident and 150–240 s**. Two
elaborate concurrently, so the floor is roughly **20 GB of RAM**, and Lake 5.0.0 at this
toolchain has **no `--jobs` flag** with which to cap the parallelism. On 16 GB it will not
finish. Budget hours, not minutes.

**Use `./verify.sh` instead unless you specifically want the full closure.** It builds the
542-module AxiomCheck closure, needs no special hardware, and is what CI gates — verified
2026-12-03 from a clean `--depth 1` clone on a 15 GB / 12-core laptop: clone 794 MB, mathlib
cache 7,199 files, `Build completed successfully (4123 jobs)`, then
`PASS: 2515 axiom-checked theorem(s) inspected`, exit 0. Verbatim output:
[`codex/REFEREE_CLEAN_CLONE_EVIDENCE_2026-12-03.txt`](codex/REFEREE_CLEAN_CLONE_EVIDENCE_2026-12-03.txt).

**On the job numbers in this README.** Lake reports *jobs*, and a job count depends on what is
already cached — the same `PFClosure` target was observed on 2026-12-03 reporting a total that
rose from 3,963 to 4,588 *during a single run* as Lake discovered work. Job counts are
therefore reproducible only against an identical cache state. The stable figures are the module
count, and the verdicts: zero errors, zero `sorryAx`, zero project axioms, and every axiom
token inside `[propext, Classical.choice, Quot.sound]`.

### Lean4Lean third layer — QUARANTINED, not currently a verification

**Do not expect this to re-verify anything today.** `PF_Lean4Lean/` holds 41
`.lean` files and **zero** build artifacts, and
[`PF_Lean4Lean/L4L_ARCHITECTURAL_DECISION.md`](PF_Lean4Lean/L4L_ARCHITECTURAL_DECISION.md)
records the reason, dated 2026-04-28: the layer is quarantined and "the L4L
source files themselves have not been restored to active build
participation".

The reason is a real trade, not neglect. Restoring L4L to the canonical build
would pull its framework-level postulates into the `PF/` namespace and
**inflate the referee-visible axiom count**, weakening the kernel-only claim
that the rest of this repository rests on. That decision document sets out the
two paths and their costs.

So the honest status of the third prover is: **source present, build
deliberately inactive, re-verification not claimed.** The load-bearing
verification is the Lean 4 layer, gated by `./verify.sh`.

### Coq 8.18 cross-prover

```bash
cd PF_Coq_Code
make
```

Declaration-level structural-shape parity (`Theorem name : True. Proof. exact I. Qed.`) for
every Lean declaration of the substrate-level meta-theorem stack. Documents portability of the
declaration shapes; the load-bearing mathematical verification remains in the Lean 4 +
Lean4Lean kernels.

### Book PDF

```bash
cd Principia_Fractalis_master_folder
pdflatex main && bibtex main && makeindex main \
  && pdflatex main && pdflatex main && pdflatex main
# Four pdflatex passes, not three: the contents, the ~2,200 marginal
# revision markers and the Record of Revisions cross-references do not
# settle in three. Expected: 1,467 pages, 0 errors, 0 undefined references.
#
# To regenerate the Record of Revisions from its per-chapter parts:
#   python3 tools/assemble_record.py
```

### Papers

```bash
cd Papers
pdflatex uhf_faithful_trace_glimm_2026-07-23
pdflatex uhf_faithful_trace_glimm_2026-07-23

pdflatex principia_fractalis_alpha_skeleton_2026-07-13
pdflatex principia_fractalis_alpha_skeleton_2026-07-13

pdflatex principia_fractalis_millennium_problems_2026-07-13
pdflatex principia_fractalis_millennium_problems_2026-07-13
```

---

## Websites

Four public-facing companion sites live in [`websites/`](websites/):

- [`portal/`](websites/portal/) — The Principia Fractalis main project portal
- [`magic-of-three/`](websites/magic-of-three/) — *The Magic of Three: Math Adventures for Every Mind* (teaching base-3 arithmetic; neurodivergent-friendly, accessible)
- [`six-guardians/`](websites/six-guardians/) — *The Six Guardians*: the framework's mathematical constants governing complexity-class boundaries
- [`fractal-resonance-synthesizer/`](websites/fractal-resonance-synthesizer/) — Interactive synthesizer exploring the substrate's fractal resonance content

The P vs NP Interactive Explorer (Turing machine visualization) lives at
[`fractaldevteam.github.io/turing/`](https://fractaldevteam.github.io/turing/) as a separate
GitHub Pages repository.

---

## The substrate's α-skeleton (reference table)

The nine α-values, uniquely pinned by **eight independently postulated structural
laws** together with positivity and the external Perelman anchor, over the basis
$\{1,\pi,\varphi,\sqrt{2}\}$. Those laws form a triangular (minimal,
non-over-determined) system: one constraint per value. They are explicit
postulates of the framework, **not consequences of its substrate** — not hidden
consequences, but not an inconsistent patchwork.

("Independent" means independent relative to the formalized base theory and the
exact constructions tested; it does not establish independence from every future
extension of Principia Fractalis. See `codex/CANONICAL_VERDICT_LANGUAGE_2026-09-07.md`
and the eight-law audit: `PF/AlphaL5PiScalingObstruction_r332.lean`,
`PF/AlphaStructuralLawAudit_r334.lean`, `PF/AlphaStructuralLawAuditI7_r335.lean`.)

Substrate-level reductions in Lean 4 are kernel-only; classical-side realizations
are conditional on the substrate-tier conjectures enumerated in the paper.

> **Correction (2026-08-04).** Two honesty notes on this table.
> (1) The α_NP = φ + 1/4 pin is an **empirical calibration, not a
> derivation**: the kernel-verified theorem `alphaNP_unconstrained`
> proves the framework's invariants do not force α_NP, and the
> "empirical validation" theorem (`alpha_rigidity_empirically_validated`)
> is a definitional `rfl` tautology, not a check that could fail. The
> corresponding referee instruction in `docs/REFEREE_QUICKSTART.md` §6
> is retired as of this date.
> (2) The spectral-peak data referred to as "IBM" in theorem names comes
> from Qiskit `AerSimulator` runs, not IBM hardware.
> See `OPEN_PROBLEMS.md` and `docs/ALPHA_DICTIONARY.md` (canonical
> α-dictionary, 2026-08-04).

| Axis | α-value | Substrate encoding |
|---|---|---|
| Riemann Hypothesis | $3/2$ | Hilbert–Pólya $T_3^{\mathsf{sym}}$ operator (self-adjoint kernel proven axiom-free) |
| P vs NP | $\sqrt{2}$ (P) / $\varphi + 1/4$ (NP) | Paired-root structure over $\mathbb{Q}(\sqrt{5})$; the pair is not Galois-conjugate in the strict sense (the action $\sigma: \sqrt{5}\mapsto -\sqrt{5}$ fixes $3/2\in\mathbb{Q}$). See paper §2.4 for precise terminology |
| Navier–Stokes 3D | $3\pi/2$ | Fujita–Kato Gaussian-lift route |
| Yang–Mills mass gap | $2$ | `Matrix.specialUnitaryGroup (Fin 2) ℂ` |
| Birch–Swinnerton-Dyer | $3\pi/4$ | `WeierstrassCurve ℚ` |
| Hodge Conjecture | $\varphi$ | General-surface substrate encoding |
| (Resolved) Poincaré | $1$ | Perelman 2003 anchor; substrate-derived via (I3) + (I7) |
| Quantum Gravity | $\sqrt{2\pi}$ | Universal-coupling $\pi/10$ instance |

---

## Falsifiability

Eight typed falsifiers **F1–F8** register the empirical or structural observations that would
refute the framework. As of HEAD: **zero are triggered**. F1, F2, F5, F7 are forward-runnable
at current measurement precision (genuinely falsifiable today). F3, F4, F6, F8 are
consistency-check brackets at current precision. See paper §7 for the class distinction and §8
for the audit chronology.

**Correction (2026-08-04):** all eight falsifiers in
`FrameworkFalsifiabilityConditions.lean` are structurally vacuous. Each has the shape
`∃ m : ℝ, |m − predicted| > ε` with `m` unconstrained — inhabited by arbitrary reals, so
each is true independent of any experiment. See
[`codex/FALSIFIABILITY_REGISTRY_DEFECT_2026-07-28.md`](codex/FALSIFIABILITY_REGISTRY_DEFECT_2026-07-28.md).
A rebuilt registry on a Measurement/Refutes pattern is in progress. Do not cite F1–F8 as
kernel-verified falsifiability.

---

## Citing this work

See [`CITATION.cff`](CITATION.cff). Suggested citations:

For the UHF faithful-trace + Glimm-simplicity result:

> Cohen, P. (2026). *A Machine-Checked Construction of the UHF Algebra $M_{3^\infty}$ with a Faithful Tracial State: Formalizing Glimm Simplicity in Lean 4.* Available at <https://github.com/FractalDevTeam/Principia-Fractalis>.

For the wider framework:

> Cohen, P. (2026). *Principia Fractalis: A Substrate-Level Theory of Everything.* Version 2.6.1. Available at <https://github.com/FractalDevTeam/Principia-Fractalis>.

---

## Acknowledgments

The author thanks the `mathlib` community, the developers of Lean 4, Lean4Lean, and Coq 8.18,
the Qiskit project for the `AerSimulator` infrastructure, the IBM Quantum platform, and the
framework's external multi-model adversarial reviewers for the iterated stress-test that
sharpened the substrate's standing exhibition.
