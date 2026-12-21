# FIGURE INVENTORY — Principia Fractalis Revision 2
**2026-12-20. Read-only measurement + grounded plan. Nothing drawn yet.**

## The headline

**24 of 35 chapters contain no drawing at all**, against **1,499** mathematical
objects (290 theorems, 1,068 displayed equations, 17 tables) in 26,301 lines.
The whole book carries **22 drawings** and **26 image files**; **31 of 38**
figure directories under `figures/` are **empty**.

**But the house style for modern figures already exists and is excellent.**
`tools/make_fractal_figures.py` (326 lines, 2026-12-19) produces 600-DPI
viridis-coloured 3D and attractor plates in which *every number is computed
from the definition of D₃* and **each panel prints its own residual**
(`9.04e-09` on the attractor plate, `1.07e-11` on the 3D plate). That is
publication-grade and it is honest. **It is wired into ch01 only.**

So the task is not "invent a figure capability". It is **extend a verified one
to 24 chapters.** `tikz`, `pgfplots compat=1.18` and `graphicx` are already in
`preamble.tex`; matplotlib 3.6.3 / numpy 1.26.4 are present. Nothing to install.

## Density vs drawings — worst first

| chapter | lines | math | thm | eqn | drawings |
|---|---|---|---|---|---|
| ch21 p_vs_np | 1611 | **111** | 28 | 73 | **0** |
| ch14 symmetries_conservation | 828 | 66 | 6 | 53 | **0** |
| ch10 hydrodynamic | 629 | 59 | 9 | 48 | **0** |
| ch28 early_universe | 703 | 58 | 9 | 44 | **0** |
| ch13 solutions_dynamics | 572 | 57 | 5 | 51 | **0** |
| ch11 geometric_unity | 604 | 54 | 8 | 44 | **0** |
| ch17 operator_theory | 578 | 53 | 9 | 37 | **0** |
| ch08 field_equations | 817 | 52 | 11 | 39 | **0** |
| ch02 complex | 495 | 51 | 17 | 21 | **0** |
| ch22 navier_stokes | 602 | 50 | 10 | 37 | **0** |
| ch16 spectral_foundations | 528 | 46 | 5 | 32 | **0** |
| ch25 hodge / ch26 cosmological | — | 43 each | — | — | **0** |
| ch09 spectral_unity | 967 | 42 | 9 | 30 | **0** |
| ch20 riemann_hypothesis | 562 | 39 | 11 | 23 | **0** |
| ch12 qft_consciousness / ch18 | — | 39 each | — | — | **0** |
| **has figures:** ch01 (8), ch27 (3), ch29 (2), ch30 (2), ch04/07/15/19/23/31/32 (1) | | | | | 22 |

## A defect found by LOOKING at the rasterised page

On `phase_walk_3d_hires.png` the annotation *"σ = 0 exactly at α = 1/2, 1, 3/2"*
**collides with the legend box and crosses the descending curve**, and the 3D
panel wastes roughly half its box while the attractor sits cramped in the lower
left. Neither is visible from the source or from any gate — only from the
image. [[feedback_gates_are_blind_to_typesetting]]

## Priority plan — grounded in each chapter's own subsections, plotted from real data

**Tier 1 — the figures that carry an argument**

1. **ch20 — the T=15 rectangle.** The contour `[0,1]×[0,15]` with ξ's zeros and
   the argument-principle winding. **Real data: the running T=15 closure.**
   Caption must say *argument principle, both sides unevaluated* — **not RH,
   not N(15)=1** ([[project_t15_closure_build_in_flight_2026-12-09]]).
2. **ch10 — the 5/3 law against σ.** The chapter already has *"Vortex Stretching
   and the 5/3 Law"* and *"The Fractal Dimension Constraint"*. At α = 5/3,
   `|c| = 2` **exactly** and the Moran value is `log₂3 = 1.58496`. That is a
   direct, exact bridge between this chapter and the ch01 machinery, and it is
   already machine-checked. [[project_d3_phase_walk_is_an_ifs_2026-12-19]]
3. **ch08 — Λ_eff(𝒞) suppression surface, 3D.** `prop:dark-energy` is the
   chapter's own result and a surface is its natural form; links to ch26/ch27.
4. **ch17 — trace norm and distinguishability.** *Spine* content
   (ocean → **distinguishability** → T_∞). GNS construction as a diagram.

**Tier 2 — structural diagrams, no new data needed**

5. **ch21** — P-class vs NP-class operator spectra, side by side, showing the
   gap. **Hard constraint: ch21's "theorem" is a `Conjecture` environment and
   its IBM validation is `:= rfl` (§0.6). The figure must not imply a proof.**
6. **ch14** — Noether current map; C/P/T as a visual table.
7. **ch11** — Shiab operator / BRST cohomology ladder.
8. **ch02** — `Li_s` branch structure and monodromy around z = 1.
9. **ch28** — universe timeline (follow the existing `ch01_timeline.tex` idiom).

**Tier 3 — the substrate spine as one plate**, reused across ch04/ch09/ch16:
ocean → distinguishability → T_∞ → emergent locality → modified relativity →
churn → consciousness → Grothendieck gluing.

## Data that exists and may be plotted (never invent a curve)

* `provenance/143_problems_IBM_results.csv` and `data_143_problems_2025-05-23.csv`
  — the α values are **IBM-Quantum measurements**
  ([[project_alpha_values_are_measured_2026-11-29]]). **Two hard-coded rows of
  the 143 are NOT empirical content** (§0.4) — do not plot them as if they were.
* `codex/UNIFIED_THEORY_DEPENDENCY_LEDGER.json` — the dependency graph.
* `codex/*.tsv` — pristine sweeps, citation and vacuity ledgers (real counts).
* `~/pflogs/panel_progress.tsv` — measured per-panel build cost.
* D₃ / σ / phase-walk: computed from the definition by the existing tool.

## Constraints that bind this work

* **`pgfplots` renders inside pdflatex, so a figure pass means a book gate.
  Gate a COPY on WINDOWS** (TeX Live 2025, `pdftoppm` present for rasterising),
  **never Legion WSL while the Lean build runs** —
  [[infrastructure_book_gate_ooms_lean_builds]], [[infrastructure_book_pdflatex]].
* **Compile it and LOOK at the page.** The defect above proves the gates cannot.
* **No invented data, no decorative figures.** Each panel prints its residual,
  the way the existing tool already does.
* **Captions carry scope.** Similarity dimension = Hausdorff dimension only
  under the open set condition, **which is not established** — Moran's value is
  an upper bound without it.
* Revision 2 is **the science-narrative version** (Pablo, 2026-12-20). Figures
  serve the narrative; shorter is sanctioned, new AI prose is not.

## Next action

Extend `tools/make_fractal_figures.py`'s pattern to **Tier 1 item 2** (ch10, the
5/3 ↔ σ bridge) — the one figure that is exact, already machine-checked, and
joins two chapters. Generate, compile a one-page harness on Windows, rasterise,
and look at it before anything else is drawn.
