# UNIFICATION COUNTERMODEL LEDGER

**Opened:** 2026-09-07. Required by
`codex/UNIFIED_THEORY_PROOF_DIRECTIVE_2026-09-07.md` §8, which gives the
adversarial program **equal priority** with the constructive one.

§8's standing caution, applied throughout:

> **Failed search ≠ nonexistence unless formally exhaustive.**

Every entry below states whether its search was formally exhaustive, bounded, or
merely unattempted. Nothing is recorded as "no countermodel exists" on the
strength of not having found one.

---

## A. REMOVE ASSUMPTIONS SINGLY

| id | assumption removed | surviving family | status |
|---|---|---|---|
| **A1** | L5 (`α_NS = α_RH·π`) from the r128 eight | r124: the eleven-invariant system becomes a **one-parameter family** — for every `t > 0` there is an assignment with `α_BSD = t` | **KERNEL-PROVED** (`alpha_web_admits_every_positive_BSD`). Formally exhaustive over the stated system: a Gröbner elimination, `dim V(I) = 1`, `I ∩ ℚ(π)[α_BSD] = {0}` |
| **A2** | I2 (`α_RH² = 9/4`) | nothing changes — I2 follows from I3, I9, I11 | **KERNEL-PROVED** redundant (r124) |
| **A3** | I8 (`α_RH·α_NS = α_NS + α_BSD`) | nothing changes — follows from I3, I5, I9, I11 | **KERNEL-PROVED** redundant (r124) |
| **A4** | I7 (`α_YM = α_Poincaré + 1`) | most-cascading law: dropping it releases **four** α's | recorded by the 2026-08-24 provenance audit; **not independently re-derived here** |
| **A5** | the `1/4` offset in `α_NP = φ + 1/4` | every real `c` is admissible for `α_NP − α_Hodge = c` under the ten invariants that do not mention `α_NP` | **KERNEL-PROVED** (`alpha_offset_is_free`, r124) |
| **A6** | **L1** | `alpha_Hodge` released — witness `wo_L1` (`alpha_Hodge = 1`, `alpha_NP = 5/4`) | **CLOSED 2026-09-07**, r334.A. Exhaustive: one countermodel refutes redundancy |
| **A7** | **L2** | `alpha_P` released — witness `wo_L2` (`alpha_P = 1`) | **CLOSED**, r334.B |
| **A8** | **L3** | `alpha_NP` released — witness `wo_L3` (`alpha_NP = 1`) | **CLOSED**, r334.C. The eight-law form of A5 |
| **A9** | **L4** | `alpha_QG` released — witness `wo_L4` (`alpha_QG = 1`) | **CLOSED**, r334.D |
| **A10** | **I6** | `alpha_BSD` released — witness `wo_I6` (`alpha_BSD = 1`) | **CLOSED**, r334.E. r124's free parameter, inside the eight-law system |
| **A11** | **I9** | `alpha_RH` released; `alpha_NS`, `alpha_BSD`, `alpha_NP` follow through L5, I6, L3 — witness `wo_I9`. Four of nine move together | **CLOSED**, r334.F. Most cascading of the six |
| **A12** | I7 (`alpha_YM = alpha_Po + 1`) | — | **OPEN — not authorized.** The eight-law system is not fully audited until it is done |

## B. NON-ISOMORPHIC MODELS / ALTERNATE STRUCTURES PRODUCING THE SAME CONSTANTS

| id | question | status |
|---|---|---|
| **B1** | Is there a second self-consistent nine-tuple satisfying all eight r128 laws with a different anchor? | **NOT ATTEMPTED.** Would end the rigidity claim outright if found. r128 proves uniqueness *given positivity*; the sign/Galois quotient is unexplored (charter P3) |
| **B2** | What *independent* principle justifies restricting to the positive branch? | **NONE STATED.** Charter P3 records this as a prose gap. Without it, the "unique" label is doing work the mathematics does not support |
| **B3** | Alternate substrate whose invariant range is not `ℤ[1/3]` | **NOT ATTEMPTED**, and not currently well-posed — no such object exists in the corpus. This is the one escape r332 explicitly leaves open |

## C. PARAMETER-FAMILY SEARCHES

| id | finding | exhaustive? |
|---|---|---|
| **C1** | The eleven-invariant system is a one-parameter family with `α_BSD` the unique maximal independent variable | **YES** — Gröbner over ℚ(π), `codex/alpha_web_system.py`; `dim V(I) = 1`, 8-element basis, elimination ideal `{0}` |
| **C2** | The r128 eight-law system's residual parameter space | **NOT COMPUTED.** Charter P2/P3 specify the computation (S-Δ1, S-Δ2 ideals); it has not been run |

## D. RELABELLING DETECTION VIA DEFINITIONAL EQUIVALENCE

This is where the sharpest results have come from: checking whether two
differently-named objects are the *same* object.

| id | finding | proof |
|---|---|---|
| **D1** | `Mayer1991_Cohen2025_substrate_HP_program_citation` **is** `HilbertPolyaProgramConjecture_Positive` | `rfl` — r333.E. The r301 universal input therefore requires the same Prop **twice**, under two names |
| **D2** | `Hardy1914_published_theorem_substrate_citation` **is** `PositiveOnLineZetaZeroOrdinatesNonempty`, which r301 lists as delivered conclusion (E2) | `rfl` — r333.D. **The theorem returns one of its own inputs** |
| **D3** | `algebraicRankV5` **is** `analyticRankV5` — both are `manuscriptRankV5` | the corpus's own `rfl` proof. BSD "discharge" is an identity on one function |
| **D4** | `Clay_RiemannHypothesis_Standard` **is** literal RH on mathlib `riemannZeta` | `rfl` — r333.G. Confirms D5 is a real circularity, not a triviality about a private predicate |
| **D5** | `HilbertPolyaProgramConjecture_Positive` **is** `PF_T3Sym…_Positive → RiemannHypothesis` | `rfl` — r333.F. With its sibling field, RH follows by function application (r333.A) |
| **D6** | `framework_alpha.a_PvNP = 5/4` vs `α_NP = φ + 1/4 ≈ 1.868` | two different reals under near-identical names (r128 header). **Full α-namespace collision audit NOT DONE** |

## E. VACUOUS-PREMISE AND UNUSED-HYPOTHESIS DETECTION

| id | finding | proof |
|---|---|---|
| **E1** | `PrincipiaFractalisSubstrateTheorem` discards its antecedent; **any** proposition implies `PFSubstrateConsequences` | r216 §1, kernel-proved |
| **E2** | `GlimmJaffe_OS_SU2_TypedAnchor` = `Prop := True` | source. Vacuous conjunct of the YM `satisfiesClayAxioms` |
| **E3** | `StreaterWightman_SU2_TypedAnchor` = `Prop := True` | source |
| **E4** | `OsterwalderSchrader_SU2_TypedAnchor` = `Prop := True` | source |
| **E5** | r332's own `a ≠ 0` hypothesis does no work (`b/0 = 0 ≠ π`) | r332.F — self-applied. Recorded because an unused premise can be mistaken for the thing making a statement true |
| **E6** | Systematic `Prop := True` sweep across the whole corpus | **NOT DONE.** Four found opportunistically; there is no reason to think that is all of them. **Recommended as a mechanical grep** |

## F. CROSS-SECTOR CONSISTENCY

| id | finding | status |
|---|---|---|
| **F1** | Three mutually inconsistent spectral-gap values for the P≠NP sector: `0.0891` empirical / `0.1306` golden / `0.054` Lean | charter N5, **unreconciled** |
| **F2** | Full cross-sector consistency check | **NOT DONE** — requires the §5 sector matrix, which does not exist |

## G. FORMALISED RECORDED-NEGATIVES THAT CONSTRAIN THE THEORY

§8 asks that recorded negatives be *formalised*, not merely filed. Status:

| id | negative | formalised? |
|---|---|---|
| **G1** | α-web underdetermination | **YES** — r124, kernel |
| **G2** | Substrate trace range is `ℤ[1/3]`; 7 of 9 α's outside it | **YES** — r123, kernel |
| **G3** | Flagship substrate implication is vacuous | **YES** — r216, kernel |
| **G4** | π is not a ratio of trace-range quantities (L5 unreachable) | **YES** — r332, kernel, 2026-09-07 |
| **G5** | The top-level capstone's premise entails its conclusion by application | **YES** — r333, kernel, 2026-09-07 |
| **G6** | Problem 1a falsified (extremal-trace-space ≅ 9-point α-set impossible) | charter N3 — **filed, not formalised** |
| **G7** | Circular α_NP derivation (bare route excludes √2 and φ+1/4) | charter N4 — partially formalised (`bare_route_structural_finding`) |
| **G9** | Five of the eight laws force values outside the substrate trace range, and no irrational is a ratio of it either | **YES** — r334.G/H, kernel, 2026-09-07 |
| **G10** | No law of the six is redundant: the eight-law system is triangular, one constraint per value, nowhere over-determined | **YES** — r334.A–F, kernel, 2026-09-07 |
| **G8** | Refuted numeric anchors (α_EM sign error ~35×; ω_c; Δ_YM 420.43 MeV; both ch₂=0.95 derivations) | charter N6 — **filed, not formalised** |

## H. LIVE RISKS NOT YET PROBED

| id | risk | what would settle it | cost |
|---|---|---|---|
| **H1** | **The YM encoding may be inconsistent, not merely vacuous.** `satisfiesClayAxioms` demands `0 < Δ ∧ 1 ≤ Δ ∧ Δ ≠ 1` alongside twelve analytic conjuncts on a finite-dimensional model. If uninhabitable, `∃ T, …` is **false** and the YM sector is refuted on its own encoding | Exhibit an inhabitant of `Bridge5SubstrateQYM` meeting all fifteen conjuncts, or prove none exists. Precedent: the corpus already found a "structurally-uninhabitable Prop" in the earlier V3 RH route and replaced it | small, sharp |
| **H2** | **`KatoRellichInput` contamination.** Gate F4 records a module *proved false by its own file*. If any live chain cites it, that chain is unsound rather than merely weak | Reachability check from every central-theorem candidate | small |
| **H3** | **The substrate may be too weak to express any Clay problem.** Nothing in the completion construction mentions ζ, elliptic curves, Hodge classes or Navier–Stokes | Exhibit any nonvacuous theorem mentioning both `TimelessFieldCompletion` and a standard object, whose proof uses a substrate property | open-ended |
| **H4** | Systematic unused-hypothesis sweep across all capstones | Lean's unused-variable linter over the capstone set | mechanical |

### H1 — ANSWERED 2026-11-30. No inconsistency. The row above is preserved as written.

**Settled by the first of the two routes the row asked for: an inhabitant was
exhibited.** It already existed in the kernel and this register never checked
it. `pfBridge5Witness` discharges all fifteen clauses and
`PF_YM_bridge5_yields_Clay_YangMillsMassGap_substrate` proves
`∃ T, satisfiesClayAxioms T ∧ massGap T > 0`. **The YM sector is CONSISTENT,
not refuted on its own encoding.** H1's specific worry also dissolves: the
three `Δ` conditions are jointly satisfiable and `Δ = 3/2` satisfies them.

Recorded in the kernel as `entry_h1_ym_inhabitable`
(`PF/Referee/H1Resolution_2026_11_30.lean`), on the three-axiom bar.

**The answer is the opposite of reassuring, and that is why it is worth
filing.** A conjunction is cheap to inhabit when its hard conjuncts carry no
hard content:

* **Four of the fifteen clauses are literally `True`**, proved by `rfl` --
  definitional, not an interpretation: `OSRP_Compatible_Interacting_Ham_Open`,
  `GlimmJaffe_OS_SU2_TypedAnchor`, `StreaterWightman_SU2_TypedAnchor`,
  `OsterwalderSchrader_SU2_TypedAnchor`.
* Of the remainder, eight are properties of the fixed `2 × 2` matrix
  `!![1, 1/2; 1/2, 1]`, two of a chosen Gaussian, three inequalities at `3/2`.
* `BochnerMinlosR4TypedStatement` asks for an atomless probability measure on
  **ℝ⁴**, not on `𝒮'(ℝ⁴)`. Bochner-Minlos is a theorem about nuclear spaces; a
  Gaussian on a 4-dimensional vector space is not an instance of it.
* `ContinuumMassGapInfDimTypedStatement` carries **no infinite-dimensionality
  hypothesis** despite `InfDim` in its name --
  `infDim_predicate_has_a_finite_dimensional_witness` inhabits it with
  `H := ℝ`. *In fairness:* the corpus's own witness uses `lp (fun _ : ℕ => ℝ) 2`,
  a genuine infinite-dimensional space, which is the honest choice. The point
  is that nothing downstream may **rely** on infinite-dimensionality.
* That predicate asks for only **one** eigenvector with eigenvalue `Δ`. A mass
  gap is a statement about the whole spectrum, `spec(H) ⊆ {0} ∪ [Δ, ∞)`; an
  eigenvalue bounded below by 1 is not a gap.

So H1 leaves this table, and the YM axis sits where
`entry_ym_clay_capstone` already put it: **vacuous, not contradictory**, and
awaiting the written reduction that would move its register to `analogue`. This
is the mechanical half of that reduction.

**H2, H3 and H4 remain unprobed.**

### H2 / R5 — ANSWERED 2026-12-01. The rows above are preserved as written.

**The premise is correct and the conclusion is wrong.**

`KatoRellichInput α` **is** proved false by its own file, and more sharply than
the gate assumed: `PF/Operators/KatoRellichDischarge.lean` proves
`KatoRellichInput_false` for **every** `α > 1/2`, plus the two named instances
`KatoRellichInput_false_sqrt2` and `KatoRellichInput_false_phi_quarter` at the
two P-vs-NP alpha-values. Axiom-free. The argument is Hellinger-Toeplitz: a
symmetric linear map on a **complete** inner-product space is automatically
continuous, hence norm-bounded, while the diagonal coefficients satisfy
`v_alpha_coeff alpha (2^k) >= k/alpha` and are unbounded in `k`. So no
`EllTwoNat ->L[C] EllTwoNat` can encode this unbounded operator **regardless of
prover or library** — the file says so, and it is right.

**Reachability, measured 2026-12-01.** Six files mention it and **all six are
direct imports of `PF.lean`**, i.e. inside the gated closure:

| file | role |
|---|---|
| `Operators/KatoRellichDischarge.lean` | proves it FALSE — the refutation itself |
| `Operators/VAlphaExplicit.lean` | takes `(hKR : KatoRellichInput alpha)` as a HYPOTHESIS (485, 502, 504) |
| `Operators/VariationalDischarge.lean` | same, as a HYPOTHESIS (146, 161, 162) |
| `Operators/VAlphaPMapShape.lean` | shape work for the repaired Prop |
| `Operators/VAlphaPMapDischarge.lean` | **proves the REPAIRED Prop**: `KatoRellichInputPMap_proven` |
| `Operators/VAlphaExplicitFromArxiv.lean` | single mention |

**So the contamination is VACUITY, not unsoundness.** A false antecedent makes
an implication true and uninformative; it cannot make it unsound. Nothing can
discharge `KatoRellichInput`, so no unconditional claim in the corpus rests on
it — which is the property gate **F4** actually cares about. The same structure
as the eight refuted positive-complete oracle Props on the RH axis
(`entry_positive_complete_oracle_refuted`), and the same remedy applies: the
implications are inert, and the repaired form is the live one.

**F4's wording needs a correction and its box is NOT ticked here** (release
gates are Pablo's). As written F4 reads *"`KatoRellichInput` (proved false by
its own file) is not cited anywhere as support"*. Literally read, it is cited —
in five closure files beyond its own refutation. The condition that is actually
satisfied, and the one worth gating on, is: **no theorem in the corpus asserts a
conclusion that depends on `KatoRellichInput` being true**, because the Prop is
false and therefore undischargeable. Recommend F4 be reworded to that and then
assessed.

**The repair already exists and is proven.** `KatoRellichInputPMap` — the
`LinearPMap`/dense-submodule encoding that the discharge file's own "what the
arxiv math actually proves" section prescribes — is discharged by
`KatoRellichInputPMap_proven`. Anything that needs the operator should cite
that, not the refuted global-LinearMap form.

**H4 is answered too — see below. All four risks are now addressed.**

### H4 — CARRIED OUT 2026-12-01. The row above is preserved as written.

**The sweep.** `linter.unusedVariables` is **never disabled anywhere in this
tree** and the tree elaborates clean, so an unused binder can only survive by
being `_`-marked by its author. Over 10,913 sources: **1,341** capstone-shaped
declarations, **7** with `_`-marked binders, **8** binders.

**A correction to the method, before the findings.** An `_` prefix only
*suppresses* the linter — it does not mean unused. Testing whether each binder
occurs in its proof body cuts 8 to **6**:
`hs_sigma_scaffolds_imply_wave56_named_gap_closure` *uses* both of its `_`-marked
scaffolds, as conjunction components. **A sweep on the prefix alone over-reports
by a quarter**, and anyone repeating this should test occurrence, not spelling.

**Finding one — the Perelman anchor hypothesis is doubly empty.**
`perelman_anchor_yields_simultaneous_clay_closure` never uses its `_anchor`; the
proof takes everything from the bundle. And the hypothesis is *also* inert:
`PerelmanAnchorInput` is `a_Poincare = 1` while `α_Poincare` is **defined** to be
`1`, so it is provable by unfolding and `(A → Q) ↔ Q` for every `Q`. The
unusedness is therefore not a repairable oversight — there is nothing to use.
**This is not a claim against Perelman's theorem**, which is real, Clay-awarded,
and the corpus's one settled anchor; what is empty is this *encoding* of it,
which asserts that a chosen definition equals its own value.
`entry_alpha_values` already registers the α-values as `.posit`.

**Finding two — four capstones named `_conditional` are not conditional.**
`PF_BSD_capstone_yields_Clay_BSD_standardV2_conditional` through `V5` each have,
as their whole proof, the unconditional theorem directly above, hypothesis
discarded. Each is therefore equivalent to `True`, proved in
`H4CapstoneHypothesisSweep_2026_12_01`. Strictly redundant, and they do not
cover the residual case their names suggest. **Nothing deleted** — deletion is
Pablo's call and the names are cited.

**Third, corroboration only.** `yang_mills_construction_complete` does not use
its `N ≥ 2`. Its docstring already carries a ⚠ caveat that the proof runs
against the zero placeholder; an unused gauge-rank hypothesis is evidence *for*
that caveat, not a new defect.

**1,335 of 1,341 capstones use every hypothesis they declare.** Nothing is
withdrawn. Ledger: `entry_h4_sweep`, `.proved`, kernel-linked to
`h4_sweep_carried_out`.

**All four countermodel risks H1–H4 are now answered.**


### H3 — ANSWERED 2026-12-01, NEGATIVELY. The row above is preserved as written.

**Measured first.** Across all 10,912 `PF/**/*.lean` sources, **49** name
`TimelessFieldCompletion` and **three** name both it and any of `riemannZeta`,
`WeierstrassCurve`, `EllipticCurve`, `LSeries`, `NavierStokes`, `HodgeClass`,
`Module.rank`. All three are prose: a module docstring in
`SubstrateUHFCanonicalTrace.lean` (whose actual theorem is about `Fin 9 → ℂ`, a
*commutative* algebra, with no ζ), a tooling comment in `Audit/PremiseAudit.lean`,
and `note` string literals in the book-claim ledger. **Not one line in the tree
has the substrate and a standard object together.** So the test is unsatisfied as
a matter of fact; `PF/Referee/H3Resolution_2026_12_01.lean` says why it is
unsatisfiable on the two available routes.

**Route one, the logical route, is INERT.** Every live substrate fact is a
theorem — `substrate_antecedents_hold_unconditionally`,
`substrate_not_commutative`, `gelfandSpectrum_eq_empty`. By
`provable_antecedent_is_inert`, a provable `A` gives `(A → Q) ↔ Q` for **every**
`Q`, so an implication from a substrate fact to a Clay statement is logically the
Clay statement alone, and no substrate fact is ever `Informative`. This is
O-DET's argument met from the other side: O-DET asked whether some *consequence*
could make the edge informative, H3 whether some *standard object* could. Neither
can, for one reason.

**Route two, multiplicative evaluation, is EMPTY.** A Clay statement's content is
numerical and the natural extraction is a character. `Spec(T_∞) = ∅` and
`no_nonzero_multiplicative_functional` force every multiplicative ℂ-linear φ to
vanish identically, so (`no_multiplicative_route_to_a_nonzero_value`) no such φ
takes **any** nonzero value anywhere on the substrate.

**The route NOT closed, named precisely.** A linear but *not* multiplicative
functional — the canonical UHF **trace** — escapes route two, and the corpus has
one. This is not a fresh opportunity: it is exactly where **J1** died.
`entry_pi_obstruction` measured the trace range as `ℤ[1/3]`, with the ratio the
α-web needs lying outside it. **H3 and J1 fail through the same channel.**

**The design constraint, explicit:** an informative substrate edge needs a
hypothesis that is **not provable** and an evaluation that is **not
multiplicative**. Nothing in the corpus has either property.

**Not claimed:** that no Clay problem is *definable* from the substrate. That is
a definability question, is not provable in this file, and is not asserted.
`T_infinity_rigidity` is untouched and stays `.proved`.

Ledger: `entry_h3_settled`, register `.proved`, kernel-linked to
`h3_settled_negatively`. **H4 remains unprobed.**
 H3 (the substrate too weak to express any Clay
problem) is the only edge test the program has, and it is the one that matters.


---

## SUMMARY

**Seven negatives are now formalised in the kernel** (G1–G5, G9, G10), four of
them added 2026-09-07. The corpus's own adversarial instinct is good and its negative
results are real theorems, not memos.

**A6 is closed.** The remove-and-survey pass has now been run for seven of the
eight structural laws (r332 for L5, r334 for L1, L2, L3, L4, I6, I9). **Only I7
remains** (A12), and it was not in the authorization.

**The sharpest new finding is structural, not per-law.** With the anchor, the
eight laws form a *triangular* system: nine unknowns, nine constraints, exactly
one constraint pinning each unknown, **nowhere over-determined**. A rigid system
with redundancy is evidence - the surplus equations could have failed and did
not. A triangular system cannot fail, and cannot corroborate. r124 found
redundancy among the *eleven invariants*; the move to eight laws removed exactly
the redundancy that could have been evidential. Full treatment:
`codex/ALPHA_RIGIDITY_AUDIT_REPORT_2026-09-07.md` section 2.

**One exception survives the sweep, and it is real.** I9 forces `alpha_RH = 3/2`,
which is not in Z[1/3] but *is* a ratio of its elements (3 and 2 both in range).
The obstruction that closes the other five does not close I9. A uniform sweep
would have reported six closures and been wrong on one - which is why section 4
asks for the protocol per law.

**Nothing here has been shown not to exist.** A1–A5 and C1 are formally
exhaustive over their stated systems; everything else is bounded or unattempted,
and is labelled as such.

---

*Opened 2026-09-07. Public HEAD `96c71da7`. NO PUSH.*
