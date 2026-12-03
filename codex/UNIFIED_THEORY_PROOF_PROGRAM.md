# UNIFIED THEORY PROOF PROGRAM

**Opened:** 2026-09-07, branch `r331b-provenance`.
**Companion:** `codex/COMPLETION_THEOREM_DRAFT.md` (the target signature),
`codex/UNIFIED_THEORY_DEPENDENCY_LEDGER.md` (node-by-node provenance).

This file is the standing answer to one question: **what would have to be true,
in the kernel, for Principia Fractalis to have proved a unified theory?** It is
written backward from that target, not forward from what exists.

Every statement below is sourced from a literal corpus declaration read on
2026-09-07. Where the corpus already audited itself, the corpus's own finding is
quoted rather than re-derived — several of those audits are more damaging to the
framework's headline claims than anything written here, and they are correct.

---

## 0. INPUT PROVENANCE — RESOLVED 2026-09-07

The first edition declared two blockers. Both are now closed.

| input | status |
|---|---|
| The directive's **seven provenance classes** and its **section 10 report order** | **CLOSED** 2026-09-07. Received from Pablo and applied. The dependency ledger is re-keyed; the A-H stand-in is withdrawn. The report order is recorded in section 7 below |
| `ALPHA_RIGIDITY_AUDIT_CHARTER_2026-09-01.md` | **CLOSED** 2026-09-07. Recovered from a Dispatch child-session outputs directory and committed to `codex/`. Its **N2** row (substrate trace range is `Z[1/3]`) is the direct ancestor of r332 |

One remains open:

| input | status |
|---|---|
| The full Unified-Theory Proof Directive text | **OPEN** (`B-DIRECTIVE`). Pablo holds it and will relay it as a file payload; committing it to `codex/` is on the orchestrator's queue |

**The seven classes, as applied:**

| key | class |
|---|---|
| **C1** | definition-or-convention |
| **C2** | theorem-derived-from-earlier-foundations |
| **C3** | independently-motivated-axiom |
| **C4** | empirical-input |
| **C5** | conditional-interface |
| **C6** | unresolved-conjecture |
| **C7** | recorded-negative-or-refuted |

Two orthogonal flags travel alongside, because they are defects rather than
provenance: `circular` (premise restates its conclusion) and `vacuous`
(conclusion holds by construction).

---

## 1. CENTRAL THEOREM STATUS

**SPECIFIED 2026-09-09.** Supersedes the UNSPECIFIED entry.

### The central theorem

**`T_infinity_rigidity` — the substrate is forced, not chosen.**

> The Timeless Field substrate `T_∞` is the UHF algebra of supernatural type
> `3^∞`: the norm-completion of the directed system of matrix algebras under
> norm-preserving embeddings, with `K_0` range `Z[1/3]`. It carries exactly one
> tracial state. Any C\*-algebra satisfying the substrate axioms (ternary
> directed system, norm-preserving connecting maps, C\*-identity) is
> \*-isomorphic to it.

Informally: *given ternary structure, the substrate is not a modelling choice —
it is the only object that can sit there.* That is an ontological claim in the
form ontology is actually provable: a **uniqueness/rigidity theorem**, in the
lineage of Stone–von Neumann, GNS, and Glimm's classification of UHF algebras.

### Why this statement, and not the previous one

The prior candidate was the book's headline implication
`PFSubstrateAntecedents → PFSubstrateConsequences` (Ch. 34A). It is **withdrawn
as the central theorem** for a reason recorded in the kernel, not in an opinion:

- `PrincipiaFractalisSubstrateTheorem.lean:394` proves it by `intro
  _h_antecedents` — the antecedent is **discarded**. Its own docstring states
  "The Lean implication is therefore vacuously true". A corpus-wide search finds
  **zero** derivations that use the antecedents.
- **r123 (kernel-proved): the substrate is spectrally VACUOUS — it realizes any
  spectrum.** A structure that realizes any spectrum cannot force α_RH = 3/2.
  Any ontology of the form *substrate ⟹ the six α-values* is therefore
  unprovable, and this is why the antecedent had to be discarded.
- r124 `alpha_offset_is_free`: the `1/4` offset is a free parameter.
  r332: L5 (the π-scaling law) is unreachable from the substrate trace range.

So the "substrate explains the six problems" reading is closed. What r123 also
proved is the *positive* half — the substrate is **K-theoretically ℤ[1/3]-bounded**
and **tracially unique (ONE state, not nine)** — and that is exactly a rigidity
result. The central theorem is the strengthening of that.

### What already exists (the theorem is mostly built)

| ingredient | where | status |
|---|---|---|
| directed system, norm-preserving | `SubstrateTimelessFieldNorm.substrateRingHomIter_opNorm_eq` | PROVED |
| submultiplicative / triangle norms | `norm_mul_le_TimelessField`, `norm_add_le_TimelessField` | PROVED |
| completion is a star-ring | `substrate_TimelessFieldCompletion_starRing_capstone` | PROVED |
| C\*-identity | `cstar_ineq_TimelessFieldCompletion`, `..._cstar_capstone` | PROVED |
| star is isometric, continuous, involutive | `isometry_star_TimelessField` et al. | PROVED |
| **unique tracial state** | `SubstrateTraceUniqueness.substrate_UHF_trace_unique` | PROVED |
| matrix-level trace uniqueness | `matrix_tracial_state_unique` | PROVED |
| UHF factor capstone | `r113_substrate_UHF_factor_capstone` | PROVED |
| `K_0` range = ℤ[1/3] | r123 | PROVED |

### The open obligation — DISCHARGED 2026-09-12, STRENGTHENED 2026-09-17

**The classification step is closed.** `PF/SubstrateRigidity.lean` proves

```lean
theorem T_infinity_rigidity (A : Type*) [CStarAlgebra A] (h : Substrate3Inf A) :
    Nonempty (A ≃⋆ₐ[ℂ] TimelessFieldCompletion)
```

Glimm's UHF classification specialised to supernatural number `3^∞`. The module
is in the build graph (`PF.lean:1357`) and every load-bearing declaration audits
to `[propext, Classical.choice, Quot.sound]`. Verified independently on
2026-09-17: `lake build PF.SubstrateRigidity` → 3265 jobs, clean.

**r337 (2026-09-17) strengthened the statement.** An audit of the premise against
the conclusion — obligation **O-CIRC**, §3.1 — found that `Substrate3Inf` carried a
field

```lean
  trace_unique : ∃! τ : A → ℂ, IsTracialLinearFunctional A τ
```

that **no proof consumed**. The Elliott back-and-forth builds the isomorphism from
`tower_matrix` and `tower_dense` alone. Uniqueness of the trace is one of the three
properties the classification is supposed to *deliver*, so carrying it as a
hypothesis made the central theorem conditional on half its own conclusion —
precisely the prohibited substitution of directive §12.

The field was removed; **no proof body required changing**, which is itself the
evidence that it was dead. Unique traciality is now the theorem
`Substrate3Inf.trace_unique`, obtained by transport along the rigidity
isomorphism. `T_infinity_rigidity` therefore now says: *a dense ternary matrix
tower alone forces the substrate, and the unique trace comes out the other end.*
That is Glimm in its proper direction.

Branch `r337-rigidity-hypothesis-reduction`, commit `48e5f521`. Seven declarations,
all kernel-clean.

**Stale prose flagged, not yet fixed:** the file header and §9 of
`SubstrateRigidity.lean` still assert that `sorry`s remain and that the audit block
is commented out. Both are false — there are no `sorry` tactics in the file and the
audit block is live. Left for a separate commit.

### What would refute it

- exhibiting two non-isomorphic C\*-algebras both satisfying the substrate axioms;
- showing the axioms do not pin the supernatural number (the ternary condition
  fails to force `3^∞`);
- a second tracial state on `T_∞` (would contradict `substrate_UHF_trace_unique`).

### Provenance class

`C2` (theorem-derived-from-earlier-foundations) for the proved ingredients;
`C6` (unresolved-conjecture) for the classification step until discharged.
Neither `circular` nor `vacuous`: the conclusion does not restate a premise, and
the antecedents are load-bearing rather than discarded.

### Relationship to the ξ campaign

`riemannHypothesis_below_15` is the **first citable deliverable**, not the thesis.
It is independent of this theorem and proceeds in parallel: r331b landed
`xi_T15_zero_count_identity_unconditional` (closed term, 406 clean audit checks),
and the remaining work is the r331c rotated-branch fix plus r331d multiplicity.
It buys external standing while the rigidity theorem is completed. It must never
be described as the unified theory.

### Next decisive step

State the substrate axioms precisely enough to pin the supernatural number `3^∞`,
then discharge the classification step. Draft target module:
`PF/SubstrateRigidity.lean`, consuming the nine proved ingredients above.

---

## 2. DEPENDENCY GRAPH — PLACEHOLDER

The full node-by-node graph lives in
`codex/UNIFIED_THEORY_DEPENDENCY_LEDGER.md` / `.json`. This is the shape.

```
                    ┌─────────────────────────────────┐
                    │  CENTRAL THEOREM  (UNSPECIFIED) │
                    └────────────────┬────────────────┘
                                     │  ← no edge exists yet
     ┌───────────────────┬───────────┴───────────┬───────────────────┐
     │                   │                       │                   │
 ┌───▼────┐        ┌─────▼──────┐        ┌───────▼──────┐    ┌───────▼──────┐
 │ LAYER 1│        │  LAYER 2   │        │   LAYER 3    │    │   LAYER 4    │
 │substrate│       │ α-skeleton │        │ Clay bridges │    │  empirical   │
 │construct│       │            │        │              │    │              │
 └───┬────┘        └─────┬──────┘        └───────┬──────┘    └───────┬──────┘
     │                   │                       │                   │
 T_∞ pre-C*         9 α-values             6 Clay sectors      constants,
 completion         8 structural           on framework        anchors,
 UHF tower          laws                   encodings           numerics
     │                   │                       │                   │
  STATUS:             STATUS:                 STATUS:            STATUS:
  GENUINE            NOT DERIVED            MOSTLY NOT          OUT OF
  (mathlib)          (all 8 laws are        FAITHFUL            SCOPE for a
                      C1 conventions)      (see §3.3)          math theorem
     │                   │                       │
     └───────────────────┴───────────────────────┘
                         │
              ╔══════════▼═══════════╗
              ║  THE MISSING JOINS   ║
              ║  J1  substrate → α   ║   CLOSED NEGATIVELY (r332)
              ║  J2  α → sector      ║   narrative only
              ║  J3  encoding → Clay ║   faithfulness unproved or false
              ╚══════════════════════╝
```

**The three missing joins J1, J2, J3 are the whole program.** Layers 1–4 each
contain real work. No edge between them is established in the kernel.

---

## 3. OPEN OBLIGATIONS

### 3.1 The circularity obligation — the sharpest one

`r301`'s hypothesis is `ClayClosureBundleUniversal`, whose fields include
`bulletproof : ClayClosureBundleBulletproof`. That structure
(`PF/Referee/UnifiedClayClosureLinkageBulletproof.lean:56`) has three fields,
of which two are:

```lean
  rh_hp_T3sym_positive  : PF_T3SymIsHilbertPolyaOperator_Positive
  rh_hp_program_positive : HilbertPolyaProgramConjecture_Positive
```

and `HilbertPolyaProgramConjecture_Positive` has, per the corpus's own docstring
at `PF/Analytic/RH_FrameworkStandardDischarge_NamedAnchors_2026_06_19.lean:222`,
the mathematical content

    PF_T3SymIsHilbertPolyaOperator_Positive → RiemannHypothesis

The two premises therefore yield `RiemannHypothesis` by modus ponens, and
`Clay_RiemannHypothesis_Standard` is *definitionally* `RiemannHypothesis`
(`PF/Referee/StandardClayStatements.lean:36-37`), which is in turn the literal

```lean
∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1/2
```

**The premise set contains the conclusion.** The theorem is valid; it carries no
information. The corpus does not conceal this — the bundle's own docstring calls
its fields "three published-open fields" and the citation Props are explicitly
labelled "carried as a substrate-tier hypothesis". The defect is that the r301
*headline* presents the result as "the framework's TOTAL Millennium position"
without that qualification travelling with it.

**Obligation O-CIRC:** every premise of any candidate central theorem must be
checked against every conjunct of its conclusion for definitional containment,
and the check must be mechanical, not editorial. The full list for the current
top-level theorem is in `COMPLETION_THEOREM_DRAFT.md` §6.

### 3.2 The α-derivation obligation

The nine α-values are `noncomputable def`s at
`PF/CrossMillenniumSharedInvariants.lean:64-85`:

```
α_Poincaré = 1     α_Hodge = φ         α_BSD = 3π/4
α_P        = √2    α_NP    = φ + 1/4   α_NS  = 3π/2
α_YM       = 2     α_RH    = 3/2       α_QG  = √(2π)
```

`AlphaSkeletonUniqueness_r128` proves the nine-tuple is rigid given eight
structural laws {L1–L5, I6, I7, I9}. The provenance audit of those eight laws
returns, in its own summary table:

| aspect | finding |
|---|---|
| laws with provenance class **A** (intrinsic PF theorem) | **0** |
| laws with class D or E (definitional / trivial arithmetic) | **7** (all but L5) |
| laws with class **F** (target-encoded) | **8** (all) |
| laws formally using mathlib Galois API | **0** |
| load-bearing narrative-gap law | **L5** |

and its status statement, quoted exactly:

> the solution space of the r128 `StructuralLaws` is one-anchor rigid under
> positivity, conditional on accepting the eight laws as inputs; none of the
> eight laws has an intrinsic PF-substrate derivation, and L5 is the unique law
> whose narrative motivation has no formal counterpart anywhere in the corpus.

So layer (B) of the r301 headline — `α_NS = 3π/2 ∧ α_BSD = 3π/4 ∧ α_YM = 2 ∧
α_Poincaré = 1 ∧ α_NS = 2·α_BSD` — is a conjunction of `rfl`-facts about chosen
numerals plus one arithmetic identity `3π/2 = 2·(3π/4)`. `SubstrateTheoremContent_r216`
already says this in the kernel about `α_Poincaré = 1`:

> the field is closed by `rfl`. It records the numeral chosen in the definition.
> It is **not** a statement about Ricci flow, about Perelman's 2002–2003 proof,
> or about the Poincaré conjecture.

**Obligation O-ALPHA:** exhibit at least one α-value derived from the substrate
without that value, an equivalent equation, or a selected spectrum being placed
into the construction. Until then no α-value is a derived constant and the
framework has no predicted constants.

**STATUS 2026-09-07 — closed negatively on the route the corpus has.** r332
(§5) proves π is not a ratio of substrate trace-range quantities, and r123 had
already placed seven of the nine α-values outside that range. O-ALPHA is
therefore not merely undischarged but **undischargeable via the substrate's
K-theory**. It remains formally open only for a future substrate with a wider
invariant range — which does not exist.

### 3.3 The correspondence obligation — sector by sector

`Clay_*_Standard` for five of six sectors is **parameterised over an encoding**.
Whether the sector is the Clay problem depends entirely on the encoding. Read
literally on 2026-09-07:

| sector | Clay statement shape | encoding supplied | faithful? |
|---|---|---|---|
| **RH** | `∀ s, 0<re s<1 → ζ s = 0 → re s = 1/2` | none — unparameterised, on mathlib `riemannZeta` | **YES.** The statement is the real RH. |
| **P vs NP** | `¬ Surjective E.inclusion` | `ClassP`/`ClassNP` built from real Turing machines, poly-time bounds, Cook-1971 certificate definition | **YES, apparently.** Statement shape is faithful; needs a dedicated audit of `Machine`/`turingTimeComplexity`. |
| **Navier–Stokes** | `∀ u0, divFree u0 → hasGlobalSmoothSolution u0` | `hasGlobalSmoothSolution := NS3DRegularitySolutionV2`, a 5-conjunct predicate: a uniform Hadamard bound, three mathlib-availability flags, and a BKM-criterion clause | **NO.** The predicate does not assert global-in-time smooth existence. |
| **Yang–Mills** | `∃ T, satisfiesClayAxioms T ∧ massGap T > 0` | `Bridge5SubstrateQYM`; `satisfiesClayAxioms` is a 15-conjunct predicate **three of whose conjuncts are `Prop := True`** (`GlimmJaffe_OS_SU2_TypedAnchor`, `StreaterWightman_SU2_TypedAnchor`, `OsterwalderSchrader_SU2_TypedAnchor`) | **NO.** Vacuous anchors; finite-dimensional substrate model, not the continuum theory. |
| **BSD** | `∀ Ec, analyticRank Ec = algebraicRank Ec` | `algebraicRankV5 := manuscriptRankV5` and `analyticRankV5 := manuscriptRankV5` — **the same function** | **NO — vacuous by construction.** The equality is `rfl`. |
| **Hodge** | `∀ X c, isAlgebraic X c` | substrate surface type; `isAlgebraic` is "PF's 3-conjunct substrate predicate, **not literal geometric algebraicity by an explicit cycle**" (its own docstring) | **NO.** Substrate-level only. |

Two of these the corpus states outright. The BSD file's own scoping block:

> This is NOT a Clay BSD discharge for arbitrary `WeierstrassCurve ℚ`. For
> curves outside the 20-curve set, V5 returns `0` and equality is trivially
> `0 = 0`.

and the Hodge bridge's:

> Scoping: substrate-level only. […] The `isAlgebraic` is PF's 3-conjunct
> substrate predicate, not literal geometric algebraicity by an explicit cycle.

A stronger Hodge encoding exists and should be preferred wherever it applies:
`PF_HodgeEncoding_FullGeneral` in
`PF/AlgebraicGeometry/Voisin2007GeneralQuinticPrecision.lean:496` uses genuine
`AlgebraicCycleOnQuinticWitness` cycle witnesses.

**Obligation O-CORR:** for each sector, either prove a correspondence theorem
(framework encoding ⟹ standard object) or restate the sector on the standard
object directly. A sector without a correspondence theorem may not appear in a
central theorem's conclusion under the Clay name.

### 3.4 The determination obligation

`SubstrateTheoremContent_r216` proves in the kernel that the flagship
`PrincipiaFractalisSubstrateTheorem : PFSubstrateAntecedents →
PFSubstrateConsequences` **discards its antecedent** (`intro _h_antecedents`),
and that the consequences are independently provable. Its §1 shows the
antecedents are interchangeable with `2 + 2 = 4`.

It also states the test for repair, which this program adopts verbatim as the
definition of a real derivation:

> A proof of at least one consequence `Cᵢ` that genuinely uses an antecedent: a
> term whose elaboration *fails* when the antecedent hypothesis is removed from
> the context.

**Obligation O-DET:** exhibit one such `Cᵢ`.

### 3.5 The empirical-premise obligation

Some conclusions in the corpus are premised on measured quantities or on
numerically-verified but unproved correspondences (e.g. the Cohen 2025 transfer
operator's eigenvalue-zero agreement "at 150-digit precision on five pairs", and
the self-adjointness residual `‖T̃_N − T̃_N†‖/‖T̃_N‖ < 10⁻¹⁵` at `N ≤ 40`).

Numerical agreement at finite `N` is evidence, not proof. Any conclusion
downstream of it is empirical-premised and must be tagged as such in the central
theorem, never mixed into a mathematical conjunct.

**Obligation O-EMP:** every conjunct of a central theorem carries an explicit
mathematical/empirical tag.

---

## 4. COUNTERMODEL RISKS

Where the program is most likely to be *refuted* rather than merely stalled.

| # | risk | why it is live | what would settle it |
|---|---|---|---|
| **R1** | **The α-web has no rigid solution at all** | **STRENGTHENED by r332.** r124 proves the eleven invariants admit a one-parameter family. r128's rigidity is bought with L5 — and L5's only non-narrative justification route is now closed | A countermodel is already half-built: r124's family. Producing a *second* self-consistent α-assignment satisfying all eight r128 laws with a different anchor would end the rigidity claim outright |
| **R2** | ~~L5 is underivable in principle~~ | **REALISED 2026-09-07.** The test statement is **true**: r332 proves `∀ a b ∈ ℤ[1/3], b/a ≠ π`. L5 can never be derived on the substrate's K-theoretic route, so the α-skeleton is ungrounded there | **SETTLED — see §5.** The risk was real and it materialised. What remains open is only a future substrate with an invariant range wider than `ℤ[1/3]`, which does not exist |
| **R3** | **The substrate is too weak to see any Clay problem** | Layer 1 is a UHF-type C*-algebra. Nothing in the completion construction mentions ζ, elliptic curves, Hodge classes, or Navier–Stokes. J1 and J2 may not merely be unproved but unprovable for lack of expressive contact | Exhibit *any* nonvacuous theorem whose statement mentions both `TimelessFieldCompletion` and a standard object, and whose proof uses a substrate property |
| **R4** | **The YM encoding is inconsistent, not just vacuous** | `satisfiesClayAxioms` requires `0 < Δ ∧ 1 ≤ Δ ∧ Δ ≠ 1` alongside twelve analytic conjuncts on a finite-dimensional model. If the conjunction is uninhabitable, `∃ T, …` is false and the YM sector is not merely unfaithful but refuted on its own encoding | Exhibit an inhabitant of `Bridge5SubstrateQYM` satisfying all fifteen conjuncts, or prove none exists. Note the precedent: the corpus already found a "structurally-uninhabitable Prop" in an earlier RH route (V3) and replaced it |
| **R5** | **`KatoRellichInput` contamination** | The gate (F4) records a module *proved false by its own file*. If any live chain cites it, that chain is unsound, not just weak | Reachability check from every central-theorem candidate |
| **R6** | **Encoding drift between near-identical names** | r128 found the corpus carries two different reals under near-identical names: `framework_alpha.a_PvNP = 5/4` vs `α_NP = φ + 1/4 ≈ 1.868` | A name-collision audit across the α-namespace |

R1 and R2 were the two that would end the program rather than delay it. **R2 has
now materialised.** R1 is correspondingly stronger: with L5's justification route
closed, nothing non-narrative remains to defend the rigidity claim.

---

## 5. THE L5 STEP — DONE 2026-09-07, VERDICT NEGATIVE

The first edition named settling L5 as the next decisive step. Pablo authorised
it; it is done. **`PF/AlphaL5PiScalingObstruction_r332.lean`**, kernel-green,
exactly the mathlib three axioms, zero `sorryAx`, non-vacuity proved.

```lean
theorem pi_not_ktheoretic_ratio
    {a b : ℝ} (ha : MemZ13 a) (hb : MemZ13 b) (h0 : a ≠ 0) : b / a ≠ Real.pi
```

`MemZ13` (r123) is membership in `ℤ[1/3]`, exactly the range of the substrate's
unique trace on `K₀(T∞)` — its complete classifying invariant, carried onto
`ℤ[1/3] ⊂ ℝ` isomorphically (Glimm/Elliott). `ℤ[1/3] ⊆ ℚ`, so any ratio of its
elements is rational; π is not.

**Verdict: PROVABLE — the negative branch.** L5 (`α_NS = α_RH · π`) has no
derivation available through the substrate's K-theory.

Three consequences, all recorded in the kernel:

1. **Join J1 is closed negatively.** r123 had shown the α-*values* are outside
   the trace range (seven of nine). r332 shows the *ratio* L5 needs is outside it
   too — so the gap cannot be closed by relating two α's to each other instead of
   deriving each one. That was the remaining escape route.
2. **The framework has no derived constants on the route it has.** L5 is what
   makes the α-skeleton rigid; without an intrinsic L5, r124's one-parameter
   family is the honest picture. The corpus should stop describing the nine
   α-values as derived.
3. **r332.D records the other half in the kernel:** `α_NS / α_RH = π` is provable
   by `ring` after unfolding the two `def`s. The identity is true *of the chosen
   numerals* and unreachable *from the invariant*. That is exactly what
   "definition-or-convention" means, stated as a theorem rather than a judgement.

Two additions beyond the recommended wording: **r332.E** proves the hypotheses
are satisfiable, so the result is not vacuous; **r332.F** records that the
`a ≠ 0` hypothesis does no work (in Lean `b/0 = 0 ≠ π`), because an unused
premise can be mistaken for the thing making a statement true.

**Scope, narrowly:** this closes L5 against the K-theoretic trace route — the
route the corpus actually has (r113, r123). It does not address a hypothetical
future substrate whose invariant range is not confined to `ℤ[1/3]`. Per charter
§8, no outcome here bears on any Clay problem and none revives N2/N3/N4.

---

## 5b. NEXT DECISIVE STEP

**Superseded 2026-09-17.** The prior entry ("specify a central theorem") is
discharged: §1 specifies it, the kernel proves it, and r337 strengthened it.

**Next: make O-CIRC mechanical.**

§3.1 states the obligation as *"every premise of any candidate central theorem
must be checked against every conjunct of its conclusion for definitional
containment, and the check must be mechanical, not editorial."* It is currently
editorial. r337 is the proof that this matters: a dead hypothesis sat in the
project's central theorem, and it was found by one person reading 2467 lines,
not by a tool. There is no reason to believe it is the only one.

The deliverable is an auditor that, for a named theorem, reports:

1. **Dead premises** — hypotheses (and structure fields of hypotheses) that the
   proof term never consumes. Mechanically decidable: drop the field, rebuild;
   if it compiles, it was dead. r337 would have been found automatically.
2. **Contained premises** — hypotheses that definitionally unfold to a conjunct
   of the conclusion. This is the `D2`/`D3`/`D5` failure mode already recorded in
   `UNIFICATION_COUNTERMODEL_LEDGER.md:57-62`, where advertised Clay discharges
   turn out to be `rfl` identities returning their own inputs.
3. **Vacuous premises** — fields of type `Prop := True`, `: True := trivial`, or
   any inhabitant obtainable without the hypothesis.

Run it first against `T_infinity_rigidity` (expect: clean, post-r337), then
against `r301` and the `ClayClosureBundleUniversal` chain, where §3.1 already
predicts it will fire.

This converts the sharpest open obligation from a reading task into a gate that
runs on every build, which is what directive §7 asks of the kernel-trust standard.

**`B-N51` — CLOSED 2026-11-29** (`04118c7f`,
`PF/Referee/BN51DualCitationAggregateAudit_2026_11_29.lean`, three-axiom bar).
The original bullet is kept verbatim below, per this document's convention.

The audit returns three findings, each now a theorem rather than a note:

1. **Eight fields, four propositions.** Each leg's two fields are the *same*
   Prop under two citation names — r299 says so itself ("per-leg consistency
   proved via `Iff.rfl`"), but the consequence is that the bundle is a
   FOUR-hypothesis record wearing eight labels. Dual anchoring is bibliographic
   provenance, not logical strength:
   `Dirichlet1858_PowerSeriesLimit_EqualsProductForm`, `Xi_Positive_At_15`,
   `PrincipiaTractalis.RiemannHypothesis`, `AlphaOfClass_CanonicalPair`.
2. **One of the four IS the conclusion's first conjunct — §3.1's prediction
   fires.** `Clay_RiemannHypothesis_Standard` is definitionally
   `PrincipiaTractalis.RiemannHypothesis` (`StandardClayStatements.lean:36`),
   i.e. the literal `∀ s, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1/2`,
   and two of the eight fields have exactly that type. The headline six-axis
   implication therefore carries **no information on the RH axis**: that
   conjunct is a projection of the hypothesis, and either field discharges it
   alone. The containment sits **one `def` deep**, invisible to a text search of
   the conclusion — which is precisely why §3.1 requires the check to be
   mechanical rather than editorial.
3. **The other five axes survive intact.** `Clay_PvsNP_Standard`,
   `Clay_NavierStokes_Standard`, `Clay_YangMillsMassGap_Standard`,
   `Clay_BSD_Standard`, `Clay_Hodge_Standard` are each parameterised on a PF
   encoding and none of the four hypotheses has any of their types, so that
   implication is **not** circular. `five_axes_without_rh` extracts it as the
   statement a referee should be shown. They remain conditional interfaces
   (class C5), not discharges.

Nothing in r299 was deleted, weakened or renamed; the audit is additive in the
manner of r216.

**Original bullet, kept verbatim:**

> **Parallel, cheap, no build required:** close `B-N51` by auditing the eight fields
> of `ClayClosureBundleDualCitationAggregate` (r299:116) — still open, still the last
> unaudited premise bundle feeding r301.

## 6. WHAT THIS PROGRAM DOES NOT SAY

- It does not say the corpus is dishonest. The corpus's in-file docstrings are
  candid — repeatedly more candid than its headline theorem names and its prose
  chapters. `r216` puts that gap in the kernel deliberately.
- It does not say the mathematics is worthless. The r331b endpoint is real
  unconditional analysis. The substrate tower is a real construction. The
  negative results are real theorems.
- It does not retract anything. Nothing here changes a single `.lean` file.
- It does not authorise a push. Public HEAD remains `96c71da7`.

---

## 7. SECTION 10 REPORT ORDER

Every orchestrator report against this program uses the directive's order,
verbatim:

1. central theorem status
2. what became proved
3. what became disproved-or-weaker
4. current blocking obligation
5. assumption-or-circularity changes
6. kernel-and-rebuild status
7. decision required from Pablo
8. next decisive action

---

*Opened 2026-09-07 on `r331b-provenance`. Central theorem status: UNSPECIFIED.
L5 settled negatively (r332). Next decisive step: specify a central theorem.*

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


### J2 — ANSWERED 2026-12-02. The row above is preserved as written.

**The label "narrative only" is wrong in both directions.** The edge exists, and
what it carries is a change of units. `PF/Referee/J2AlphaSectorUnitChange_2026_12_02.lean`,
10 theorems, rc=0, three-axiom bar; ledger entry **90**.

**Measured first**, over all 10,921 `PF/**/*.lean` sources, comments and
docstrings stripped and statements separated from proofs:

| | |
|---|---|
| files naming an α identifier | **258** |
| theorem **statements** naming an α identifier *and* a standard object | **94** |
| …via the **opaque** `alpha_of_class` only | **64** |
| …carrying a **real α-value** | **30**, across 13 files |

H3 ran this test for the *substrate* and found the vocabularies never meet.
**J2 is a different edge and had never been run.** The 64 `alpha_of_class`
statements are `AlphaRealizationNoGo` territory — that function is opaque and any
realisation on the canonical pair is *equivalent* to `ClassP ≠ ClassNP`.

Of the 30 real-α statements, most co-mention inside a **conjunction** whose
conjuncts do not relate the two. `bsd_rank_blind_universal_concordance` is the
pattern: (U1) quantifies over `WeierstrassCurve ℚ`, (U3) compares
`bsd_distinguished_eigenvalue` to `alpha_RH`, and no conjunct holds both. Where
an α-relation *is* a hypothesis to a sector conclusion —
`wave57BSD_cascade_into_wave56BSD` takes
`(α_RH * α_NS = α_NS + α_BSD) → BSD_RankZero_E32a3_Statement` — the identity is
provable (`3/2 · 3π/2 = 3π/2 + 3π/4`, both `9π/4`), hence **inert** by O-DET.

**The real edge is `PF/QuantumGravity.lean`**, and it is genuine:
`riemannZeta 2 = (alpha_QG : ℂ)^4 / 24` and
`riemannZeta 4 = (alpha_QG : ℂ)^8 / 1440` are correct, non-vacuous theorems
about **mathlib's** `riemannZeta`. That file also states the J2 claim outright:

> "The framework's QG sector (substrate-rigid `α_QG = √(2π)`) **algebraically
> determines** the RH sector's even-integer ζ-values up to rational constants."

> "This is structural OVER-DETERMINATION: any one of the three axes fixes ζ(2).
> The three witnesses must be MUTUALLY CONSISTENT — and their consistency is
> exactly the substrate-rigidity of the α-skeleton."

**Both sentences are refuted; the theorems they describe are not.** Proved:

1. **The bridge contains no ζ.** `alpha_QG ^ 4 / 24 = π² / 6` is an identity of
   reals, and `alpha_QG` is *defined* as `Real.sqrt (2 * Real.pi)`
   (`QuantumGravity.lean:76`). So the bridge factors as *(a mathlib closed form —
   Euler's `riemannZeta_two`)* ∘ *(an arithmetic identity)*, and **neither factor
   mentions the substrate**. Same for `ζ(4) = π⁴/90`.
2. **The parameter is free.** For every `c > 0`, `√(cπ)` witnesses ζ(2) by the
   same identity: `riemannZeta 2 = (√(cπ))⁴ / (6c²)`. `α_QG` is `c = 2`.
3. **A counterfeit axis does the same work.** `√(3π)` witnesses ζ(2) exactly as
   well, so "α_QG determines ζ(2)" has the content of "√(3π) determines ζ(2)" —
   none. Same shape as `r124`'s one-parameter solution variety, and as the
   α-peaks being lattice points.
4. **The "three-axis over-determination" is one fact with three substitutions.**
   For every `r ≠ 0`, `ζ(2) = (rπ)² / (6r²)`. The three witnesses are `r =` their
   own value; their mutual consistency is **division**, not rigidity.
5. **Direction.** That file proves `ζ(2) = α_QG⁴/24` *and*
   `α_QG⁴ = 24·ζ(2)`. A determination is not symmetric with its own inverse;
   two mutually derivable equalities are one fact in two notations.

**Verdict — an upgrade, not a demotion.** J2's row should read **"PRESENT BUT
UNIT-CHANGE"**, not "narrative only". The edge is machine-checked; what it
carries is a renaming. An α-value *defined* as a multiple of a power of π cannot
inform a π-closed-form, because the closed form is what fixes the constant.

That is strictly more informative than "narrative only", and a sharper negative:
H3 found that the substrate and the standard objects never meet; J2 finds that
where α-values and standard objects **do** meet, the meeting is an identity whose
parameter is free.

**Not said.** No theorem in `PF/QuantumGravity.lean` is withdrawn — every one is
true and correctly proved, and `ζ(2) = α_QG⁴/24` is a pleasant way to write
Euler's result; the finding is about what such a theorem can be *evidence for*.
Not a claim that the α-values are arbitrary: `α_P` and `α_NP` are IBM-Quantum
measurements and `entry_alpha_values` registers the set `.posit`. Nothing here
touches J1 (closed negatively by r332) or J3 (`O-CORR`).

**A correction landed with this, to the same day's own work.** The 2026-12-02
P-vs-NP entry said `KatoRellichInput` "is not provable and is a real gap". It is
**proved false** — `PF/Operators/KatoRellichDischarge.lean` gives
`KatoRellichInput_false` for every `α > 1/2` by Hellinger–Toeplitz, with named
instances at both P-vs-NP α-values, and `KatoRellichInput_iff_alpha_nonpos`
showing the Prop holds only when its own antecedent is vacuous. So
`VAlphaExplicit`'s two named "open inputs" are closed in **opposite** directions
— one provable hence inert, one refuted hence vacuous — and **neither leaves a
live conditional**. The module's new §2b states it in the kernel. This is the
`R5` row, and it confirms what H2/R5 recorded on 2026-12-01.


### J3 / O-CORR, P-vs-NP sector — ANSWERED 2026-12-03. §3.3's row is preserved as written.

**§3.3's row for P vs NP is wrong, and the audit it asks for was already done.**
That row reads *"**YES, apparently.** Statement shape is faithful; needs a
dedicated audit of `Machine`/`turingTimeComplexity`."* The audit exists —
`PF/TuringEncoding/InClassPRepair_2026_10_08.lean`, dated **2026-10-08**, two
months before the row was written — and its verdict is the opposite.
`PF/Referee/J3PNPCorrespondence_2026_12_03.lean`, 11 theorems, rc=0; ledger
entry **91**.

#### The sector's Clay statement is a theorem, not a hypothesis

`Clay_PvsNP_Standard PF_CanonicalComplexityEncoding` is **equivalent** to
`ClassP ≠ ClassNP` — the corpus states that biconditional itself
(`Clay_PvsNP_Standard_at_canonical_iff_classes_distinct`). And
`ClassP ≠ ClassNP` is proved **with no hypothesis**
(`InClassPRepair_2026_10_08.lean:524`), because the legacy `InClassP` carries a
specification defect:

```lean
theorem legacy_accepts_const (M) (hinv : ∀ x c, M.accepts (x ++ c) ↔ M.accepts x) :
    ∀ s, M.accepts s ↔ M.accepts []          -- x := [], and [] ++ c = c
theorem legacy_ClassP_eq_pair : ClassP = {∅, Set.univ}
```

The trailing-input clause at `x := []` forces the decider's accept predicate to
be **constant**, so `ClassP` has two members; `Lfirst` is in `ClassNP` and not in
`ClassP`, and the separation is one line. The repair file's author:

> "the P≠NP statement is not merely about a proxy, it is a one-line consequence
> of the specification defect. Nothing in the fractal-operator route is doing any
> work."

**O-CORR verdict for this sector: NOT FAITHFUL.** The separation is a fact about
a mis-stated definition, not about complexity classes.

#### A correction to this session's own work

`AbsoluteCapstoneInheritedScope_2026_12_02` said **three** of
`SimultaneousClayClosureBundle`'s seven fields suffice, and described
`pnp_classes_distinct` as the P-vs-NP half being *assumed*. It is **provable**,
so **two** suffice — and both survivors are RH residuals, one of which
(`HilbertPolyaProgramConjecture`) its own definition site documents as "PUBLISHED
CONJECTURE; not a theorem". The six-axis simultaneous closure therefore reduces
to: *assume two RH residuals, get RH; the other five axes are unconditional on
their encodings.* Proved as `simultaneous_closure_from_two_fields`. A correction
block was added to that module; nothing in it was deleted.

#### The new mathematics: `ClassP_Step` is a PROPER subclass

The repair file also supplies the **faithful** carrier — a real machine model
with time *derived* not a free field, `CertBlind` a condition on the program,
`IsPolyBound f := ∃ c k, f n ≤ c(n+1)^k` (fixing the legacy `T 0 = 0` bug), and a
textbook Cook-1971 `VerifiesInTime`. It proves `ClassP_Step ⊆ ClassNP_Step`,
exhibits `Lfirst ∈ ClassP_Step`, leaves `PvsNP_Step` **deliberately open**, and
names its own gap (2):

> "So 'P is a nontrivial class' is **exhibited, not proved in the strong
> sense**."

**Gap (2) is now closed.** The argument:

1. **`TM` is countable** — `states : ℕ`, and every other field is a function
   between finite types, so `TM` injects into `Σ n, TMData n` with finite fibres.
2. **A machine's language does not depend on its time bound.** This is the
   content, and it is exactly what the legacy carrier could not express. Halting
   states are *fixed points* of `step`, so the verdict is stable once halted
   (`run_of_le_halted`); hence `DecidesInTime M L T` for any admissible `T`
   forces `L = langOf M`, where `langOf M = {x | ∃ t, halted ∧ verdict = true}`.
   **The time bound certifies halting; it does not select the language.**
3. So `ClassP_Step ⊆ Set.range langOf`, a countable set of languages.
4. `Set BinString` is uncountable (`2^ℵ₀ > ℵ₀` via `Cardinal.cantor`, with
   `BinString` infinite by the all-zero strings). Hence
   **`ClassP_Step ≠ Set.univ`**: some language is not in `ClassP_Step`.

#### What this does not settle

It does **not** bear on `PvsNP_Step` and brings it no closer — properness of
`ClassP_Step` inside *all* languages is not separation from `ClassNP_Step`, and
the repair file's deliberate silence there is correct and preserved. It does
**not** name a language outside `ClassP_Step`: the argument is **cardinality**,
not diagonalisation. Gap (3) of the repair file — no reductions, no Cook–Levin,
no complete problem — is untouched and stays open. It withdraws **no** theorem:
`legacy_ClassP_ne_ClassNP` and the unconditional Clay discharge are true; what is
added is that they are true for a reason that is not complexity theory. And it
does **not** connect `ClassP_Step` to `H_α`, `α_P = √2` or `α_NP = φ + 1/4` —
that the faithful carrier is **α-web-independent is its chief virtue**, and J2's
verdict is why.

#### Where the three joins now stand

| join | status |
|---|---|
| **J1** substrate → α | CLOSED NEGATIVELY (r332) |
| **J2** α → sector | **PRESENT BUT UNIT-CHANGE** (2026-12-02) |
| **J3** encoding → Clay | **P-vs-NP sector: NOT FAITHFUL** (this entry). NS, YM, BSD, Hodge already recorded NOT faithful in §3.3. RH is the one faithful row — unparameterised, on mathlib's `riemannZeta`. |

So of the six sectors, **one** carries a faithful statement, and that one is RH,
whose Clay statement the corpus does not discharge (it reduces it to two named
residuals, one a published conjecture).
