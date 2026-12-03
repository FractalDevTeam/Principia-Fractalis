# Lean per-module status coverage — 2026-12-02 (THIRD revision, and the last by regex)

## Three figures, two of them mine and wrong

| shipped | figure | why it was wrong |
|---|---|---|
| first | 223 claim-makers declare no scope | scope vocabulary too narrow; **and** the claim detector fires on ordinary mathematics (`complete`, `closure`, `master` are C*-algebra and PDE words here) |
| second | the `MinimalRigidityForces*` family is "46 of 46 self-declaring" | **far too generous** — it counted `parametric` (45 of 46) and `ZERO project axioms` (46 of 46) as declarations. Hygiene is exactly what this record rules does not count, and in this family *parametric* means the clause is stated over the substrate assignment, which is a **strengthening** claim, not a limit. Counted backwards. |
| **this one** | **13 of 46** carry a genuine limit declaration | tiered, and each tier is a limit on what is established |

**Stop iterating the pattern.** Three passes produced three answers. The
instrument for "does this module declare its scope" is reading; what follows is
what survived reading.

## The rigidity family, by tier

| tier | count |
|---|---|
| an audit adjudication (`#audit_premises` / `CONTAINED` / `DECLARED REDUNDANCY`) | **3** |
| labels a conjunct *re-exported* or *alpha-independent* | **8** |
| explicit limit language (not-a-discharge / does-not-prove / remains-open) | **4** |
| **at least one of the above — genuinely declared** | **13** |
| only `parametric` and/or hygiene — **not** declared | **33** |

The 3 adjudications are the standard the other 33 should meet. One reads:

> "Under the new substrate statements they are hypotheses, and
> `#audit_premises` reports them CONTAINED. **That report is correct.** They are
> kept, not deleted, for one reason: the clauses are true, and these bundles are
> cited elsewhere as complete layer enumerations…"

That is exemplary: it names the finding, accepts it, and gives the reason for
keeping the clauses. **It also tells us what the honest scope of the family is**
— a conjunct that is re-exported or alpha-independent does not follow from the
rigidity hypothesis, and a conjunct that is literally a field of the hypothesis
is returned rather than derived.

## The 190 undeclared, decomposed by what the claim theorem is ABOUT

Classifying by the claim theorem's statement rather than the filename — the
filename is what mis-fired the first time:

| | |
|---|---|
| alpha-identity modules (claim mentions two or more alpha constants) | **74** |
| mathematics infrastructure | **83** |
| neither | **33** |

**The alpha family is 74, not the 58 I first counted** — `^Alpha.*Bundle$` missed
16, including `AlphaHodgeHyperbolicLadderBridges`,
`AlphaNPHodgeCrossPowerProducts` and
`AllNineAlphaNumericalBrackets_2026_06_24`. Reading them confirms they are all
the same kind: a classical identity with alpha-labels substituted — Machin's
formula as `pi/4 = alpha_BSD/3`, the Basel problem as `alpha_QG^4/24`,
Gelfond–Schneider as `(alpha_YM^alpha_P)^alpha_P = 4`, cosh/sinh at
`log alpha_Hodge` giving Lucas numbers. `AlphaIdentityFamilyStatus_2026_12_02`
states that family's status and proves the representative case; its coverage
claim should read **74**, not 58.

## What is actually left, named

### The 33 rigidity modules with no genuine declaration

* `MinimalRigidityForces143ProblemCoherence`
* `MinimalRigidityForcesAlphaArchitecturalIdentities`
* `MinimalRigidityForcesAlphaBasisDecomposition`
* `MinimalRigidityForcesAlphaSkeletonLogLayer`
* `MinimalRigidityForcesConsciousnessMassBridge`
* `MinimalRigidityForcesCosmologicalSuppression`
* `MinimalRigidityForcesCrossMillenniumMoreInvariants`
* `MinimalRigidityForcesCrossMillenniumSharedInvariants`
* `MinimalRigidityForcesFrameworkExperimentalWins`
* `MinimalRigidityForcesGraphIsomorphismPrediction`
* `MinimalRigidityForcesH3CombinatorialStructure`
* `MinimalRigidityForcesH3CoxeterGeometry`
* `MinimalRigidityForcesH3UnifiedAlgebraicStructure`
* `MinimalRigidityForcesHermitianRealization`
* `MinimalRigidityForcesHodgeGroundStateClean`
* `MinimalRigidityForcesIBMGaloisPair`
* `MinimalRigidityForcesIBMNineWayBound`
* `MinimalRigidityForcesIBMSearchRange`
* `MinimalRigidityForcesIITPhiThreshold`
* `MinimalRigidityForcesIITSaturationIdentity`
* `MinimalRigidityForcesM1Glueball`
* `MinimalRigidityForcesModularSphereBridge`
* `MinimalRigidityForcesNeutrinoRatio`
* `MinimalRigidityForcesNonClayAlphas`
* `MinimalRigidityForcesNonClayAlphasExtended`
* `MinimalRigidityForcesNonClayAlphasFinal`
* `MinimalRigidityForcesParticlePhysicsCapstone`
* `MinimalRigidityForcesPerelmanAnchoredCascade`
* `MinimalRigidityForcesPerelmanWEntropyScaling`
* `MinimalRigidityForcesPiRationalSubstructure`
* `MinimalRigidityForcesScalarFingerprints`
* `MinimalRigidityForcesSharpBracketSaturation`
* `MinimalRigidityForcesSpectralGapContent`

### The 33 that are neither alpha nor infrastructure

* `PF.AlphaGoldenTrigIdentitiesBundle`
* `PF.AlphaMachinFormulaBundle`
* `PF.Ch09QuantumEnhancementRefutationAttempt`
* `PF.ClassicalAnchoringMetaCapstone_2026_06_17`
* `PF.Lambda0CrossClassStructure_2026_06_25`
* `PF.Lambda0SquaredClosedForms_2026_06_25`
* `PF.PerelmanCascadeComplete_r127`
* `PF.PrincipiaFractalisMillenniumPositionAtHEAD_r302`
* `PF.PrincipiaFractalisMillenniumPositionUniqueness_r303`
* `PF.Referee.MinimalRigidityForces143ProblemCoherence`
* `PF.Referee.MinimalRigidityForcesAlphaSkeletonLogLayer`
* `PF.Referee.MinimalRigidityForcesCosmologicalSuppression`
* `PF.Referee.MinimalRigidityForcesCrossMillenniumMoreInvariants`
* `PF.Referee.MinimalRigidityForcesFrameworkExperimentalWins`
* `PF.Referee.MinimalRigidityForcesGraphIsomorphismPrediction`
* `PF.Referee.MinimalRigidityForcesH3CoxeterGeometry`
* `PF.Referee.MinimalRigidityForcesH3UnifiedAlgebraicStructure`
* `PF.Referee.MinimalRigidityForcesHodgeGroundStateClean`
* `PF.Referee.MinimalRigidityForcesIBMNineWayBound`
* `PF.Referee.MinimalRigidityForcesIBMSearchRange`
* `PF.Referee.MinimalRigidityForcesIITPhiThreshold`
* `PF.Referee.MinimalRigidityForcesIITSaturationIdentity`
* `PF.Referee.MinimalRigidityForcesM1Glueball`
* `PF.Referee.MinimalRigidityForcesNeutrinoRatio`
* `PF.Referee.MinimalRigidityForcesParticlePhysicsCapstone`
* `PF.Referee.MinimalRigidityForcesPerelmanAnchoredCascade`
* `PF.Referee.MinimalRigidityForcesPerelmanWEntropyScaling`
* `PF.Referee.MinimalRigidityForcesPiRationalSubstructure`
* `PF.Referee.MinimalRigidityForcesSpectralGapContent`
* `PF.Referee.PFFrameworkAbsoluteCapstone`
* `PF.SpectralGapClosedForm_2026_06_25`
* `PF.TuringEncoding.Cohen2025_PNeqNP_Spectral_NamedAnchors_2026_06_19`
* `PF.VAlphaNotConfining_r348`

Several appear on both lists; that is not double counting, it is the same module
classified on two different axes (family membership, and declaration status).

## Instrument lesson, stated so it is not repeated

Keyword classification of *honesty language* does not converge. Scope language
has no fixed vocabulary, hygiene claims look like scope claims to a regex, and a
word can mean the opposite of what the pattern assumes (`parametric`). Three
iterations, three answers, two of them wrong in opposite directions. Sample and
read; quote the tiered count, never a single number.


---

## RESOLVED 2026-12-02 — the 33 rigidity modules, and what reading their proofs found

`PF/Referee/MinimalRigidityFamilyStatus_2026_12_02.lean` (13 theorems, rc=0,
twelve on the three-axiom bar) is the family-level status unit, registered as
ledger entry **87** (`entry_rigidity_family_status`, both kernel gates bumped
together: `ledger_coverage = 87`, 41 register rows = 41 `rfl`, 12 not-proved
unchanged).

### The finding, which no docstring in the family states

**The standard hypothesis set pins all ten α-axes to named constants.** That is
`unified_alpha_skeleton_forced_by_minimal_invariants`, already in the corpus:
under `UnifiedMinimalInvariants u` plus the Poincaré anchor and three positivity
hypotheses, sector 1's six axes and sector 2's four are each forced to a
constant.

So a clause written over `u` is **not** a general statement about assignments
satisfying the invariants. The parameter ranges over a singleton.

`MinimalRigidityForcesBSDConcordance` — one of the better-declared 13 — shows
the mechanism in its own proof. It advertises:

```
  (B1) `bsd_distinguished_eigenvalue < u.sector1.a_RH` parametric.
```

and then its first move destructures the skeleton theorem to obtain
`u.sector1.a_RH = 3/2`, builds `h_RH_match`, and discharges every *parametric*
clause as `rw [h_RH_match]; exact <an unconditional lemma>`. **The parameter is
eliminated, not used.**

This is why my second figure was wrong in the direction it was. I had read
`parametric` as a strengthening claim. It is neither a limit nor a
strengthening; on these axes it is cosmetic.

### What the module proves

| § | content |
|---|---|
| §1 | the pinning, re-exported per axis (`pinned_a_RH`, `pinned_a_NP`) |
| §2 | **the law, in full generality**: for *any* ten-place predicate `Q`, the parametric clause and its constant instance are equivalent under the standard hypotheses (`parametric_clause_is_its_constant_instance`) |
| §3 | the law **instantiated on the real clauses** (B1), (B3) — each equivalent to a closed statement about `3/2`, and that statement then proved with **no substrate hypothesis**, from the α-independent rank-blind bracket alone |
| §4 | the re-export case: a conjunct holding unconditionally is not forced by any hypothesis; instantiated on (B5), the clause BSDConcordance itself labels "re-exported, α-independent" |
| §5 | the **CONTAINED** case by projection — three clauses are literally *fields* of `UnifiedMinimalInvariants`, and the one-line field accesses are the demonstration |

§2 is the deliverable: the other 33 modules can cite one theorem instead of
repeating prose, and it covers every clause in all 46.

### What it does not say

Not that the family is empty, wrong or unproved — every capstone is a real
theorem, and the pinning it rests on
(`framework_alpha_unique_under_perelman_anchor_minimal`) is substantial
mathematics the module neither touches nor claims credit for. The finding is
about **reporting**: a clause over `u` reads as more general than it is.

Nothing is withdrawn. Per the exemplar's own reasoning — quoted in §5 — dropping
true clauses to quiet an instrument would be the wrong trade.

No formal link is asserted between `UnifiedMinimalInvariants` (ten axes) and the
eleven-invariant `AlphaWeb` of `AlphaWebDegreesOfFreedom_r124`. Distinct
objects; borrowing that file's rank-8-in-nine-unknowns result here would be the
overreach this record exists to prevent.

### Two instrument notes

**A duplicate-constant check that came back clean.** `bsd_distinguished_eigenvalue`
is opened into `BSDGaloisPairConcordance` from `MillenniumSix`, and the earlier
`PolylogEigenvalueConjecture` incident was exactly this shape — two constants,
one name, an `open` silently retargeting a statement. Checked before writing:
there is **one** definition, `MillenniumSix.bsd_distinguished_eigenvalue :=
phi / Real.exp 1`. `H3ExponentUnification` has a differently-*named*
`bsd_distinguished_eigenvalue_H3`, so no shadowing. The trap did not fire this
time because it was tested, not assumed.

**An empty axiom bar that is correct.** `unconditional_conjunct_is_not_forced`
prints no axioms. That is pure propositional logic with no real number in its
statement, and is *not* the diagnostic signal of a `Prop := True` marker — which
is an empty bar on a statement that mentions `ℝ`. The module says so in place so
a referee reading the bar does not draw the wrong conclusion.


---

## The OTHER 33, read 2026-12-02 — 20 were already covered, and 1 of the 13 was a real defect

The second list ("neither α-identity nor mathematics infrastructure") decomposes
on reading, and most of it was never new work:

| | |
|---|---|
| already in the 46-module `MinimalRigidityForces*` family, i.e. covered by `MinimalRigidityFamilyStatus_2026_12_02` | **20** |
| genuinely uncovered remainder | **13** |

All 20 are also on list A. The codex note that "several appear on both lists"
understated it: **every** rigidity entry in list B is on list A.

### The 13, by what reading them found

| verdict | modules |
|---|---|
| **α-identity family, missed by the ≥2-α-constants test** | `AlphaMachinFormulaBundle` (Machin 1706 as `α_BSD/3`), `AlphaGoldenTrigIdentitiesBundle` (`cos(π/5) = α_Hodge/2`) — both plainly this family, both outside the 74. **So 74 is a floor, not a count.** |
| **already honest, vocabulary not in the keyword list** | `PerelmanCascadeComplete_r127` — its "Honest accounting" section says outright "It is **not** a derivation of the α-values from the substrate… The five structural laws remain to be derived; that is the open problem this cascade isolates", and `cascade_complete`'s docstring opens "Conditional on the five structural laws". Nothing owed. |
| **self-declaring negative results** | `VAlphaNotConfining_r348`, `Ch09QuantumEnhancementRefutationAttempt` |
| **self-declaring aggregate** | `ClassicalAnchoringMetaCapstone_2026_06_17` (`: True := trivial`, and its header says "does not introduce new theorems"), `PrincipiaFractalisMillenniumPositionUniqueness_r303` (header: the `Subsingleton` is Lean's **proof irrelevance** on an 11-field `Prop` structure) |
| **λ₀-spectrum mathematics** | `Lambda0CrossClassStructure`, `Lambda0SquaredClosedForms`, `SpectralGapClosedForm` — identities that hold *of* defined constants, same shape as the α family |
| **not yet read in full** | `PrincipiaFractalisMillenniumPositionAtHEAD_r302`, `PFFrameworkAbsoluteCapstone` |
| **A REAL FINDING** | `Cohen2025_PNeqNP_Spectral_NamedAnchors_2026_06_19` → see below |

### A false alarm worth recording

`Ch09QuantumEnhancementRefutationAttempt` refutes a manuscript claim (ch09's
`η ≈ 1.31` at 1000 qubits; the true value exceeds `10¹¹`). I went to check
whether the book still carried the error. **It does not** — `ch09_spectral_unity.tex`
lines 404–417 carry the correction in place, quote the original verbatim, give
`η = 1.44×10¹²`, and a `Verification status (2026-07-23)` block at line 527
records the whole refutation. Already repaired. Caught by reading the chapter
rather than trusting the module's name.

## THE FINDING: a named open input that is provable

`PF/Referee/PNPSpectralVariationalInputVacuity_2026_12_02.lean` — 13 theorems,
rc=0, ledger entry **88**.

`PF/Operators/VAlphaExplicit.lean` names two remaining mathlib gaps as open
`Prop`s. **One of them is not a gap.**

```lean
def GroundStateVariationalInput (α : ℝ) : Prop :=
  1/2 < α → ∀ (H : EllTwoNat →ₗ[ℂ] EllTwoNat),
    (∀ ψ φ, ⟪H ψ, φ⟫_ℂ = ⟪ψ, H φ⟫_ℂ) →
    (∀ n m, ⟪H (lp.single 2 n 1), lp.single 2 m 1⟫_ℂ = ((h_alpha_basis α n m : ℝ) : ℂ)) →
    ∃ (lam0 : ℝ), lam0 = groundStateValue α ∧ 0 < lam0
```

Its docstring says it packages the arxiv's variational analysis — "the
variational infimum over unit vectors equals `groundStateValue α`,
`inf_{‖ψ‖=1} re ⟨H ψ, ψ⟩ = π/(10·α)`".

**The Prop does not state that.** The conclusion never mentions `H`. Take
`lam0 := groundStateValue α`: the equation is `rfl`, the positivity is
`π/(10α) > 0`. The operator quantifiers are inert and the whole `Prop` reduces to
*"π/(10α) is positive"* — provable for every `α > 0`. **The docstring and the
`Prop` disagree, and the `Prop` is what the kernel checks.**

Three consequences, each proved rather than argued:

1. **The conditional capstone is not conditional on the variational analysis.**
   A provable hypothesis is inert (O-DET's `provable_antecedent_is_inert`, cited
   so deleting it breaks compilation), and `H_alpha_ground_state_eq_pi_10_alpha`'s
   full conclusion is re-derived from `KatoRellichInput` **alone**. That one is
   *not* provable, is a real gap, and is kept as a hypothesis — it is the
   operator-existence half.
2. **The conclusion never links `lam0` to `H`.** It is equivalent to
   `(∃ H, matrix coefficients agree) ∧ 0 < groundStateValue α` — and the split
   needs no hypothesis at all, not even `α > 0`.
3. **`H_alpha_spectral_gap_positive` needs none of its four named inputs.** What
   survives is the arithmetic `π/(10√2) − π/(10(φ+1/4)) > 0`.

And `r347` is instantiated at `α_P = √2` and `α_NP = φ + 1/4` — both exceed
`1/2`, so both sit inside its refuted range. The intended claim is false at
exactly the two values the anchors cite.

### Why it matters rather than being bookkeeping

`Cohen2026_GroundStateLambdaHP_Anchor` names `λ_0(H_P) = π/(10√2)` as "Main
Theorem clause (a)" and is `def _ : Prop := True`. So **the anchor and the
refutation of its own content hold simultaneously** — proved. A vacuous citation
cannot be falsified by refuting what it cites. The 2026-11-27 disclosure
identified that hazard in general; this is it biting on a claim this corpus has
since refuted.

### What was already honest, and is cited rather than restated

* `VAlphaExplicit` is **AMENDED 2026-10-24** in its own header ("that closed form
  is not `λ_0(H_α)`"), with a `SCOPE.` paragraph and a named repair direction.
* `r347` refutes the value; `r348` refutes the **form** (`V_α` has a bounded
  infinite level set, so no ground state is attained by an eigenvector).
* `ClayAxisSubstratePositionMarkerDisclosure_2026_11_27` already proves the seven
  Cohen anchors are each `True`, hence all one proposition.

What none of them records is **which hypothesis carries the weight**, so the
named-gap list reads as two gaps when it is one.

**Not** a claim that P ≠ NP is unproved because of this —
`AlphaRealizationNoGo` already makes `alpha_of_class` opaque, and
`VAlphaExplicit`'s own header says only a proof of P ≠ NP could discharge the
conjecture.


---

## The last two, read 2026-12-02 — r302/r303 need nothing; the absolute capstone needed a scope block

`PF/Referee/AbsoluteCapstoneInheritedScope_2026_12_02.lean` — 8 theorems, rc=0,
ledger entry **89**. This closes the 13, and therefore the second list of 33.

### r302 and r303: nothing owed, and that is the verdict

`PrincipiaFractalisMillenniumPositionAtHEAD_r302` is a **repackaging** module.
Both theorems take one `ClayClosureBundleUniversal`, destructure
`principia_fractalis_millennium_supreme_capstone_universal_at_HEAD h`, and
assemble eleven projections into a named structure. No new mathematics is
claimed and none is asserted; the header says as much.

Its "two alternative routes converge on the SAME output structure" is explained
by **r303**, which proves the structure is a `Subsingleton` and says why in its
own header: all 11 fields are `Prop`-typed, so by Lean's definitional **proof
irrelevance** any two inhabitants agree. The convergence is automatic — and
r303 states that, which is the disclosure. Both are also **O-CIRC clean**: 4
theorems, 0 findings, 11 premises (`OCIRC_MECHANICAL_2026-11-28.md`).

### The absolute capstone: every dependency declares itself; the composition did not

`PF_framework_absolute_capstone` is imported directly by `PF.lean` and carried
**zero scope language** — measured, no matches for any of the corpus's scope
vocabulary. Its header says "the framework's COMPLETE machine-checked content",
"the substrate-as-TOE thesis made explicit", and:

> "A referee can verify this via one `#print axioms` command."

**A clean axiom bar does not distinguish *proved* from *true by how the encoding
was defined*.** Meanwhile all four caveats were already stated upstream:

| caveat | where it was already declared |
|---|---|
| the anchor hypothesis is **doubly empty** (unused *and* inert) | `H4 FINDING, 2026-12-01` in `PerelmanAnchoredSimultaneousClosure.lean` §4 |
| NS, YM, BSD, Hodge **consume no bundle hypothesis**; not a Clay discharge at the literal mathlib tier | the `HONEST SCOPE` paragraph of `perelman_anchor_yields_simultaneous_clay_closure` |
| `algebraicRankV4 = analyticRankV4` **by `rfl`** | `BSDCapstoneTypedBridgeV4.lean` (its own note, plus an H4 finding) |
| the P-vs-NP conjunct **is** `ClassP ≠ ClassNP` | `Clay_PvsNP_Standard_at_canonical_iff_classes_distinct`, stated as an equivalence — faithful, not defective |

**Repaired at the cause** rather than disclosed elsewhere: an `HONEST SCOPE`
block now sits in `PFFrameworkAbsoluteCapstone.lean` itself, carrying all four,
with the original wording and the original claims preserved and nothing deleted.

### What the companion module proves

* **Four of the six Clay-Standards hold with no bundle hypothesis at all** —
  the upstream sentence, in the kernel (`four_of_six_need_no_bundle`).
* **Therefore three of the bundle's seven fields suffice**
  (`simultaneous_closure_from_three_fields`). Two of the unused four are `True`
  by construction. The other two carry real mathematics the headline never
  consumes, and they are named: **`ns_bootstrap`** (Leray–Hopf local-to-global —
  it appears nowhere in the corpus outside its own declaration) and
  **`bsd_universal_bridge`** (honest mathlib `MordellWeilRank` =
  `algebraicRankV4`, used only in the §5/§6 variants).
* **Why the BSD conjunct is unconditional**, as a general law plus its
  instantiation: any encoding whose two rank projections are the *same function*
  satisfies `Clay_BSD_Standard` by substitution, and `PF_BSDEncodingV4` sets both
  to `manuscriptRankV4`. So it is evidence about that encoding, not about
  elliptic curves — which is exactly why the **unused** `bsd_universal_bridge` is
  the field that would give it content.
* The P-vs-NP conjunct **is** `ClassP ≠ ClassNP`, and the anchor hypothesis is
  inert — both re-exported so the dependencies are real.

### Not said

Nothing in (P1)–(P7) or (C1) is withdrawn, and four of the six Clay-Standards
are **proved outright** here. The composition is correct. What is withdrawn is
the *reading* that one `#print axioms` on that theorem certifies six Clay
discharges at the literal mathlib tier. It does not — and no dependency ever
claimed it did. The capstone claimed it only by omission.

### Where this axis now stands

Both lists of 33 are closed. Of the second list: 20 were the rigidity family, 2
were α-identity modules the subject test missed (so **74 is a floor**), 1 was
already honest in vocabulary the test lacks (`PerelmanCascadeComplete_r127`), 3
were λ₀ mathematics, 4 were self-declaring, 2 are r302/r303 above, and 1 was the
P-vs-NP variational finding. **Four module-level findings came out of reading
them; three of the four were corrections to my own instrument.**
