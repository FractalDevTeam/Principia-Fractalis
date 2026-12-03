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
