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
