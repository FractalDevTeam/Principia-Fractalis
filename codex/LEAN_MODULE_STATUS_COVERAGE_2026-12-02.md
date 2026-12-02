# Lean per-module status coverage — 2026-12-02 (CORRECTED same day)

## The correction, first

**An earlier version of this record said 223 claim-making modules declare no
scope. The number is 190, and even 190 is an upper bound.** Both halves of the
instrument over-reported, in the same direction, and the corpus was more honest
than the instrument said both times. Both failures are stated here so the figure
is auditable rather than trusted.

**Over-report 1 — the scope vocabulary was too narrow.** The
`MinimalRigidityForces*` family (46 modules) declares itself **46 of 46** in its
own idiom: conjuncts labelled *re-exported* or *alpha-independent*, a
`DECLARED REDUNDANCY` notice, and two explicit `#audit_premises` adjudications,
one of which reads *"`#audit_premises` reports them CONTAINED. That report is
correct."* and then gives the reason the clauses are kept rather than deleted.
The regex contained none of that vocabulary.

**Over-report 2 — the claim detector fires on ordinary mathematics.** It flags
any theorem whose name contains *complete*, *closure*, *master*, *resolution*.
In this corpus those words are C*-algebra and PDE vocabulary:
`SubstrateCompletionSimplicity`, `SubstrateUHFTraceIsFaithful`,
`NS3D_LerayProjector`, `Analytic.MercerExpansionSummable`,
`NavierStokes.FujitaKato1964.*`, `Analytic.MatrixEntry` (2,471 lines).
**A theorem that the Leray projector is idempotent has nothing to scope.**

## Corrected result

| | |
|---|---|
| `PF.lean` closure imports (all resolving) | **1,381** |
| modules matching the claim-shaped-theorem test | **722** |
| …declaring scope in the corpus's own vocabulary | **532** (74 per cent) |
| …declaring none | **190** |
| of those, clearly mathematical infrastructure *by module name* | **85** |
| of those, not classified by that test | **105** |
| of the 190, carrying only a hygiene claim | **162** |

"ZERO project axioms" and "ZERO sorries" are **hygiene**, not scope: they say
the proof is clean, not that the claim is bounded. They are deliberately **not**
counted, because crediting them would flatter the corpus.

**The 105 figure is a list to read, not a verdict.** Calling them
"framework-level" would assert something the keyword test cannot deliver, which
is the exact error this correction is about.

## What is genuinely closed

* **The alpha-identity bundle family (58).**
  `AlphaIdentityFamilyStatus_2026_12_02` cites
  `AlphaWebDegreesOfFreedom_r124` (the alpha-web is rank-8 in nine unknowns,
  `alpha_BSD` not pinned, the `1/4` free, three invariants redundant),
  re-exports it so the dependency is real, and proves the representative case:
  the Strassnitzky bundle's framework form is **equivalent to**
  `arctan(1/2) + arctan(1/3) = pi/4`.
* **The `MinimalRigidityForces*` family (46).** Already self-declaring, 46 of
  46. **Nothing to do, and nothing to "fix".**

## The 190, by name — infrastructure first

### Clearly mathematical infrastructure by name (85)

* `PF.AlphaGaussianIntegralBundle`
* `PF.AlphaNPSubstrateOverdeterminationBundle`
* `PF.Analytic.CosineKernelPositiveDefinite`
* `PF.Analytic.HPPositiveViaHardyAndCountability_r281`
* `PF.Analytic.HankelTermwiseInterchange`
* `PF.Analytic.KernelSelfSimilarityHilbertSchmidt`
* `PF.Analytic.KernelSelfSimilarityUniform`
* `PF.Analytic.MatrixEntry`
* `PF.Analytic.MercerExpansionSummable`
* `PF.Analytic.RayleighRitzUpperBound`
* `PF.Analytic.RiemannXiBottomEdgeUnconditional_r329b`
* `PF.Analytic.RiemannXiThetaBoxEnclosure_r331a`
* `PF.Analytic.TraceLimit`
* `PF.Analytic.TruncatedOperatorPSD`
* `PF.Analytic.UnifiedClayClosureViaFullyAtomicResiduals_r283`
* `PF.Analytic.UnifiedClayClosureViaHardyAtomic_r282`
* `PF.Analytic.UnifiedClayClosureViaRouteBSpecificXiAndRiemann1859AndFullPinning_r289`
* `PF.Analytic.Xi15CompletedZeta0Reduction_r308`
* `PF.Analytic.XiRealWitness`
* `PF.Analytic.XiThetaIntegral`
* `PF.ForMathlib.CfcMemTwoSidedIdeal`
* `PF.GaussLevelThree_r211`
* `PF.NS3D_ConcreteDivFreeHsInner`
* `PF.NS3D_ConcreteDivFreeHsNorm`
* `PF.NS3D_ConcreteDivFreeVectorSpace`
* `PF.NS3D_DivFreeLinearEquiv`
* `PF.NS3D_EvolutionRHS`
* `PF.NS3D_FullSubstrateNSCapstone`
* `PF.NS3D_GalerkinTruncation`
* `PF.NS3D_HeatEnergyDecay`
* `PF.NS3D_HeatEnergyMonotone`
* `PF.NS3D_HeatEquationPerMode`
* `PF.NS3D_HeatExpFormula`
* `PF.NS3D_HeatGlobalEnergyDecay`
* `PF.NS3D_HeatLerayCommutation`
* `PF.NS3D_HeatSemigroup`
* `PF.NS3D_HeatSemigroupHsContraction`
* `PF.NS3D_HeatSemigroupProperty`
* `PF.NS3D_LerayProjector`
* `PF.NS3D_LerayProjectorLinear`
* `PF.NS3D_MeanZeroDivFree`
* `PF.NS3D_NonlinearBilinear`
* `PF.NS3D_NonlinearScaling`
* `PF.NS3D_NonlinearZeroMode`
* `PF.NS3D_StokesOperator`
* `PF.NS3D_StokesPositivity`
* `PF.NS3D_StokesSymmetric`
* `PF.NS3D_SupportedSubmodule`
* `PF.NS3D_Wave51BFullClosure`
* `PF.NavierStokes.FujitaKato1964.ConvectiveDerivative`
* `PF.NavierStokes.FujitaKato1964.FourierDivFree`
* `PF.NavierStokes.FujitaKato1964.HeatEvolveLinear`
* `PF.NavierStokes.FujitaKato1964.HeatLerayCompose`
* `PF.NavierStokes.FujitaKato1964.HeatLerayContractsSobolev`
* `PF.NavierStokes.FujitaKato1964.HeatPreservesDivFree`
* `PF.NavierStokes.FujitaKato1964.LerayImageIsDivFree`
* `PF.NavierStokes.FujitaKato1964.LerayLinear`
* `PF.NavierStokes.FujitaKato1964.LerayProjectorFourier`
* `PF.NavierStokes.FujitaKato1964.LerayProjectorOperator`
* `PF.NavierStokes.FujitaKato1964.SmallDataInH12`
* `PF.NavierStokes.FujitaKato1964.SobolevSeminormFiniteness`
* `PF.NavierStokes.FujitaKato1964.SobolevSeminormVector`
* `PF.NavierStokes.FujitaKato1964.VectorPartialDeriv`
* `PF.Operators.VAlphaPMapDischarge`
* `PF.Operators.VariationalDischarge`
* `PF.Referee.MinimalSubstrateRigiditySector2`
* `PF.Referee.MinimalSubstrateRigidityUnified`
* `PF.Referee.SubstrateRigidityCrossDomainSuperCapstone`
* `PF.SubstrateBase3Embed`
* `PF.SubstrateBase3Levels`
* `PF.SubstrateBase3RingHom`
* `PF.SubstrateCompletionSimplicity`
* `PF.SubstrateCondExpContraction`
* `PF.SubstrateConditionalExpectation`
* `PF.SubstrateDirectLimit`
* `PF.SubstrateDirectLimitSimplicity`
* `PF.SubstrateMatrixUnitaryAveraging`
* `PF.SubstrateSpectralBump`
* `PF.SubstrateTimelessFieldNorm`
* `PF.SubstrateUHFTraceIsFaithful`
* `PF.SubstrateUHFTraceIsPositive`
* `PF.SubstrateUHFTraceIsStarPreserving`
* `PF.SubstrateUHFTraceLipschitz`
* `PF.SubstrateUHFTraceOnLambdaMatrixClosedForm`
* `PF.SubstrateUHFTraceOnSkeletonMatrices`

### Not classified by the keyword test (105) — read before judging

* `PF.AllNineAlphaNumericalBrackets_2026_06_24`
* `PF.AlphaArctanStrassnitzkyBundle`
* `PF.AlphaArctanSumPiBundle`
* `PF.AlphaBSDIntegralBundle`
* `PF.AlphaBaselSumBundle`
* `PF.AlphaBerahaNumberBundle`
* `PF.AlphaBernoulliFrameworkBundle`
* `PF.AlphaComplexUnitAlgebraBundle`
* `PF.AlphaDifferenceOfSquaresBundle`
* `PF.AlphaEulerIdentityComplexBundle`
* `PF.AlphaExpDirectBundle`
* `PF.AlphaExponentialDecayIntegralBundle`
* `PF.AlphaFiveFourthsUnifiedBundle`
* `PF.AlphaFourAxisLinearIdentitiesBundle`
* `PF.AlphaGammaAtAlphaBundle`
* `PF.AlphaGammaFunctionAxisAnchorBundle`
* `PF.AlphaGelfondSchneiderBundle`
* `PF.AlphaGeometricSeriesBundle`
* `PF.AlphaGoldenAnglePhyllotaxisBundle`
* `PF.AlphaGoldenTrigIdentitiesBundle`
* `PF.AlphaHarmonicTwoBundle`
* `PF.AlphaHodgeGoldenIdentitiesBundle`
* `PF.AlphaHodgeHyperbolicFibonacciLadderExtension`
* `PF.AlphaHodgeHyperbolicLadderBridges`
* `PF.AlphaHodgeHyperbolicLadderRanks6And7`
* `PF.AlphaHodgeHyperbolicLadderRanks8And9`
* `PF.AlphaHodgeHyperbolicLucasLadderExtension`
* `PF.AlphaHodgeHyperbolicSixFoldBundle`
* `PF.AlphaHodgePowerFibonacciRecursionBundle`
* `PF.AlphaHodgeSelfConjugationBundle`
* `PF.AlphaHodgeSqrtFiveBundle`
* `PF.AlphaInverseTrigAxisAnchorBundle`
* `PF.AlphaLeibnizIntegralBundle`
* `PF.AlphaLeibnizSeriesBundle`
* `PF.AlphaMachinFormulaBundle`
* `PF.AlphaMachinLikePiFormulasBundle`
* `PF.AlphaMediantFareyBundle`
* `PF.AlphaNPHodgeCrossPowerProducts`
* `PF.AlphaNPVietaGaloisConnectionBundle`
* `PF.AlphaNSBSDHigherPowersBundle`
* `PF.AlphaNSBSDLinearCombinations`
* `PF.AlphaNSBSDPowersRank7To9`
* `PF.AlphaNSBSDQGRatioBundle`
* `PF.AlphaPNewtonIterationBundle`
* `PF.AlphaParityComplexExponentialBundle`
* `PF.AlphaPentagonalCosBundle`
* `PF.AlphaPentagonalSinBundle`
* `PF.AlphaPiAxesRatioBundle`
* `PF.AlphaPythagoreanTripleBundle`
* `PF.AlphaQGFundamentalPeriodAnchorBundle`
* `PF.AlphaQGRank13To16ZetaEight`
* `PF.AlphaQGRationalAxesProductBundle`
* `PF.AlphaQGTwelfthZetaSixBridge`
* `PF.AlphaRHYMHigherPowersBundle`
* `PF.AlphaRationalAlgebraicRatiosBundle`
* `PF.AlphaRationalDecompositionBundle`
* `PF.AlphaSelfInvolutionBundle`
* `PF.AlphaSilverRatioBundle`
* `PF.AlphaSqrtPiViaQGDividedByPBundle`
* `PF.AlphaStirlingFormulaBundle`
* `PF.AlphaThreePiTripleIdentity`
* `PF.AlphaTrigDirectBundle`
* `PF.AlphaTrigIntegralAxisAnchorBundle`
* `PF.AlphaTrigPiAlphaBundle`
* `PF.AlphaTrigTangentExtension`
* `PF.AlphaTripleProductBundle`
* `PF.AlphaWallisProductBundle`
* `PF.AlphaYMHyperbolicLogBundle`
* `PF.AlphaZetaFourSumBundle`
* `PF.Ch09QuantumEnhancementRefutationAttempt`
* `PF.ClassicalAnchoringMetaCapstone_2026_06_17`
* `PF.CrossAxisProductGapFills`
* `PF.CrossMillenniumAlgebraicAxisCrossBridges`
* `PF.CrossMillenniumHodgeNPRatios`
* `PF.FrameworkMillenniumAnswerMaster`
* `PF.Lambda0CrossClassStructure_2026_06_25`
* `PF.Lambda0SquaredClosedForms_2026_06_25`
* `PF.PerelmanCascadeComplete_r127`
* `PF.Poincare_FrameworkMillenniumAnswer`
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

## Instrument lesson

Two keyword tests of mine over-reported in the same measurement and in the same
direction. **Before reporting a coverage gap: sample the flagged set and read
it.** Everything above is what survived that.
