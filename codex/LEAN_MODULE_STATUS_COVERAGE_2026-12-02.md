# Lean per-module status coverage — 2026-12-02

The Lean-side counterpart to the book's per-chapter `Verification status`
blocks. The book's coverage is complete; this measures the same question of the
closure and names what is left.

## Method

Unit: a module in `PF.lean`'s closure (**1381** imports, all resolving on disk).
A module **makes a claim** if it declares a theorem whose name contains
capstone / master / headline / discharge / closure / unassailable / bulletproof
/ finishes / complete / proven / resolution / answer. A module **declares its
scope** if it contains any of `Scope`, `Status`, `Honest scope`,
`What this does not`, `NOT a discharge`, `VACUITY BANNER`, `Removal condition`,
`remains open`, `ADDITIVE ONLY`, `bundling != discharge`, `framework-internal`.
Scope language is counted generously on purpose: the question is whether a
reader meets *any* self-declaration, not whether it is well formatted.

## Result

| | |
|---|---|
| claim-making modules in the closure | **722** |
| …declaring their scope | **499** (69%) |
| …declaring none | **223** |
| of those, the `Alpha*Bundle` family | **58** |
| the remainder | **165** |

So the majority of claim-making modules already declare themselves. The largest
undeclared cluster is the α-identity bundle family, and it is closed by
`PF/Referee/AlphaIdentityFamilyStatus_2026_12_02.lean` (7 theorems), which does
**not** restate the family analysis — that already exists in
`AlphaWebDegreesOfFreedom_r124` (the α-web is **rank-8 in nine unknowns**,
`α_BSD` **not pinned**, the `1/4` offset **free**, three invariants
**redundant**) and in `AlphaArchitecturalIdentities`'s own header ("these
identities hold of the chosen values; they are not derivations of them") — but
cites it, re-exports it so the dependency is real, and proves the
representative case: the Strassnitzky bundle's "framework form" is
**equivalent to** `arctan(1/2) + arctan(1/3) = π/4` once the α-definitions are
substituted, because `α_YM = 2`, `α_RH = 3/2`, `α_Poincaré = 1`,
`α_BSD = 3π/4`.

**Not said:** that the α-values are arbitrary. The P and NP values are
IBM-Quantum measurements and the ledger registers the set `.posit`,
"DEFINITIONS, not derivations". Auditing a measurement as a defect is a
different error.

## The α-identity bundle family (58 modules)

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
* `PF.AlphaGaussianIntegralBundle`
* `PF.AlphaGelfondSchneiderBundle`
* `PF.AlphaGeometricSeriesBundle`
* `PF.AlphaGoldenAnglePhyllotaxisBundle`
* `PF.AlphaGoldenTrigIdentitiesBundle`
* `PF.AlphaHarmonicTwoBundle`
* `PF.AlphaHodgeGoldenIdentitiesBundle`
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
* `PF.AlphaNPSubstrateOverdeterminationBundle`
* `PF.AlphaNPVietaGaloisConnectionBundle`
* `PF.AlphaNSBSDHigherPowersBundle`
* `PF.AlphaNSBSDQGRatioBundle`
* `PF.AlphaPNewtonIterationBundle`
* `PF.AlphaParityComplexExponentialBundle`
* `PF.AlphaPentagonalCosBundle`
* `PF.AlphaPentagonalSinBundle`
* `PF.AlphaPiAxesRatioBundle`
* `PF.AlphaPythagoreanTripleBundle`
* `PF.AlphaQGFundamentalPeriodAnchorBundle`
* `PF.AlphaQGRationalAxesProductBundle`
* `PF.AlphaRHYMHigherPowersBundle`
* `PF.AlphaRationalAlgebraicRatiosBundle`
* `PF.AlphaRationalDecompositionBundle`
* `PF.AlphaSelfInvolutionBundle`
* `PF.AlphaSilverRatioBundle`
* `PF.AlphaSqrtPiViaQGDividedByPBundle`
* `PF.AlphaStirlingFormulaBundle`
* `PF.AlphaTrigDirectBundle`
* `PF.AlphaTrigIntegralAxisAnchorBundle`
* `PF.AlphaTrigPiAlphaBundle`
* `PF.AlphaTripleProductBundle`
* `PF.AlphaWallisProductBundle`
* `PF.AlphaYMHyperbolicLogBundle`
* `PF.AlphaZetaFourSumBundle`

## The remainder (165 modules) — a measured list, for whoever takes it next

* `PF.AllNineAlphaNumericalBrackets_2026_06_24`
* `PF.AllNineLambda0NumericalBrackets_2026_06_24`
* `PF.AlphaHodgeHyperbolicFibonacciLadderExtension`
* `PF.AlphaHodgeHyperbolicLadderBridges`
* `PF.AlphaHodgeHyperbolicLadderRanks6And7`
* `PF.AlphaHodgeHyperbolicLadderRanks8And9`
* `PF.AlphaHodgeHyperbolicLucasLadderExtension`
* `PF.AlphaNPHodgeCrossPowerProducts`
* `PF.AlphaNSBSDLinearCombinations`
* `PF.AlphaNSBSDPowersRank7To9`
* `PF.AlphaQGGammaHalfIntegerLadder`
* `PF.AlphaQGRank13To16ZetaEight`
* `PF.AlphaQGTwelfthZetaSixBridge`
* `PF.AlphaThreePiTripleIdentity`
* `PF.AlphaTrigTangentExtension`
* `PF.Analytic.CosineKernelPositiveDefinite`
* `PF.Analytic.HPPositiveViaHardyAndCountability_r281`
* `PF.Analytic.HankelTermwiseInterchange`
* `PF.Analytic.JonquieresGermAtOneDischarge`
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
* `PF.Ch09QuantumEnhancementRefutationAttempt`
* `PF.ClassicalAnchoringMetaCapstone_2026_06_17`
* `PF.CrossAxisProductGapFills`
* `PF.CrossMillenniumAlgebraicAxisCrossBridges`
* `PF.CrossMillenniumHodgeNPRatios`
* `PF.ForMathlib.CfcMemTwoSidedIdeal`
* `PF.ForMathlib.TwoSidedIdealClosure`
* `PF.FrameworkMillenniumAnswerMaster`
* `PF.GaussLevelThree_r211`
* `PF.GaussLowerBound_r209`
* `PF.Lambda0CrossClassStructure_2026_06_25`
* `PF.Lambda0SquaredClosedForms_2026_06_25`
* `PF.MillenniumSectorResolutionData`
* `PF.NS3D_ConcreteDivFreeHsInner`
* `PF.NS3D_ConcreteDivFreeHsNorm`
* `PF.NS3D_ConcreteDivFreeVectorSpace`
* `PF.NS3D_ConcreteDivFreeVelocityField`
* `PF.NS3D_DivFreeLinearEquiv`
* `PF.NS3D_DivFreeSubmodule`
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
* `PF.NSBase3SelfSimilarity`
* `PF.NavierStokes.Fefferman2000LiteralStatementContent`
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
* `PF.PerelmanCascadeComplete_r127`
* `PF.Poincare_FrameworkMillenniumAnswer`
* `PF.PolylogSpectralPinningGap`
* `PF.PrincipiaFractalisMillenniumPositionAtHEAD_r302`
* `PF.PrincipiaFractalisMillenniumPositionUniqueness_r303`
* `PF.Referee.ClayMasterTheorem`
* `PF.Referee.CrossMillenniumInvariants_Extended_2026_06_19`
* `PF.Referee.LambdaEffExponentProvenance`
* `PF.Referee.MinimalRigidityForces143ProblemCoherence`
* `PF.Referee.MinimalRigidityForcesAlphaArchitecturalIdentities`
* `PF.Referee.MinimalRigidityForcesAlphaSkeletonLogLayer`
* `PF.Referee.MinimalRigidityForcesBSDConcordance`
* `PF.Referee.MinimalRigidityForcesBSDDistinguishedEigenvalue`
* `PF.Referee.MinimalRigidityForcesConsciousnessQuantification`
* `PF.Referee.MinimalRigidityForcesCosmologicalSuppression`
* `PF.Referee.MinimalRigidityForcesCrossDomainExperimentalWins`
* `PF.Referee.MinimalRigidityForcesCrossMillenniumMoreInvariants`
* `PF.Referee.MinimalRigidityForcesFrameworkExperimentalWins`
* `PF.Referee.MinimalRigidityForcesGraphIsomorphismPrediction`
* `PF.Referee.MinimalRigidityForcesH3CombinatorialStructure`
* `PF.Referee.MinimalRigidityForcesH3CoxeterGeometry`
* `PF.Referee.MinimalRigidityForcesH3UnifiedAlgebraicStructure`
* `PF.Referee.MinimalRigidityForcesHodgeGroundStateClean`
* `PF.Referee.MinimalRigidityForcesIBMNineWayBound`
* `PF.Referee.MinimalRigidityForcesIBMSearchRange`
* `PF.Referee.MinimalRigidityForcesIITPhiThreshold`
* `PF.Referee.MinimalRigidityForcesIITSaturationIdentity`
* `PF.Referee.MinimalRigidityForcesM1Glueball`
* `PF.Referee.MinimalRigidityForcesModularSphereBridge`
* `PF.Referee.MinimalRigidityForcesNeutrinoRatio`
* `PF.Referee.MinimalRigidityForcesNonClayAlphasExtended`
* `PF.Referee.MinimalRigidityForcesNonClayAlphasFinal`
* `PF.Referee.MinimalRigidityForcesParticlePhysicsCapstone`
* `PF.Referee.MinimalRigidityForcesPerelmanAnchoredCascade`
* `PF.Referee.MinimalRigidityForcesPerelmanWEntropyScaling`
* `PF.Referee.MinimalRigidityForcesPiRationalSubstructure`
* `PF.Referee.MinimalRigidityForcesPolylogResonanceAtGaloisPair`
* `PF.Referee.MinimalRigidityForcesQCMaxSpeedup`
* `PF.Referee.MinimalRigidityForcesSpectralGapContent`
* `PF.Referee.MinimalRigidityForcesWBosonPrediction`
* `PF.Referee.MinimalRigidityForcesXENONPrediction`
* `PF.Referee.MinimalSubstrateRigiditySector2`
* `PF.Referee.MinimalSubstrateRigidityUnified`
* `PF.Referee.PFFrameworkAbsoluteCapstone`
* `PF.Referee.SubstrateRigidityCrossDomainSuperCapstone`
* `PF.Referee.UnifiedClayClosureLinkage`
* `PF.SpectralGapClosedForm_2026_06_25`
* `PF.SubstrateBase3Embed`
* `PF.SubstrateBase3Levels`
* `PF.SubstrateBase3RingHom`
* `PF.SubstrateCompletionFaithful`
* `PF.SubstrateCompletionSimplicity`
* `PF.SubstrateCondExpContraction`
* `PF.SubstrateConditionalExpectation`
* `PF.SubstrateDirectLimit`
* `PF.SubstrateDirectLimitSimplicity`
* `PF.SubstrateMatrixUnitaryAveraging`
* `PF.SubstrateSpectralBump`
* `PF.SubstrateTimelessFieldNorm`
* `PF.SubstrateTraceUniqueness`
* `PF.SubstrateUHFTraceCauchySchwarz`
* `PF.SubstrateUHFTraceIsFaithful`
* `PF.SubstrateUHFTraceIsPositive`
* `PF.SubstrateUHFTraceIsStarPreserving`
* `PF.SubstrateUHFTraceLipschitz`
* `PF.SubstrateUHFTraceNullIdeal`
* `PF.SubstrateUHFTraceOnLambdaMatrixClosedForm`
* `PF.SubstrateUHFTraceOnSkeletonMatrices`
* `PF.TuringEncoding`
* `PF.TuringEncoding.Cohen2025_PNeqNP_Spectral_NamedAnchors_2026_06_19`
* `PF.VAlphaNotConfining_r348`
