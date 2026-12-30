# M7 — Lean map of the root Lean files not read by M2/M3 (positions 101–123 + the M3-unread list)

Seat M7, Operation 114 session 3. Clone branch astra/operation-114-session3. Compile status from operation-114/reports/COMMAND-CI-ALL-LEAN.md (run 52432806334). HARD RULE obeyed: repository mathematics only (GST framework vocabulary). Every file of the batch was read IN FULL with the Read tool in 40-line chunks (263 reads); per-file notes: M7/notes-*.md (14 files); exact declaration text: M7/stmts-all.txt (scripts census.py / extract_decls.py).

## Exact batch list (42 files; 10,489 lines by wc -l; 397 theorems, 0 lemmas, 119 defs, 24 structures/inductives, 0 sorry, 0 native_decide, 0 axiom)
(a) root Lean files at sorted positions 101–123 (23 GSTGraphV2* files, 6,964 lines): GSTGraphV2InfiniteControllerBridge.lean, GSTGraphV2NonEuclidean.lean, GSTGraphV2NonEuclideanLaws.lean, GSTGraphV2NonlocalCascade.lean, GSTGraphV2OmegaWaveLaw.lean, GSTGraphV2Ontological.lean, GSTGraphV2PerfectPowerAncestry.lean, GSTGraphV2PerfectPowerBlockCollision.lean, GSTGraphV2PerfectPowerBlockProbe.lean, GSTGraphV2PhysicalSignedKernelTelescopeScratch.lean, GSTGraphV2PowerThreeWaveObservation.lean, GSTGraphV2Production.lean, GSTGraphV2ProductionLaws.lean, GSTGraphV2Scratch.lean, GSTGraphV2SeededPrefix.lean, GSTGraphV2SixAdicOntologicalGeometry.lean, GSTGraphV2SixAdicOntologicalGeometryLaws.lean, GSTGraphV2SixAdicOntologicalGeometryTest.lean, GSTGraphV2SixAdicSynchronizedShadows.lean, GSTGraphV2SixAdicUnitIsometry.lean, GSTGraphV2TransparentWidthThree.lean, GSTGraphV2UnifiedPowerRectangle.lean, GSTGraphV2UnifiedVerticalTelescope.lean.
(b) the files M3 listed as NOT read in full at the top of M3-root-G-Z.md. NOTE: the task text says 16, but M3's list and its own "61 of 80 read" count give 19 files (3,525 lines); all 19 were read: GSTPrefixOnePhaseIncidenceControl.lean, GSTPrefixOneSpacetimeIncidenceControl.lean, GSTPrefixOneU2DCollisionProof.lean, PhaseCycleInformationScratch.lean, PrefixOneOriginPhaseRecursionScratch.lean, PurePowerBadAxisScratch.lean, PurePowerCarrierScratch.lean, PurePowerResidueGraphScratch.lean, PurePowerTailReductionScratch.lean, StripConservationScratch.lean, Task33CanonicalParentBridge.lean, Task33ClassifierProbe.lean, Task33FourPowerPropagationAttempt.lean, Task33FreshDirectRelocation.lean, Task33FreshPowerPropagation.lean, Task33PowerToResidualAdapter.lean, Task33ResidualCollisionBridge.lean, Task33ResidueObstruction.lean, Task4FourPowerMasterAttempt.lean.

CI status of the batch: 35 compile, 5 UNRESOLVED (import a failing file): GSTPrefixOnePhaseIncidenceControl, GSTPrefixOneSpacetimeIncidenceControl, Task33ClassifierProbe, Task33PowerToResidualAdapter, Task33ResidualCollisionBridge; 2 FAIL: Task33FourPowerPropagationAttempt, Task4FourPowerMasterAttempt (repairs in E).

## A. FILE TABLE
| File | Lines | Imports | thm | def | struct/ind | sorry | native_decide | CI | set_option | namespace |
|---|---|---|---|---|---|---|---|---|---|---|
| GSTGraphV2InfiniteControllerBridge.lean | 221 | GSTInfiniteGateTransport,GSTInfiniteCoupledLedger,GSTGraphV2UnifiedVerticalTelescope,GSTU2DEventTransport | 10 | 1/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2NonEuclidean.lean | 173 | GSTGraphV2InfiniteControl,GSTGraphV2HandwrittenExponentialCascade | 0 | 9/6/1 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2NonEuclideanLaws.lean | 156 | GSTGraphV2NonEuclidean | 11 | 0/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2NonlocalCascade.lean | 81 | GSTGraphV2InfiniteControl | 2 | 0/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2OmegaWaveLaw.lean | 3042 | GSTInfiniteFourPowerNavigation,GSTFourPowerDirectResidue,GSTGraphV2HandwrittenOmegaUBlock,GSTGraphV2InfiniteControllerBridge | 120 | 22/1/1 | 0/0 | compile | maxHeartbeats=20000000 maxHeartbeats=4000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2Ontological.lean | 384 | GSTGraphV2InfiniteControl | 13 | 7/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2PerfectPowerAncestry.lean | 61 | GSTGraphV2InfiniteControl | 3 | 0/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2PerfectPowerBlockCollision.lean | 184 | GSTGraphV2PerfectPowerBlockProbe,GSTU2DPureDivergence83,GSTGraphV2CanonicalDescentOntology,GSTGraphV2CanonicalSignedPrefixBridge,GSTGraphV2CanonicalInfiniteCycle,GSTGraphV2CanonicalNWave | 7 | 3/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2PerfectPowerBlockProbe.lean | 302 | GSTGraphV2PerfectPowerAncestry,GSTU2DCanonicalPhaseDensity,GSTGraphV2UnifiedPowerRectangle,GSTGraphV2UnifiedVerticalTelescope | 14 | 3/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2PhysicalSignedKernelTelescopeScratch.lean | 146 | Mathlib | 7 | 5/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2PowerThreeWaveObservation.lean | 128 | GSTGraphV2PerfectPowerBlockProbe,GSTGraphV2UnifiedVerticalTelescope,GSTFinalPurePowerResidueTransplant | 1 | 0/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2Production.lean | 355 | GSTGraphV2HandwrittenAnchoredCocycle,GSTU2DCanonicalPhaseDensity,GSTU2DPureDivergence83 | 0 | 24/10/1 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2ProductionLaws.lean | 212 | GSTGraphV2Production,GSTGraphV2HandwrittenExponentialLTE | 11 | 0/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2Scratch.lean | 254 | InformationRegenerationScratch,InformationBadTraceScratch | 11 | 4/2/1 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2SeededPrefix.lean | 132 | GSTGraphV2InfiniteControl | 7 | 4/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2SixAdicOntologicalGeometry.lean | 70 | GSTGraphV2NonEuclidean | 0 | 9/1/0 | 0/0 | compile | - |  |  |  |
| GSTGraphV2SixAdicOntologicalGeometryLaws.lean | 232 | GSTGraphV2SixAdicOntologicalGeometry | 24 | 0/0/0 | 0/0 | compile | - |  |  |  |
| GSTGraphV2SixAdicOntologicalGeometryTest.lean | 39 | GSTGraphV2SixAdicOntologicalGeometryLaws | 0 | 0/0/0 | 0/0 | compile | - |  |  |  |
| GSTGraphV2SixAdicSynchronizedShadows.lean | 228 | GSTGraphV2SixAdicOntologicalGeometryLaws | 11 | 0/0/0 | 0/0 | compile | - |  |  |  |
| GSTGraphV2SixAdicUnitIsometry.lean | 80 | GSTGraphV2SixAdicOntologicalGeometryLaws | 4 | 0/0/0 | 0/0 | compile | maxHeartbeats=20000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2TransparentWidthThree.lean | 90 | GSTGraphV2PerfectPowerBlockProbe,GSTGraphV2UnifiedVerticalTelescope,GSTFinalPurePowerResidueTransplant | 4 | 0/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2UnifiedPowerRectangle.lean | 245 | GSTGraphV2InfiniteControl,GSTGraphV2CoupledUPhysicalBridge | 14 | 2/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTGraphV2UnifiedVerticalTelescope.lean | 150 | GSTGraphV2UnifiedPowerRectangle | 6 | 0/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTPrefixOnePhaseIncidenceControl.lean | 774 | GSTCanonicalEnergyControl,GSTInfiniteCoupledLedger | 19 | 8/0/0 | 0/0 | UNRESOLVED | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTPrefixOneSpacetimeIncidenceControl.lean | 606 | GSTPrefixOnePhaseIncidenceControl,GSTResidueSpacetimeScratch | 18 | 7/0/0 | 0/0 | UNRESOLVED | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| GSTPrefixOneU2DCollisionProof.lean | 218 | GSTGraphV2InfiniteControl,GSTGraphV2HandwrittenExponentialLTE,GSTGraphV2PerfectPowerBlockCollision | 9 | 4/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| PhaseCycleInformationScratch.lean | 154 | InformationDescentScratch,OriginTransducerScratch,GSTResidueSpacetimeScratch,GSTGraphV2BlockScratch | 5 | 0/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| PrefixOneOriginPhaseRecursionScratch.lean | 225 | CanonicalOriginModulusScratch,InformationRegenerationScratch | 12 | 2/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| PurePowerBadAxisScratch.lean | 221 | InformationDescentScratch,CanonicalPrefixScratch | 10 | 0/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| PurePowerCarrierScratch.lean | 73 | OriginTransducerScratch | 4 | 1/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| PurePowerResidueGraphScratch.lean | 277 | GSTGraphV2Scratch,GSTExponentLiftScratch,InformationCarryWordBridgeScratch,PurePowerTailReductionScratch,StripConservationScratch,GSTGraphV2BlockScratch | 11 | 1/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| PurePowerTailReductionScratch.lean | 132 | PurePowerBadAxisScratch,InformationRegenerationScratch,BadLanguageMagnitudeScratch | 4 | 1/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| StripConservationScratch.lean | 128 | Mathlib | 6 | 2/0/0 | 0/0 | compile | maxHeartbeats=10000000 maxRecDepth=1000000 |  |  |  |
| Task33CanonicalParentBridge.lean | 55 | GSTGraphV2FourPowerResidueObstruction,GSTGraphV2CanonicalEscape,GSTGraphV2CanonicalPhaseWaveProbe,GSTGraphV2PerfectPowerAncestry | 2 | 0/0/0 | 0/0 | compile | maxHeartbeats=20000000 maxRecDepth=1000000 |  |  |  |
| Task33ClassifierProbe.lean | 11 | GSTFinalResidualConnector | 0 | 0/0/0 | 0/0 | UNRESOLVED | pp.all=false pp.universes=false |  |  |  |
| Task33FourPowerPropagationAttempt.lean | 27 | GSTGraphV2FourPowerRelocation,GSTInfiniteFourPowerNavigation | 1 | 0/0/0 | 0/0 | FAIL | maxHeartbeats=20000000 maxRecDepth=1000000 |  |  |  |
| Task33FreshDirectRelocation.lean | 43 | Task33FreshPowerPropagation,GSTGraphV2FourPowerResidueObstruction | 1 | 0/0/0 | 0/0 | compile | maxHeartbeats=20000000 maxRecDepth=1000000 |  |  |  |
| Task33FreshPowerPropagation.lean | 306 | GSTGraphV2FourPowerRelocation,any | 7 | 0/0/0 | 0/0 | compile | maxHeartbeats=20000000 maxRecDepth=1000000 |  |  |  |
| Task33PowerToResidualAdapter.lean | 71 | GSTFinalResidualConnector | 1 | 0/0/0 | 0/0 | UNRESOLVED | maxHeartbeats=20000000 maxRecDepth=1000000 |  |  |  |
| Task33ResidualCollisionBridge.lean | 52 | GSTFinalResidualChildConnector,GSTFinalResidualCollision | 1 | 0/0/0 | 0/0 | UNRESOLVED | maxHeartbeats=20000000 maxRecDepth=1000000 |  |  |  |
| Task33ResidueObstruction.lean | 115 | GSTGraphV2FourPowerRelocation | 4 | 0/0/0 | 0/0 | compile | maxHeartbeats=20000000 maxRecDepth=1000000 |  |  |  |
| Task4FourPowerMasterAttempt.lean | 39 | GSTGraphV2FourPowerForcingBridge,GSTInfiniteFourPowerNavigation | 2 | 0/0/0 | 0/0 | FAIL | maxHeartbeats=20000000 maxRecDepth=1000000 |  |  |  |

