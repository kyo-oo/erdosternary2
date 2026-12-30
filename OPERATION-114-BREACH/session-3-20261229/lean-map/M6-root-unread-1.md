# M6 — Lean map of the root files at sorted positions 51–100 that M2 did not read in full (Operation 114, session 3)

Generated 2026-12-30. Clone branch astra/operation-114-session3. Compile status from reports/COMMAND-CI-ALL-LEAN.md
(run 52432806334, commit 423e62ef). Per-file reading notes: operation-114/lean-map/M6/notes-01..26-*.md.

## READING COVERAGE (honest statement)
- Batch built with `git ls-files '*.lean' | grep -v '/' | sort | sed -n '51,100p'` = 50 files (list in M6/batch.txt).
  M2 read positions 1–52 in full and statement-extracted 53–100; to remove every ambiguity I read ALL of 51–100 in full,
  so the two FourPower files DirectExistenceFromHappy (51) and DirectExistenceNoAxiom (52) are covered twice.
- All 50 files read IN FULL with the Read tool (offset/limit chunks; no range skipped). Totals: 9049 lines
  (python count; `wc -l` says 9046 because three files lack a trailing newline), 508 declarations (169 FourPower/GhostRay,
  339 GraphV2), 0 `sorry`, 0 `native_decide`, 0 `axiom` declarations (the one grep hit, ExponentialCascade L154, is a comment),
  97 `set_option` lines (maxRecDepth 1000000 x48; maxHeartbeats 10 000 000 x18, 20 000 000 x29, 100 000 000 x2).
- Compile: 44 PASS, 4 FAIL, 2 UNRESOLVED (import a failing file). I could not run Lean locally (no Mathlib), so the four
  FAIL analyses below are made by reading the proof text, not by replaying the compiler.

## A. FILE TABLE

| # | File | Lines | Imports | Decls | Status | Purpose (repository vocabulary) |
|---|---|---|---|---|---|---|
| 1 | GSTFourPowerDirectExistenceFromHappy.lean | 170 | DirectExistence, ExactExponentPeriod, DirectAdditionCarry, DirectNo22, No22Magnitude, AffinePeelClassifier, DirectFailedRelocationState, DirectHappyBridge, DirectCreationMaster, InfiniteFourPowerNavigation | 6 | PASS | DirectBadDossier of a no-common-two exponent; direct existence closed FROM the happy climb |
| 2 | GSTFourPowerDirectExistenceNoAxiom.lean | 92 | DirectExistence, DirectAdditionCarry, CanonicalTailStateIso | 4 | PASS | Happy row (p≥1) = same-row CommonTwo witness; base cases K=5,6; provider bridge (not wired into monolith) |
| 3 | GSTFourPowerDirectExistenceProviderPipeline.lean | 231 | NoAxiom, DirectCreationMaster, OntologicalAdapter, DirectChat2Application, HappyProvider | 19 | PASS | four equivalent open gates, each sufficient for FourPowerDirectExistence and the CreationMaster |
| 4 | GSTFourPowerDirectFailedRelocationState.lean | 214 | DirectExistence, DirectNo22 | 7 | PASS | rigid carry-3 / equal non-two row forced when relocation K→K+1 fails |
| 5 | GSTFourPowerDirectHappyBridge.lean | 156 | DirectExistence, DirectAdditionCarry, CanonicalTailStateIso, AffineTwoTritClassifier | 8 | PASS | CommonTwo ↔ physical Happy row; affine branches 3u (u≡2), 3u+2 (u≡1) give unconditional Happy rows |
| 6 | GSTFourPowerDirectNo22.lean | 109 | DirectAdditionCarry | 5 | PASS | no common two ⇒ no `22` block; every 2 forces next binary carry 1 |
| 7 | GSTFourPowerDirectResidue.lean | 286 | Mathlib | 14 | PASS | digit3, lteCoeff, LTE identity, period 3^p, trit lift, row-2 classifier |
| 8 | GSTFourPowerDirectResidue27.lean | 120 | DirectResidue | 2 | PASS | four classes mod 27 force a common two at row 3 |
| 9 | GSTFourPowerDirectResidue81.lean | 84 | DirectResidue | 4 | PASS | RowFourClass (14 classes mod 81) forces a common two at row 4 |
| 10 | GSTFourPowerDirectTransplantProbe.lean | 66 | NoAxiom, DirectCreationMaster | 4 | FAIL L37:4 | transplant of the no-axiom bridge (line-broken dotted name) |
| 11 | GSTFourPowerExactExponentPeriod.lean | 88 | DirectResidue | 2 | PASS | 4^n ≡ 1 mod 3^(p+1) ↔ 3^p ∣ n (exact period) |
| 12 | GSTFourPowerExponentTritObstruction.lean | 213 | DirectResidue | 10 | PASS | common-two row p+1 ↔ prefix pair agrees ∧ trit = killing trit 2−d |
| 13 | GSTFourPowerHappyProvider.lean | 238 | DirectExistence, DirectHappyBridge, DirectResidue, Residue27, Residue81, ExponentTritObstruction, AffineTwoTritClassifier, AffinePeelClassifier, FailedRelocationState, DirectChat2Application | 15 | PASS | row-controlled (≥3) transport; three routes to the Happy provider |
| 14 | GSTFourPowerMultiscaleRenormalization.lean | 107 | DirectResidue | 8 | FAIL L72:4 | scaleOrbit identities (cross-scale conjugacy fails to close) |
| 15 | GSTFourPowerNo22Magnitude.lean | 108 | DirectResidue | 5 | PASS | no-22 language density 7/8 |
| 16 | GSTFourPowerOntologicalAdapter.lean | 58 | CanonicalCarryDynamics | 4 | PASS | CreationCertificate, FourPowerCreationMaster, certificate → Navigation |
| 17 | GSTFourPowerThirdWave.lean | 221 | DirectExistence | 12 | PASS | band reformulation: CommonTwo ↔ outer-quarter prefix band |
| 18 | GSTFourPowerThirdWaveMultiscaleBridge.lean | 342 | MultiscaleRenormalization, AffineRenormalizedOrbit | 16 | UNRESOLVED | scale 0/1 orbit identifications; descent ↔ bad-channel descent; cubic cone |
| 19 | GSTFourPowerThirdWaveMultiscaleClosure.lean | 107 | ThirdWaveMultiscaleBridge | 14 | UNRESOLVED | descent hypothesis ⇒ FourPowerDirectExistence (strong induction on K/3) |
| 20 | GSTGhostRayExclusion.lean | 263 | Mathlib, TowerFire, DiagonalRead, TheAct, ClimbInfiniteFamily | 10 | PASS | ghost ray → all-ones shape → tower lock → witness divisible by every 3^k |
| 21 | GSTGraphV2BlockScratch.lean | 91 | FluxScratch | 2 | PASS | block echo of the affine carry |
| 22 | GSTGraphV2CanonicalDescentOntology.lean | 245 | DescentOntology, PrefixOneSeedCore, PerfectPowerBlockProbe | 12 | PASS | every controller coordinate at the production cut s+2 identified |
| 23 | GSTGraphV2CanonicalEscape.lean | 485 | CanonicalRenormalization, InfiniteControllerBridge, FinalPrefixOneStep6Infinite, CanonicalDescentOntology, HandwrittenAnchoredCocycle | 25 | PASS | seed adapters, latent gate packet, nonzero residue/origin, no unbounded ternary support |
| 24 | GSTGraphV2CanonicalEscapeProbe.lean | 130 | CanonicalInfiniteCycle, CanonicalDescentOntology, CanonicalRenormalization, CanonicalPhaseSteering, CanonicalSheetTranslation | 1 | FAIL L39:35 | RED probe: bad parent forces unbounded origin support (open seam) |
| 25 | GSTGraphV2CanonicalInfiniteCycle.lean | 204 | CanonicalSignedPrefixBridge, InfiniteCoupledLedger | 7 | PASS | controller cycles repeat at every turn (hcycle is an input) |
| 26 | GSTGraphV2CanonicalNWave.lean | 133 | CanonicalEscape, CanonicalSheetTranslation, CanonicalPhaseWaveProbe | 8 | PASS | packet transport through arbitrary origin strips |
| 27 | GSTGraphV2CanonicalPhaseSteering.lean | 151 | CanonicalRenormalization, CanonicalDescentOntology | 7 | PASS | origin trit steers right-edge digit and next seed |
| 28 | GSTGraphV2CanonicalPhaseWaveProbe.lean | 190 | CanonicalPhaseSteering | 10 | PASS | parent tail ≡ 5 + 7n mod 9; bad parent excludes n ≡ 3,4 mod 9 |
| 29 | GSTGraphV2CanonicalRenormalization.lean | 263 | SeededPrefix, PrefixOneSeedCore | 9 | PASS | canonical tail recurrences (one trit, K trits) |
| 30 | GSTGraphV2CanonicalSheetTranslation.lean | 116 | CanonicalPhaseSteering | 6 | PASS | energy × 4^k = horizontal translation; one-trit renormalization |
| 31 | GSTGraphV2CanonicalSignedPrefixBridge.lean | 93 | CanonicalEscape, CanonicalTerminalExtinctionProbe | 3 | PASS | signed U-gap and U-potential growth certificates |
| 32 | GSTGraphV2CanonicalTerminalExtinctionProbe.lean | 344 | HandwrittenAnchoredCocycle, InfiniteBadTransport | 11 | PASS | U-jump signs, weighted telescope, coupled gap, vacuum baseline |
| 33 | GSTGraphV2CanonicalTransparentBridgeProbe.lean | 25 | TransparentWidthThree | 1 | PASS | canonicalWidth s = 3·3^r for s ≥ 1 |
| 34 | GSTGraphV2CoupledUFlux.lean | 173 | Mathlib | 18 | PASS | State, Equation III, telescope, exact GST charge table |
| 35 | GSTGraphV2CoupledUPhysicalBridge.lean | 174 | CoupledUFlux | 11 | PASS | U-potential = base-4 horizontal flux of the shared word |
| 36 | GSTGraphV2DescentOntology.lean | 212 | InfiniteControllerBridge | 11 | PASS | descent field Q(t,p)=⌊4^t E/3^p⌋ laws; Euclidean decode |
| 37 | GSTGraphV2FluxScratch.lean | 176 | GraphV2Scratch | 14 | PASS | cell mass sectors; mod-11 BIG2 species |
| 38 | GSTGraphV2FourPowerCanonicalParentObstruction.lean | 55 | FourPowerResidueObstruction, CanonicalEscape, CanonicalPhaseWaveProbe, PerfectPowerAncestry | 2 | PASS | all-bad right edge ⇒ bad parent tail ⇒ n mod 9 ∉ {3,4} |
| 39 | GSTGraphV2FourPowerForcingBridge.lean | 74 | FourPowerOntologicalAdapter, FourPowerDirectHappyBridge | 5 | PASS | FourPowerGraphForcing ↔ FourPowerCreationMaster |
| 40 | GSTGraphV2FourPowerRelocation.lean | 280 | NonlocalCascade, CanonicalEscape, CanonicalInfiniteCycle, CanonicalTerminalExtinctionProbe, FinalPurePowerResidueTransplant | 17 | PASS | Happy = consecutive digit-2; propagation target; support cutoff |
| 41 | GSTGraphV2FourPowerRelocationClosure.lean | 114 | FourPowerRelocation, InfiniteFourPowerNavigation, FourPowerForcingBridge | 7 | FAIL L24:62 | propagation/forcing claimed without the climb hypothesis |
| 42 | GSTGraphV2FourPowerResidueObstruction.lean | 183 | FourPowerRelocation | 6 | PASS | residue spine on the Graph-V2 digit; no Happy on sheet K+1 ⇒ (K+1) mod 9 ∉ {5,6} |
| 43 | GSTGraphV2HandwrittenAnchoredCocycle.lean | 269 | HandwrittenExponentialLTE, UnifiedVerticalTelescope | 11 | PASS | U cocycle, shifted Equation III, Happy = negative U-jump |
| 44 | GSTGraphV2HandwrittenExponentialCascade.lean | 187 | HandwrittenOmegaUBlock | 18 | PASS | repeated U operator as finite family; Equation I; tail eventually one |
| 45 | GSTGraphV2HandwrittenExponentialLTE.lean | 185 | HandwrittenExponentialCascade | 9 | PASS | LTE on the Graph-V2 digit; U tail neutral at its cut |
| 46 | GSTGraphV2HandwrittenOmegaUBlock.lean | 157 | PerfectPowerBlockProbe | 13 | PASS | one-trit U split; residual child/parent block |
| 47 | GSTGraphV2InfiniteBigNDichotomyScratch.lean | 211 | InfiniteControlScratch | 12 | PASS | BIG-N / I≠BIG1 dichotomy with exact base-6 codes |
| 48 | GSTGraphV2InfiniteControl.lean | 260 | CanonicalSevenAxisBridge, U2DAtomicBridge | 20 | PASS | the main infinite graph; prefix-slice socket |
| 49 | GSTGraphV2InfiniteControlScratch.lean | 574 | Mathlib | 63 | PASS | standalone infinite controller (V2 arithmetic, bridge, Omega, Pi, U) |
| 50 | GSTGraphV2InfiniteControlSmoke.lean | 22 | InfiniteControl | 0 | PASS | #check/#print axioms smoke of file 48 |

## B. PER-FILE DETAIL (every declaration; `c4/d3` abbreviate the carry4/digit3 of the namespace named in the file; full notes in M6/notes-*.md)

### B.1 GSTFourPowerDirectExistenceFromHappy.lean (PASS)
- `structure DirectBadDossier (K : Nat) : Prop` [L34] with fields: `exactExponentPeriod : ∀ p n : Nat, 4^n % 3^(p+1) = 1 ↔ 3^p ∣ n`; `noMod9Five : K % 9 ≠ 5`; `noMod9Six : K % 9 ≠ 6`; `noMod27Fourteen : K % 27 ≠ 14`; `noMod27Eighteen : K % 27 ≠ 18`; `noMod27Nineteen : K % 27 ≠ 19`; `noMod27TwentyFive : K % 27 ≠ 25`; `noRowFourClass : ¬ GSTFourPowerDirectResidue81.RowFourClass (K % 81)`; `noSource22 : ∀ p : Nat, ¬ (digit3 (4^K) p = 2 ∧ digit3 (4^K) (p+1) = 2)`; `sourceNo22MagnitudeBound : ∀ m : Nat, 4^K < 9^m → 8 * 4^K ≤ 7 * (9^m - 1)`; `exponentTritLaw : ∀ p : Nat, digit3 (4^(exponentPrefix K p)) (p+1) = digit3 (4^((exponentPrefix K p)+1)) (p+1) → exponentTrit K p ≠ 2 - digit3 (4^(exponentPrefix K p)) (p+1)`; `affineLowBranch : (K % 3 = 0 ∧ BadChannel 0 (tail3 (affineOrbit K))) ∨ (K % 3 = 1 ∧ BadChannel 1 (tail3 (affineOrbit K))) ∨ (K % 3 = 2 ∧ BadChannel 3 (tail3 (affineOrbit K)))`.
- `theorem noCommonTwo_builds_direct_bad_dossier (K : Nat) (hNo : ¬ CommonTwo K) : DirectBadDossier K` [L64]
- `theorem happy_row_to_commonTwo (K p : Nat) (hp : 1 ≤ p) (hHappy : GSTCanonicalTailStateIso.HappyCell (carry4 (4^K) p) (digit3 (4^K) p)) : CommonTwo K` [L96]
- `theorem fourPowerDirectExistence_closed (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) : FourPowerDirectExistence` [L127]
- `theorem creation_certificate_inline_direct (hClimb : four_power_happy_climb) (K : Nat) (hK5 : 5 ≤ K) (hK7 : K ≠ 7) : CreationCertificate (4^K)` [L143]
- `theorem fourPowerCreationMaster_direct (hClimb : four_power_happy_climb) : FourPowerCreationMaster` [L153]

### B.2 GSTFourPowerDirectExistenceNoAxiom.lean (PASS; header: "intentionally *not* wired into the monolith")
- `theorem happyCell_to_commonTwo (K p : Nat) (hp : 1 ≤ p) (hHappy : HappyCell (carry4 (4^K) p) (digit3 (4^K) p)) : CommonTwo K` [L33]
- `theorem commonTwo_five : CommonTwo 5` [L57]; `theorem commonTwo_six : CommonTwo 6` [L62] (witness row 2)
- `theorem fourPowerDirectExistence_from_physical_happy_ge_three (happy_ge_three : ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p)) : FourPowerDirectExistence` [L69]

### B.3 GSTFourPowerDirectExistenceProviderPipeline.lean (PASS)
- `def FourPowerHappyGeThreeProvider : Prop := ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p)` [L43]
- `def FourPowerCommonTwoGeThreeProvider : Prop := ∀ K : Nat, 8 ≤ K → GSTFourPowerHappyProvider.CommonTwoGeThree K` [L53]
- `def FourPowerDirectNoCounterexampleClosure : Prop := ∀ K : Nat, 5 ≤ K → K ≠ 7 → ¬¬ CommonTwo K` [L60]
- `def FourPowerDirectNoBadAffineChannelOne : Prop := ∀ K : Nat, 5 ≤ K → K ≠ 7 → ¬ BadChannel 1 (affineOrbit K)` [L65]
- `theorem fourPowerHappyGeThreeProvider_from_commonTwoGeThree (hProvider : FourPowerCommonTwoGeThreeProvider) : FourPowerHappyGeThreeProvider` [L70]
- `theorem fourPowerDirectExistence_noAxiom_from_provider (hProvider : FourPowerHappyGeThreeProvider) : FourPowerDirectExistence` [L80]
- `theorem fourPowerDirectExistence_noAxiom_from_commonTwoGeThree (hProvider : FourPowerCommonTwoGeThreeProvider) : FourPowerDirectExistence` [L87]
- `theorem fourPowerDirectExistence_noAxiom_from_chat2_closure (hClosed : FourPowerDirectNoCounterexampleClosure) : FourPowerDirectExistence` [L96]
- `theorem fourPowerDirectExistence_noAxiom_from_no_bad_affine_channel_one (hNoBad : FourPowerDirectNoBadAffineChannelOne) : FourPowerDirectExistence` [L102]
- `theorem chat2_counterexample_closure_iff_no_bad_affine_channel_one : FourPowerDirectNoCounterexampleClosure ↔ FourPowerDirectNoBadAffineChannelOne` [L109]
- `theorem chat2_counterexample_obstruction_from_pipeline (K : Nat) (hNo : ¬ CommonTwo K) : (K % 9 ≠ 5 ∧ K % 9 ≠ 6) ∧ (K % 27 ≠ 14 ∧ K % 27 ≠ 18 ∧ K % 27 ≠ 19 ∧ K % 27 ≠ 25) ∧ (¬ RowFourClass (K % 81)) ∧ (∀ p : Nat, digit3 (4^(exponentPrefix K p)) (p+1) = digit3 (4^((exponentPrefix K p)+1)) (p+1) → exponentTrit K p ≠ 2 - digit3 (4^(exponentPrefix K p)) (p+1))` [L116]
- `theorem fourPowerCreationMaster_noAxiom_from_provider (hProvider) : FourPowerCreationMaster` [L130]; `..._from_commonTwoGeThree (hProvider)` [L139]; `..._from_chat2_closure (hClosed)` [L147]; `..._from_no_bad_affine_channel_one (hNoBad)` [L155]
- `theorem fourPowerCreationCertificate_noAxiom_from_provider (hProvider) (K) (hK5 : 5 ≤ K) (hK7 : K ≠ 7) : CreationCertificate (4^K)` [L163]; same with `_commonTwoGeThree` [L172], `_chat2_closure` [L180], `_no_bad_affine_channel_one` [L189]

### B.4 GSTFourPowerDirectFailedRelocationState.lean (PASS)
- `theorem failed_relocation_forces_post_witness_state (K p : Nat) (hp : 1 ≤ p) (hSource : digit3 (4^K) p = 2) (hTarget : digit3 (4^(K+1)) p = 2) (hNoNext : ¬ CommonTwo (K+1)) : binaryCarry (4^(K+1)) (p+1) = 1 ∧ directCarry4 (4^(K+1)) (p+1) = 3 ∧ digit3 (4^(K+1)) (p+1) ≠ 2` [L25]
- `theorem failed_relocation_forces_equal_non_two_row (K p) (hp) (hSource) (hTarget) (hNoNext) : directCarry4 (4^(K+1)) (p+1) = 3 ∧ digit3 (4^(K+1)) (p+1) = digit3 (4^(K+2)) (p+1) ∧ digit3 (4^(K+1)) (p+1) < 2` [L59]
- `theorem commonTwo_failed_relocation_has_carry_three_row (K) (hCommon : CommonTwo K) (hNoNext : ¬ CommonTwo (K+1)) : ∃ p, 1 ≤ p ∧ digit3 (4^K) p = 2 ∧ digit3 (4^(K+1)) p = 2 ∧ directCarry4 (4^(K+1)) (p+1) = 3 ∧ digit3 (4^(K+1)) (p+1) ≠ 2` [L92]
- `theorem commonTwo_failed_relocation_has_equal_non_two_row (K) (hCommon) (hNoNext) : ∃ q, 2 ≤ q ∧ directCarry4 (4^(K+1)) q = 3 ∧ digit3 (4^(K+1)) q = digit3 (4^(K+2)) q ∧ digit3 (4^(K+1)) q < 2` [L107]
- `theorem carry_three_non_two_state_forces_next_binary_one (R q : Nat) (hq : 1 ≤ q) (hprev : digit3 R (q-1) = 2) (hbit : binaryCarry R q = 1) (hcur : digit3 R q < 2) : binaryCarry R (q+1) = 1` [L122]
- `theorem carry_three_non_two_state_next_carry (R q) (hq) (hprev) (hbit) (hcur) : directCarry4 R (q+1) = digit3 R q + 1 ∧ (directCarry4 R (q+1) = 1 ∨ directCarry4 R (q+1) = 2)` [L142]
- `theorem commonTwo_failed_relocation_two_step_physical_state (K) (hCommon) (hNoNext) : ∃ q, 2 ≤ q ∧ directCarry4 (4^(K+1)) q = 3 ∧ digit3 (4^(K+1)) q = digit3 (4^(K+2)) q ∧ digit3 (4^(K+1)) q < 2 ∧ binaryCarry (4^(K+1)) (q+1) = 1 ∧ (directCarry4 (4^(K+1)) (q+1) = 1 ∨ = 2)` [L163]

### B.5 GSTFourPowerDirectHappyBridge.lean (PASS)
- `theorem commonTwo_to_physical_happy_row (K : Nat) (h : CommonTwo K) : ∃ q : Nat, 1 ≤ q ∧ HappyCell (carry4 (4^K) q) (digit3 (4^K) q)` [L20]
- `theorem affine_zero_two_to_physical_happy (u : Nat) (hu : u % 3 = 2) : ∃ q, 1 ≤ q ∧ HappyCell (carry4 (4^(3*u)) q) (digit3 (4^(3*u)) q)` [L45]
- `theorem affine_two_one_to_physical_happy (u : Nat) (hu : u % 3 = 1) : ∃ q, 1 ≤ q ∧ HappyCell (carry4 (4^(3*u+2)) q) ..` [L56]
- `theorem affine_zero_two_forces_relocated_physical_happy (K u : Nat) (hExp : K+1 = 3*u) (hu : u % 3 = 2) : ∃ q, 1 ≤ q ∧ HappyCell (carry4 (4^(K+1)) q) ..` [L68]
- `theorem affine_two_one_forces_relocated_physical_happy (K u) (hExp : K+1 = 3*u+2) (hu : u % 3 = 1) : ∃ q, 1 ≤ q ∧ HappyCell (carry4 (4^(K+1)) q) ..` [L80]
- `theorem directExistence_to_physical_happy_forcing (hDirect : FourPowerDirectExistence) : ∀ K, 5 ≤ K → K ≠ 7 → ∃ q, 1 ≤ q ∧ HappyCell (carry4 (4^K) q) (digit3 (4^K) q)` [L92]
- `theorem directExistence_forces_relocated_physical_happy (hDirect) : ∀ K p, 8 ≤ K → 1 ≤ p → HappyCell (carry4 (4^K) p) .. → ∃ q, 1 ≤ q ∧ HappyCell (carry4 (4^(K+1)) q) ..` [L108]
- `theorem four_power_happy_propagates (hDirect) (K p) (hK : 8 ≤ K) (hp : 1 ≤ p) (hHappy : HappyCell (carry4 (4^K) p) ..) : ∃ q, 1 ≤ q ∧ HappyCell (carry4 (4^(K+1)) q) ..` [L126]

### B.6 GSTFourPowerDirectNo22.lean (PASS)
- `theorem next_binary_zero_after_two_iff (prev bit : Nat) (hprev : prev < 3) (hbit : bit < 2) : (2 + prev + bit) / 3 = 0 ↔ (prev = 0 ∧ bit = 0)` [L13]
- `theorem source_two_forces_next_binary_one_of_no_common (R p : Nat) (hp : 1 ≤ p) (hNo : ¬ ∃ q, 1 ≤ q ∧ digit3 R q = 2 ∧ digit3 (4*R) q = 2) (h2 : digit3 R p = 2) : binaryCarry R (p+1) = 1` [L21]
- `theorem no_common_forbids_source_22 (R p) (hp) (hNo : same) (h2 : digit3 R p = 2) : digit3 R (p+1) ≠ 2` [L50]
- `theorem no_common_pow4_forbids_positive_22 (K p) (hp : 1 ≤ p) (hNo : ¬ ∃ q, 1 ≤ q ∧ digit3 (4^K) q = 2 ∧ digit3 (4^(K+1)) q = 2) : ¬ (digit3 (4^K) p = 2 ∧ digit3 (4^K) (p+1) = 2)` [L68]
- `theorem no_common_pow4_forbids_all_22 (K) (hNo : same) : ∀ p, ¬ (digit3 (4^K) p = 2 ∧ digit3 (4^K) (p+1) = 2)` [L86]

### B.7 GSTFourPowerDirectResidue.lean (PASS)
- `def digit3 (R p : Nat) : Nat := R / 3^p % 3` [L9]
- `def lteCoeff : Nat → Nat | 0 => 1 | r+1 => let c := lteCoeff r; c + 3^(r+1) * c^2 + 3^(2*r+1) * c^3` [L14]
- `theorem pow4_three_power_lte_exact : ∀ r : Nat, 4^(3^r) = 1 + 3^(r+1) * lteCoeff r` [L21]
- `theorem lteCoeff_mod3_one : ∀ r : Nat, lteCoeff r % 3 = 1` [L50]
- `theorem pow4_scaled_mod_next (r u : Nat) : 4^(3^r * u) % 3^(r+1) = 1` [L64]
- `theorem digit3_eq_of_mod_next (R S p : Nat) (hmod : R % 3^(p+1) = S % 3^(p+1)) : digit3 R p = digit3 S p` [L77]
- `theorem pow4_digit_period (p K u : Nat) : digit3 (4^(K + 3^p*u)) p = digit3 (4^K) p` [L106]
- `theorem pow4_mod3_one (m : Nat) : 4^m % 3 = 1` [L115]
- `theorem pow4_exponent_lift_one_digit (p m c : Nat) (hA : 4^(3^p) = 1 + 3^(p+1)*c) (hc : c % 3 = 1) : digit3 (4^(m + 3^p)) (p+1) = (digit3 (4^m) (p+1) + 1) % 3` [L120]
- `theorem pow4_exponent_lift_two_digit (p m c) (hA) (hc) : digit3 (4^(m + 2*3^p)) (p+1) = (digit3 (4^m) (p+1) + 2) % 3` [L139]
- `theorem pow4_exponent_trit_lift_digit (p m a : Nat) (ha : a < 3) : digit3 (4^(m + a*3^p)) (p+1) = (digit3 (4^m) (p+1) + a) % 3` [L156]
- `theorem row_two_overlap_of_mod9_five_or_six (L : Nat) (hres : L % 9 = 5 ∨ L % 9 = 6) : digit3 (4^L) 2 = 2 ∧ digit3 (4^(L+1)) 2 = 2` [L177]
- `theorem row_two_overlap_iff_mod9_five_or_six (L : Nat) : (digit3 (4^L) 2 = 2 ∧ digit3 (4^(L+1)) 2 = 2) ↔ (L % 9 = 5 ∨ L % 9 = 6)` [L215]
- `theorem no_common_two_forbids_mod9_five_six (K) (hNo : ¬ ∃ p, 1 ≤ p ∧ digit3 (4^K) p = 2 ∧ digit3 (4^(K+1)) p = 2) : K % 9 ≠ 5 ∧ K % 9 ≠ 6` [L251]

### B.8 GSTFourPowerDirectResidue27.lean (PASS)
- `theorem row_three_overlap_of_mod27_classes (K : Nat) (hres : K % 27 = 14 ∨ K % 27 = 18 ∨ K % 27 = 19 ∨ K % 27 = 25) : digit3 (4^K) 3 = 2 ∧ digit3 (4^(K+1)) 3 = 2` [L14]
- `theorem no_common_two_forbids_mod27_classes (K) (hNo : ¬ ∃ q, 1 ≤ q ∧ digit3 (4^K) q = 2 ∧ digit3 (4^(K+1)) q = 2) : K % 27 ≠ 14 ∧ K % 27 ≠ 18 ∧ K % 27 ≠ 19 ∧ K % 27 ≠ 25` [L90]

### B.9 GSTFourPowerDirectResidue81.lean (PASS)
- `def RowFourClass (r : Nat) : Prop := r = 8 ∨ r = 20 ∨ r = 41 ∨ r = 42 ∨ r = 51 ∨ r = 52 ∨ r = 53 ∨ r = 54 ∨ r = 55 ∨ r = 56 ∨ r = 57 ∨ r = 58 ∨ r = 66 ∨ r = 76` [L13]
- `theorem row_four_overlap_of_mod81_residue (K r : Nat) (hr : K % 81 = r) (h0 : digit3 (4^r) 4 = 2) (h1 : digit3 (4^(r+1)) 4 = 2) : digit3 (4^K) 4 = 2 ∧ digit3 (4^(K+1)) 4 = 2` [L19]
- `theorem row_four_overlap_of_mod81_classes (K : Nat) (hres : RowFourClass (K % 81)) : digit3 (4^K) 4 = 2 ∧ digit3 (4^(K+1)) 4 = 2` [L45]
- `theorem no_common_two_forbids_mod81_classes (K) (hNo : ¬ ∃ q, 1 ≤ q ∧ ..) : ¬ RowFourClass (K % 81)` [L66]

### B.10 GSTFourPowerDirectTransplantProbe.lean (FAIL — line 37:4: error: Unknown identifier `GSTFourPowerDirectExistenceNoAxiom`)
- `abbrev HappyGeThreeProvider : Prop := ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p)` [L26]
- `theorem directExistence_from_isolated_noaxiom (happy_ge_three : HappyGeThreeProvider) : FourPowerDirectExistence` [L33]
- `theorem creationMaster_from_isolated_noaxiom (happy_ge_three) : FourPowerCreationMaster` [L43]
- `theorem creationCertificate_from_isolated_noaxiom (happy_ge_three) (K) (hK5 : 5 ≤ K) (hK7 : K ≠ 7) : CreationCertificate (4^K)` [L52]
- FAIL (L36–39): the reference is split over two lines, `GSTFourPowerDirectExistenceNoAxiom` then `.fourPowerDirectExistence_from_physical_happy_ge_three`. After a line break the leading name is read as a TERM (field notation) and a namespace is not a term, hence "unknown identifier" at column 4. One-line repair plausible: YES — put the full dotted name on one line (or `open GSTFourPowerDirectExistenceNoAxiom`), exactly as the passing ProviderPipeline file does.

### B.11 GSTFourPowerExactExponentPeriod.lean (PASS)
- `private theorem three_pow_succ_gt_one (p : Nat) : 1 < 3^(p+1)` [L10]
- `theorem pow4_mod_one_iff_three_pow_dvd : ∀ p n : Nat, 4^n % 3^(p+1) = 1 ↔ 3^p ∣ n` [L17]

### B.12 GSTFourPowerExponentTritObstruction.lean (PASS)
- `def exponentPrefix (K p : Nat) : Nat := K % 3^p` [L11]; `def exponentTrit (K p : Nat) : Nat := K / 3^p % 3` [L14]
- `theorem exponent_prefix_trit_decomposition (K p : Nat) : K = exponentPrefix K p + exponentTrit K p * 3^p + 3^(p+1) * ((K / 3^p) / 3)` [L18]
- `theorem pow4_shared_trit_pair (p m a u : Nat) (ha : a < 3) : let K := m + a * 3^p + 3^(p+1) * u; digit3 (4^K) (p+1) = (digit3 (4^m) (p+1) + a) % 3 ∧ digit3 (4^(K+1)) (p+1) = (digit3 (4^(m+1)) (p+1) + a) % 3` [L38]
- `theorem pow4_pair_from_exponent_trit (K p : Nat) : digit3 (4^K) (p+1) = (digit3 (4^(exponentPrefix K p)) (p+1) + exponentTrit K p) % 3 ∧ digit3 (4^(K+1)) (p+1) = (digit3 (4^((exponentPrefix K p)+1)) (p+1) + exponentTrit K p) % 3` [L70]
- `theorem shifted_pair_eq_two_iff (d0 d1 a : Nat) (hd0 : d0 < 3) (hd1 : d1 < 3) (ha : a < 3) : ((d0 + a) % 3 = 2 ∧ (d1 + a) % 3 = 2) ↔ (d0 = d1 ∧ a = 2 - d0)` [L101]
- `theorem row_common_two_iff_prefix_killing_trit (K p : Nat) : (digit3 (4^K) (p+1) = 2 ∧ digit3 (4^(K+1)) (p+1) = 2) ↔ (digit3 (4^(exponentPrefix K p)) (p+1) = digit3 (4^((exponentPrefix K p)+1)) (p+1) ∧ exponentTrit K p = 2 - digit3 (4^(exponentPrefix K p)) (p+1))` [L111]
- `theorem pow4_digit_from_exponent_trit (K p : Nat) : digit3 (4^K) (p+1) = (digit3 (4^(exponentPrefix K p)) (p+1) + exponentTrit K p) % 3` [L134]
- `theorem equal_prefix_pair_has_killing_trit (p m u : Nat) (heq : digit3 (4^m) (p+1) = digit3 (4^(m+1)) (p+1)) : let d := digit3 (4^m) (p+1); let a := 2 - d; a < 3 ∧ digit3 (4^(m + a * 3^p + 3^(p+1) * u)) (p+1) = 2 ∧ digit3 (4^((m + a * 3^p + 3^(p+1) * u)+1)) (p+1) = 2` [L143]
- `theorem no_common_two_exponent_trit_obstruction (K p : Nat) (hNo : ¬ ∃ q, 1 ≤ q ∧ ..) (heq : prefix pair equal) : exponentTrit K p ≠ 2 - digit3 (4^(exponentPrefix K p)) (p+1)` [L180]

### B.13 GSTFourPowerHappyProvider.lean (PASS)
- `def CommonTwoGeThree (K : Nat) : Prop := ∃ p : Nat, 3 ≤ p ∧ digit3 (4^K) p = 2 ∧ digit3 (4^(K+1)) p = 2` [L21]
- `def PrefixHitGeThree (K : Nat) : Prop := ∃ p : Nat, 2 ≤ p ∧ digit3 (4^(exponentPrefix K p)) (p+1) = digit3 (4^((exponentPrefix K p)+1)) (p+1) ∧ exponentTrit K p = 2 - digit3 (4^(exponentPrefix K p)) (p+1)` [L29]
- `theorem commonTwoAt_ge_three_to_physical_happy (K p : Nat) (hp : 3 ≤ p) (hs : digit3 (4^K) p = 2) (ht : digit3 (4^(K+1)) p = 2) : HappyCell (carry4 (4^K) p) (digit3 (4^K) p)` [L42]
- `theorem commonTwoGeThree_to_physical_happy_ge_three (K) (h : CommonTwoGeThree K) : ∃ p, 3 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p)` [L79]
- `theorem row_three_commonTwoGeThree_of_mod27_classes (K) (hres : K % 27 ∈ {14,18,19,25}) : CommonTwoGeThree K` [L89]; `theorem row_four_commonTwoGeThree_of_mod81_classes (K) (hres : RowFourClass (K % 81)) : CommonTwoGeThree K` [L97]
- `theorem commonTwoGeThree_of_prefix_killing_trit (K p : Nat) (hp : 2 ≤ p) (heq : prefix pair equal) (hkill : exponentTrit K p = 2 - digit3 (4^(exponentPrefix K p)) (p+1)) : CommonTwoGeThree K` [L105]
- `theorem commonTwoGeThree_of_prefixHitGeThree (K) (hHit : PrefixHitGeThree K) : CommonTwoGeThree K` [L123]
- `theorem no_commonTwoGeThree_exponent_trit_obstruction (K p : Nat) (hp : 2 ≤ p) (hNo : ¬ CommonTwoGeThree K) (heq) : exponentTrit K p ≠ 2 - digit3 (4^(exponentPrefix K p)) (p+1)` [L132]
- `theorem happy_ge_three_of_mod27_row_three (K) (hres) : ∃ p, 3 ≤ p ∧ HappyCell ..` [L147]; `happy_ge_three_of_mod81_row_four` [L158]; `happy_ge_three_of_prefixHitGeThree` [L168]
- `theorem four_power_happy_ge_three_from_commonTwoGeThree (hProvider : ∀ K : Nat, 8 ≤ K → CommonTwoGeThree K) (K) (hK : 8 ≤ K) : ∃ p, 3 ≤ p ∧ HappyCell ..` [L180]; `four_power_happy_ge_three_from_prefixHitGeThree (hProvider : ∀ K, 8 ≤ K → PrefixHitGeThree K)` [L192]
- `def FourPowerHappyGeThreeFromMonolith : Prop := ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p)` [L203]

### B.14 GSTFourPowerMultiscaleRenormalization.lean (FAIL — line 72:4: error: Type mismatch: After simplification, term)
- `def scaleOrbit (m : Nat) : Nat → Nat | 0 => 0 | q+1 => 4^(3^m) * scaleOrbit m q + lteCoeff m` [L15]
- `theorem scaleOrbit_exact (m : Nat) : ∀ q : Nat, 4^(3^m * q) = 1 + 3^(m+1) * scaleOrbit m q` [L20]
- `theorem scaleOrbit_mod_three (m : Nat) : ∀ q : Nat, scaleOrbit m q % 3 = q % 3` [L40]
- `theorem scaleOrbit_three_mul (m q : Nat) : scaleOrbit m (3*q) = 3 * scaleOrbit (m+1) q` [L51] — FAILS at L72
- `theorem scaleOrbit_zero_succ (q : Nat) : scaleOrbit 0 (q+1) = 4 * scaleOrbit 0 q + 1` [L77]; `scaleOrbit_one_succ (q) : scaleOrbit 1 (q+1) = 64 * scaleOrbit 1 q + 7` [L83]; `scaleOrbit_one_point (m) : scaleOrbit m 1 = lteCoeff m` [L88]; `coarse_power_factorization (m q) : 4^(3^m*q) = 1 + 3^(m+1) * scaleOrbit m q` [L94]
- FAIL (L69–73): after `hmul : 3^(m+1) * scaleOrbit m (3*q) = 3^((m+1)+1) * scaleOrbit (m+1) q` the step `simpa [Nat.pow_succ, Nat.mul_assoc] using hmul` must match the goal `… = 3^(m+1) * (3 * scaleOrbit (m+1) q)`; the simp set expands both powers into `3^m * 3` products and the two sides land in different association/commutation normal forms. One-line repair plausible (UNVERIFIED): `rw [hmul]; rw [Nat.pow_succ]; ring` (ring must see the powers expanded first). Theorems after L51 in this file are not reachable until this is fixed.

### B.15 GSTFourPowerNo22Magnitude.lean (PASS)
- `def No22Ternary (X : Nat) : Prop := ∀ j : Nat, ¬ (digit3 X j = 2 ∧ digit3 X (j+1) = 2)` [L11]
- `theorem digit3_div_three_pow_shift (X q j : Nat) : digit3 (X / 3^q) j = digit3 X (q+j)` [L16]
- `theorem no22_div_three_pow (X q : Nat) (hno : No22Ternary X) : No22Ternary (X / 3^q)` [L21]
- `theorem no22_low_pair_le_seven (X) (hno) : X % 9 ≤ 7` [L34]
- `theorem no22_nine_power_bound (X m : Nat) (hX : X < 9^m) (hno : No22Ternary X) : 8 * X ≤ 7 * (9^m - 1)` [L66]

### B.16 GSTFourPowerOntologicalAdapter.lean (PASS)
- `def CreationCertificate (R : Nat) : Prop := ∃ p : Nat, 1 ≤ p ∧ R / 3^p % 3 = 2 ∧ ((4 * (R % 3^p)) / 3^p % 3 = 0 ∨ ((4 * (R % 3^p)) / 3^p % 3 = 1 ∧ R / 3^(p+1) % 3 = 2))` [L12]
- `def FourPowerCreationMaster : Prop := ∀ K : Nat, 5 ≤ K → K ≠ 7 → CreationCertificate (4^K)` [L20]
- `theorem creation_certificate_to_navigation (R : Nat) (hCreate : CreationCertificate R) : Navigation R` [L25]
- `theorem gst_four_power_ontological_navigation_of_master (hMaster : FourPowerCreationMaster) (K) (hK5 : 5 ≤ K) (hK7 : K ≠ 7) : Navigation (4^K)` [L52]

### B.17 GSTFourPowerThirdWave.lean (PASS)
- `def prefixBand (K p : Nat) : Prop := 4 * (4^K % 3^p) < 3^p ∨ 3 * 3^p ≤ 4 * (4^K % 3^p)` [L59]; `def thirdWaveRow (K p) : Prop := digit3 (4^K) p = 2 ∧ prefixBand K p` [L63]; `def thirdWave (K : Nat) : Prop := ∃ p, 1 ≤ p ∧ thirdWaveRow K p` [L67]
- `theorem digit3_four_mul_of_lt (R p) (hband : 4 * (R % 3^p) < 3^p) : digit3 (4 * R) p = (4 * (R / 3^p)) % 3` [L74]; `_of_ge (hband : 3 * 3^p ≤ 4 * (R % 3^p)) : digit3 (4 * R) p = (4 * (R / 3^p) + 3) % 3` [L88]; `_of_mid1 (hlo : 3^p ≤ 4 * (R % 3^p)) (hhi : 4 * (R % 3^p) < 2 * 3^p) : .. = (4 * (R / 3^p) + 1) % 3` [L107]; `_of_mid2 (hlo : 2 * 3^p ≤ ..) (hhi : .. < 3 * 3^p) : .. = (4 * (R / 3^p) + 2) % 3` [L126]
- `theorem row_pair_iff_band (K p : Nat) : (digit3 (4^K) p = 2 ∧ digit3 (4^(K+1)) p = 2) ↔ thirdWaveRow K p` [L151]
- `theorem thirdWave_iff_commonTwo (K : Nat) : thirdWave K ↔ CommonTwo K` [L187]
- `theorem fourPowerDirectExistence_iff_thirdWave : FourPowerDirectExistence ↔ ∀ K : Nat, 5 ≤ K → K ≠ 7 → thirdWave K` [L196]
- `theorem thirdWave_of_mod9_five_or_six (K) (hres : K % 9 = 5 ∨ K % 9 = 6) : thirdWave K` [L205]; `thirdWave_of_mod27_row_three (K) (hres : mod-27 class) : thirdWave K` [L211]
- Header (L31–47) records, NOT discharged: gate-dodging classes grow ≈ 2.48 per level; measured exception set {0,1,2,3,4,7}.

### B.18 GSTFourPowerThirdWaveMultiscaleBridge.lean (UNRESOLVED — imports B.14)
- `theorem scaleOrbit_zero_eq_affineOrbit (q) : scaleOrbit 0 q = affineOrbit q` [L17]; `scaleOrbit_one_eq_renormOrbit (q) : scaleOrbit 1 q = renormOrbit q` [L26]
- `theorem affineOrbit_three_mul_multiscale (q) : affineOrbit (3*q) = 3 * scaleOrbit 1 q` [L37] (uses the failing scaleOrbit_three_mul); `affineOrbit_three_mul_add_one_multiscale (q) : affineOrbit (3*q+1) = 1 + 12 * scaleOrbit 1 q` [L43]; `affineOrbit_three_mul_add_two_multiscale (q) : affineOrbit (3*q+2) = 5 + 48 * scaleOrbit 1 q` [L50]
- `theorem tail3_affineOrbit_three_mul_multiscale (q) : tail3 (affineOrbit (3*q)) = scaleOrbit 1 q` [L57]; `tail3_affineOrbit_three_mul_add_one_multiscale (q) : tail3 (affineOrbit (3*q+1)) = 4 * scaleOrbit 1 q` [L64]; `tail3_affineOrbit_three_mul_add_two_multiscale (q) : tail3 (affineOrbit (3*q+2)) = 16 * scaleOrbit 1 q + 1` [L72]
- `theorem noCommonTwo_three_mul_scale_iff (q) : (¬ CommonTwo (3*q)) ↔ BadChannel 0 (scaleOrbit 1 q)` [L79]; `noCommonTwo_three_mul_add_one_scale_iff (q) : (¬ CommonTwo (3*q+1)) ↔ BadChannel 1 (4 * scaleOrbit 1 q)` [L85]; `noCommonTwo_three_mul_add_two_scale_iff (q) : (¬ CommonTwo (3*q+2)) ↔ BadChannel 3 (16 * scaleOrbit 1 q + 1)` [L91]
- `def ThirdWaveNoCommonDescent : Prop := (∀ q, ¬ CommonTwo (3*q) → ¬ CommonTwo q) ∧ (∀ q, ¬ CommonTwo (3*q+1) → ¬ CommonTwo q) ∧ (∀ q, ¬ CommonTwo (3*q+2) → ¬ CommonTwo q)` [L97]
- `def MultiscaleBranchBadDescent : Prop := (∀ q, BadChannel 0 (scaleOrbit 1 q) → BadChannel 1 (scaleOrbit 0 q)) ∧ (∀ q, BadChannel 1 (4 * scaleOrbit 1 q) → BadChannel 1 (scaleOrbit 0 q)) ∧ (∀ q, BadChannel 3 (16 * scaleOrbit 1 q + 1) → BadChannel 1 (scaleOrbit 0 q))` [L103]
- `theorem thirdWaveNoCommonDescent_iff_multiscale : ThirdWaveNoCommonDescent ↔ MultiscaleBranchBadDescent` [L116]
- `theorem cubic_reference_transport (n h p e a : Nat) (hp : 1 ≤ p) (H : 4^n % 3^(p+1) = (4^h + e * 3^p) % 3^(p+1)) : 4^(3*n+a) % 3^(p+2) = (4^(3*h+a) + e * 3^(p+1)) % 3^(p+2)` [L177]
- `theorem cubic_cone_commonTwo (s b r : Nat) (hs : 1 ≤ s) (hb : b % 3 = 2) (hsmall : 4^(r+1) < 3^(s+1)) : CommonTwo (3^s * b + r)` [L303] (unconditional kill)

### B.19 GSTFourPowerThirdWaveMultiscaleClosure.lean (UNRESOLVED — imports B.18)
- private `commonTwo_5` (row 2), `_6` (2), `_8` (4), `_9` (7), `_10` (10), `_11` (10), `_12` (10), `_13` (14), `_14` (2), `_21` (5), `_22` (6), `_23` (2) [L12–46]
- `private theorem commonTwo_small (K) (hK5 : 5 ≤ K) (hK15 : K < 15) (hK7 : K ≠ 7) : CommonTwo K` [L48]
- `theorem fourPowerDirectExistence_of_thirdWaveNoCommonDescent (hDesc : ThirdWaveNoCommonDescent) : FourPowerDirectExistence` [L67]

### B.20 GSTGhostRayExclusion.lean (PASS; namespace GSTGhostRay)
- `def GhostRay (u : Nat) : Prop := ∀ k : Nat, 3 ≤ k → 3^(k-1) ≤ (GSTTowerFire.c (k-1) * u) % 3^k ∧ (GSTTowerFire.c (k-1) * u) % 3^k < 2 * 3^(k-1)` [L46] (c s = (4^(3^s) − 1)/3^(s+1))
- `theorem c_eq_lteCoeff (n : Nat) : GSTTowerFire.c n = GSTCanonicalTailLTE.lteCoeff n` [L56]
- `theorem c_stable (v w : Nat) (hw : v ≤ w) : GSTTowerFire.c w % 3^(v+1) = GSTTowerFire.c v % 3^(v+1)` [L67]
- `theorem ghost_residue_shape (u) (hg : GhostRay u) : ∀ k : Nat, 3 ≤ k → 2 * ((GSTTowerFire.c (k-1) * u) % 3^k) + 9 = 2 * ((GSTTowerFire.c 1 * u) % 9) + 3^k` [L83]
- `theorem ghost_congruence (u) (hg) (k) (hk : 3 ≤ k) : ∃ m : Nat, 2 * (GSTTowerFire.c (k-1) * u) + 9 = 2 * ((GSTTowerFire.c 1 * u) % 9) + 3^k * m` [L143]
- `theorem ghost_tower_lock (u) (hg) (s) (hs : 2 ≤ s) : ∃ m : ℤ, (2*(u:ℤ) * ((4:ℤ)^(3^s) - 1) - (2*(((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 9) * (3:ℤ)^(s+1)) = (3:ℤ)^(2*s+2) * m` [L157]
- `theorem ghost_witness (u) (hg) (s) (hs : 2 ≤ s) : ∃ m : ℤ, (2*(u:ℤ) * ((4:ℤ)^(3^s) - 1) - ((6*(((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 27) * (3:ℤ)^s)) = (3:ℤ)^(2*s+2) * m` [L182]
- `theorem ghost_convergence (u) (hg : GhostRay u) : ∀ (k : Nat), ∃ S : Nat, ∀ s : Nat, S ≤ s → (3:ℤ)^k ∣ (2*(u:ℤ) * ((4:ℤ)^(3^s) - 1) - ((6*(((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 27) * (3:ℤ)^s))` [L196]
- `theorem ghost_head_unit (u : Nat) (h3 : ¬ 3 ∣ u) : ¬ 3 ∣ (GSTTowerFire.c 1 * u) % 9` [L210]
- `theorem exists_three_free_decomp : ∀ (fuel K : Nat), 1 ≤ K → K ≤ fuel → ∃ s u : Nat, K = 3^s * u ∧ ¬ 3 ∣ u` [L230]
- NOTE: the header invokes an external input (a named transcendence statement) but NO hypothesis of that kind appears in this file; L251 says the "obsolete fixed-precision/two-input terminal socket has been removed". In the repository's own vocabulary the chain stops at `ghost_convergence`.

### B.21 GSTGraphV2BlockScratch.lean (PASS)
- `theorem gst_affine_block_step_exactV2S (B z T q k : Nat) : gstAffineMulCarryS B z T (q+k) = (gstAffineMulCarryS B z T q + B * ((T / 3^q) % 3^k)) / 3^k` [L30]
- `theorem gst_shared_information_block_echoV2S (A c D z T q k : Nat) (hD : D = 3^k) (hA : A = 1 + D*c) : let S := gstAffineMulCarryS (4*A) (1 + 4*z) T q; let U := (T / 3^q) % D; gstAffineMulCarryS (4*A) (1 + 4*z) T (q+k) = 4*c*U + (S + 4*U) / D` [L60]

### B.22 GSTGraphV2CanonicalDescentOntology.lean (PASS)
- `theorem canonicalEnergy_cut_decomposition (s n) : canonicalEnergy s n = 1 + 3^(s+2) * canonicalTail (s+1) n` [L23]
- `theorem canonical_right_energy_cut_decomposition (s n) : 4^(canonicalWidth s) * canonicalEnergy s n = (1 + 3^(s+1)) + 3^(s+2) * (prefixOffset s + 4^(3^s) * canonicalTail (s+1) n)` [L32]
- `theorem canonical_right_low_prefix_lt_cut (s) : 1 + 3^(s+1) < 3^(s+2)` [L51]; `canonical_right_low_prefix_seed_one (s) (hs : 1 ≤ s) : (4 * (1 + 3^(s+1))) / 3^(s+2) = 1` [L60]
- `theorem canonical_graph_childCarry_cut_zero (s n) (hs : 1 ≤ s) : (graph (canonicalEnergy s n) 0 (s+2)).seven.carry = 0` [L83]
- `theorem canonical_graph_childTail_cut_exact (s n) : (graphCoupledState (canonicalEnergy s n) (canonicalWidth s) (s+2)).childTail = canonicalTail (s+1) n` [L100]
- `theorem canonical_graph_right_descent_cut_exact (s n) : (graph (canonicalEnergy s n) (canonicalWidth s) (s+2)).seven.descent = prefixOffset s + 4^(3^s) * canonicalTail (s+1) n` [L109]
- `theorem canonical_graph_parentSeed_cut_one (s n) (hs : 1 ≤ s) : (graph .. (canonicalWidth s) (s+2)).seven.carry = 1` [L126]
- `theorem canonical_graph_parentOffset_cut_exact (s n) : (graphCoupledState .. (s+2)).parentOffset = prefixOffset s` [L148]
- `theorem canonical_graph_childResidue_cut_exact (s n) (hs) : (graphCoupledState .. (s+2)).childResidue = 1 + 4 * prefixOffset s` [L179]
- `theorem canonical_graph_parentWord_cut_exact (s n) : (graphCoupledState .. (s+2)).parentWord (4^(canonicalWidth s)) = prefixOffset s + 4^(3^s) * canonicalTail (s+1) n` [L201]
- `theorem canonical_graphCoupledState_cut_packet (s n) (hs : 1 ≤ s) : parentSeed = 1 ∧ parentOffset = prefixOffset s ∧ childResidue = 1 + 4 * prefixOffset s ∧ childCarry = 0 ∧ childTail = canonicalTail (s+1) n ∧ parentWord (4^(canonicalWidth s)) = prefixOffset s + 4^(3^s) * canonicalTail (s+1) n` [L213]

### B.23 GSTGraphV2CanonicalEscape.lean (PASS)
- `def canonicalChildTail (s n) : Nat := canonicalTail (s+1) n` [L27]; `def canonicalParentTail (s n) : Nat := prefixOffset s + 4^(3^s) * canonicalChildTail s n` [L31]
- `theorem canonical_child_energy_decomposition (s n) : 4^(3^(s+1) * n) = 1 + 3^(s+2) * canonicalChildTail s n` [L35]; `canonical_parent_energy_decomposition (s n) : 4^(3^s) * 4^(3^(s+1) * n) = (1 + 3^(s+1)) + 3^(s+2) * canonicalParentTail s n` [L44]
- `theorem canonical_left_seed_adapter (s n q) (hs : 1 ≤ s) : HappyCell (graph (4^(3^(s+1)*n)) 0 (s+2+q)) .. ↔ SeedHappy 0 0 (canonicalChildTail s n) q` [L99]
- `theorem canonical_right_seed_adapter (s n q) (hs) : HappyCell (graph (4^(3^(s+1)*n)) (3^s) (s+2+q)) .. ↔ SeedHappy 1 1 (canonicalParentTail s n) q` [L123]
- `theorem canonical_left_u_jump_adapter (s n j) (hs) : gstUJumpExact (graph .. 0 (s+2+j)) .. = gstUJumpExact (GSTV2.affineCarry 0 (canonicalChildTail s n) j) (GSTV2.digit .. j)` [L143]; `canonical_right_u_jump_adapter` [L165] (affineCarry 1 on the parent tail)
- `theorem canonical_base_carry_zero (s n) (hs) : (graph (4^(3^(s+1)*n)) 0 (s+2)).seven.carry = 0` [L187]
- `theorem canonical_latent_gate_packet (s n q) (hs) (hChild : SeedHappy 0 0 (canonicalChildTail s n) q) (hRightBad : ∀ j, ¬ SeedHappy 1 1 (canonicalParentTail s n) j) : GSTV2.LatentGateTransfer (4^(3^s)) (graphCoupledState (4^(3^(s+1)*n)) (3^s) (s+2)) q` [L206]
- `def canonicalCutOffset (r n K) : Nat := canonicalTail r (n % 3^K) / 3^K` [L226]
- `theorem canonicalTail_cut_quotient_exact (r n K) : canonicalTail r n / 3^K = canonicalCutOffset r n K + 4^((n % 3^K) * 3^r) * canonicalTail (r+K) (n / 3^K)` [L230]
- `theorem canonical_controller_childTail_cut_exact (s n K) : (coupledOrbit (4^(3^s)) st K).childTail = canonicalCutOffset (s+1) n K + 4^((n % 3^K) * 3^(s+1)) * canonicalTail (s+1+K) (n / 3^K)` [L265]
- `theorem canonical_graph_u_cut_recoordinate_exact (s n K x p) : carry and digit of (graph (canonicalEnergy s n) x p) equal those of (graph (uTailEnergy (s+1) n K) (uPhaseShift (s+1) n K + x) p)` [L288]
- `theorem canonical_terminal_graph_u_packet (s n K p) (hterm : n / 3^K = 0) : child/right cells equal those of graph 1 at P and P+N ∧ graphUPotential 1 0 (P+N) p = graphUPotential 1 P N p + 4^N * graphUPotential 1 0 P p` [L303]
- `theorem terminal_unit_origin_neutral (p) (hp : 2 ≤ p) : (graph 1 0 p).seven.carry = 0 ∧ ..digit = 0` [L334]
- `theorem canonical_child_residue_packet_nonzero (s n q) (hs) (hChild) (hRightBad) : canonicalChildTail s n % 3^(q+1) ≠ 0` [L352]
- `theorem canonicalTail_pow_dvd_of_origin_pow_dvd (r n K) (hdiv : 3^K ∣ n) : 3^K ∣ canonicalTail r n` [L404]
- `theorem canonical_origin_prefix_nonzero_of_tail_prefix_nonzero (r n K) (htail : canonicalTail r n % 3^K ≠ 0) : n % 3^K ≠ 0` [L425]
- `theorem canonical_origin_packet_nonzero (s n q) (hs) (hChild) (hRightBad) : n % 3^(q+1) ≠ 0` [L437]
- `theorem nat_no_unbounded_ternary_support (n : Nat) : ¬ (∀ K : Nat, ∃ r : Nat, K ≤ r ∧ (n / 3^r) % 3 ≠ 0)` [L457]

### B.24 GSTGraphV2CanonicalEscapeProbe.lean (FAIL — line 39:35: error: unsolved goals)
- `theorem canonical_bad_parent_forces_unbounded_origin_support_probe (s n q : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n) (hChild : HappyCell (graph (canonicalEnergy s n) 0 (s+2+q)) ..) (hRightBad : ∀ j, ¬ HappyCell (graph (canonicalEnergy s n) (canonicalWidth s) (s+2+j)) ..) : ∀ K : Nat, ∃ r : Nat, K ≤ r ∧ (n / 3^r) % 3 ≠ 0` [L30]
- FAIL (L125–126): the proof assembles the cut packet, the phase seeds, the bad control, the latent gate, the ledger and the orbit identification, then `trace_state; omega`; the goal is not an arithmetic consequence of those facts. One-line repair plausible: NO — the file itself says the checkpoint "intentionally remains RED until the regeneration seam closes". The conclusion contradicts `nat_no_unbounded_ternary_support`, so a proof would show that (Happy child at the cut, all-bad parent) is impossible for n ≥ 1; this is the open escape seam.

### B.25 GSTGraphV2CanonicalInfiniteCycle.lean (PASS)
- `def canonicalController (s n) : CoupledState := graphCoupledState (canonicalEnergy s n) (canonicalWidth s) (s + 2)` [L19]
- `theorem coupledOrbit_add_exact (A) (initial : CoupledState) (a b : Nat) : coupledOrbit A initial (a + b) = coupledOrbit A (coupledOrbit A initial a) b` [L27]
- `theorem coupledOrbit_cycle_all_turns (A) (initial) (a L : Nat) (hcycle : coupledOrbit A initial a = coupledOrbit A initial (a + L)) : ∀ m, coupledOrbit A initial (a + m * L) = coupledOrbit A initial a` [L40]
- `theorem canonical_controller_cycle_all_turns (s n a L) (hcycle : coupledOrbit (4^(canonicalWidth s)) (canonicalController s n) a = .. (a + L)) : ∀ m, ..` [L64]
- `theorem canonical_cycle_ledger_packet (s n a L) (hcycle) : ∀ m, initial.parentPast (4^(canonicalWidth s)) (a + m*L) + 3^(a + m*L) * (coupledOrbit .. (a + m*L)).childResidue = initial.childResidue + 4^(canonicalWidth s) * initial.childPast (a + m*L)` [L80]
- `theorem canonical_graph_state_cycle_all_turns (s n a L) (hcycle : graphCoupledState (canonicalEnergy s n) (canonicalWidth s) (s+2+a) = graphCoupledState .. (s+2+(a+L))) : ∀ m, graphCoupledState .. (s + 2 + (a + m*L)) = graphCoupledState .. (s + 2 + a)` [L109]
- `theorem canonical_graph_observables_cycle_all_turns (s n a L) (hcycle : same) : ∀ m, left/right carry and digit at p = s+2+(a+m*L) equal those at p0 = s+2+a ∧ graphUPotential (canonicalEnergy s n) 0 (canonicalWidth s) p = graphUPotential .. p0` [L138]

### B.26 GSTGraphV2CanonicalNWave.lean (PASS)
- `def nWaveShift (s n K) : Nat := uPhaseShift (s+1) n K` [L19]; `def nWaveEnergy (s n K) : Nat := uTailEnergy (s+1) n K` [L23]
- `theorem canonical_n_wave_physical (s n K x p) : carry, digit of (graph (canonicalEnergy s n) x p) equal those of (graph (nWaveEnergy s n K) (nWaveShift s n K + x) p)` [L27]
- `theorem canonical_n_wave_happy_iff (s n K x p) : HappyCell .. ↔ HappyCell ..` [L37]
- `theorem canonical_n_wave_bad_trace_iff (s n K x b) : (∀ j, ¬ HappyCell (graph (canonicalEnergy s n) x (b+j)) ..) ↔ (∀ j, ¬ HappyCell (graph (nWaveEnergy s n K) (nWaveShift s n K + x) (b+j)) ..)` [L50]
- `theorem canonical_n_wave_strip_packet_iff (s n K x b q) : (HappyCell at x,(b+q) ∧ ∀ j, ¬ HappyCell at (x + canonicalWidth s),(b+j)) on canonicalEnergy ↔ the same packet on nWaveEnergy with shift` [L66]
- `theorem canonical_n_wave_terminal_energy (s n K) (hK : n / 3^K = 0) : nWaveEnergy s n K = 1` [L96]
- `theorem canonical_n_wave_terminal_strip_packet_iff (s n K x b q) (hK : n / 3^K = 0) : packet on canonicalEnergy ↔ packet on graph 1 at shift nWaveShift s n K + x` [L104]

### B.27 GSTGraphV2CanonicalPhaseSteering.lean (PASS)
- `theorem lteCoeff_mod9_seven_of_one_le : ∀ s : Nat, 1 ≤ s → lteCoeff s % 9 = 7` [L20] (lteCoeff = GSTCanonicalTailLTE.lteCoeff)
- `theorem prefixOffset_mod3_two (s) (hs : 1 ≤ s) : prefixOffset s % 3 = 2` [L48]
- `theorem canonicalTail_mod3_origin (r n) : canonicalTail r n % 3 = n % 3` [L65]
- `theorem canonical_right_digit_cut_phase (s n) (hs : 1 ≤ s) : (graph (canonicalEnergy s n) (canonicalWidth s) (s+2)).seven.digit = (2 + n % 3) % 3` [L81]
- `theorem canonical_right_phase_zero_next_seed (s n) (hs) (ha : n % 3 = 0) : (graph .. (canonicalWidth s) (s+3)).seven.carry = 3` [L98]; `_phase_one_next_seed (ha : n % 3 = 1) : .. = 0` [L113]; `_phase_two_next_seed (ha : n % 3 = 2) : .. = 1` [L128]

### B.28 GSTGraphV2CanonicalPhaseWaveProbe.lean (PASS)
- `theorem canonicalTail_zero_exact (r) : canonicalTail r 0 = 0` [L17]; `canonicalTail_succ_exact (r n) : canonicalTail r (n+1) = canonicalTail r n + 4^(n * 3^r) * canonicalTail r 1` [L26]
- `theorem pow4_canonical_multiple_mod9_one (r n) (hr : 1 ≤ r) : 4^(n * 3^r) % 9 = 1` [L36]
- `theorem canonicalTail_mod9_linear (r n) (hr : 1 ≤ r) : canonicalTail r n % 9 = (7*n) % 9` [L50]
- `theorem lteCoeff_mod27_sixteen_of_two_le : ∀ r : Nat, 2 ≤ r → lteCoeff r % 27 = 16` [L68]
- `theorem prefixOffset_mod9_five (s) (hs : 2 ≤ s) : prefixOffset s % 9 = 5` [L102]
- `theorem canonical_parent_tail_mod9 (s n) (hs : 2 ≤ s) : (prefixOffset s + 4^(3^s) * canonicalTail (s+1) n) % 9 = (5 + 7*n) % 9` [L121]
- `theorem canonical_parent_mod9_three_happy (s n) (hs : 2 ≤ s) (hn : n % 9 = 3) : SeedHappy 1 1 (prefixOffset s + 4^(3^s) * canonicalTail (s+1) n) 1` [L135]; `canonical_parent_mod9_four_happy (hn : n % 9 = 4)` [L153]
- `theorem canonical_parent_bad_forbids_mod9_three_four (s n) (hs : 2 ≤ s) (hBad : ∀ j, ¬ SeedHappy 1 1 (parent tail) j) : n % 9 ≠ 3 ∧ n % 9 ≠ 4` [L171]

### B.29 GSTGraphV2CanonicalRenormalization.lean (PASS)
- `def phaseOffset (r a) : Nat := canonicalTail r a / 3` [L13]
- `theorem canonicalTail_block_recurrence (r a m) : canonicalTail r (a + 3*m) = canonicalTail r a + 3 * 4^(a * 3^r) * canonicalTail (r+1) m` [L17]
- `theorem canonicalTail_power_block_recurrence (r a m K) : canonicalTail r (a + 3^K * m) = canonicalTail r a + 3^K * 4^(a * 3^r) * canonicalTail (r+K) m` [L86]
- `theorem canonicalTail_zero_power_strip (r m K) : canonicalTail r (3^K * m) = 3^K * canonicalTail (r+K) m` [L152]
- `theorem canonicalTail_two_exact (r) : canonicalTail r 2 = 2 * canonicalTail r 1 + 3^(r+1) * canonicalTail r 1 * canonicalTail r 1` [L164]
- `theorem canonicalTail_mod_three (r a) (ha : a < 3) : canonicalTail r a % 3 = a` [L203]
- `theorem canonicalTail_three_adic_strip (r a m) (ha : a < 3) : canonicalTail r (a + 3*m) = a + 3 * (phaseOffset r a + 4^(a * 3^r) * canonicalTail (r+1) m)` [L220]
- `theorem canonicalTail_zero_strip (r m) : canonicalTail r (3*m) = 3 * canonicalTail (r+1) m` [L234]
- `theorem canonicalTail_one_strip (r m) : canonicalTail r (1 + 3*m) = 1 + 3 * (prefixOffset r + 4^(3^r) * canonicalTail (r+1) m)` [L246]

### B.30 GSTGraphV2CanonicalSheetTranslation.lean (PASS)
- `theorem graph_energy_shift_physical (E k t p) : carry, space, digit, descent, nextDescent of (graph (4^k * E) t p) equal those of (graph E (k+t) p)` [L20]
- `theorem graph_energy_shift_happy_iff (E k t p) : HappyCell (graph (4^k * E) t p) .. ↔ HappyCell (graph E (k+t) p) ..` [L41]
- `theorem canonicalEnergy_three_adic_translate (s a m) : canonicalEnergy s (a + 3*m) = 4^(a * 3^(s+1)) * canonicalEnergy (s+1) m` [L54]
- `theorem canonical_graph_three_adic_physical (s a m t p) : the five fields of (graph (canonicalEnergy s (a+3*m)) t p) equal those of (graph (canonicalEnergy (s+1) m) (a*3^(s+1)+t) p)` [L68]
- `theorem canonical_graph_three_adic_happy_iff (s a m t p) : HappyCell .. ↔ HappyCell ..` [L85]
- `theorem canonical_graph_three_adic_bad_trace_iff (s a m t b) : all-depth bad trace at (s, a+3m, t) ↔ at (s+1, m, a*3^(s+1)+t)` [L98]

### B.31 GSTGraphV2CanonicalSignedPrefixBridge.lean (PASS)
- `theorem canonical_seeded_u_gap_positive (s n q) (hChild : SeedHappy 0 0 (canonicalChildTail s n) q) (hRightBad : ∀ j, ¬ SeedHappy 1 1 (canonicalParentTail s n) j) : 0 < Σ_{j<q+1} 3^j * (gstUJumpExact (affineCarry 1 (parent tail) j) (digit .. j) - 4^(3^s) * gstUJumpExact (affineCarry 0 (child tail) j) (digit .. j))` [L22]
- `theorem canonical_graph_u_gap_positive (s n q) (hs : 1 ≤ s) (hChild) (hRightBad) : same with the physical right/left graph cells at rows s+2+j` [L49]
- `theorem canonical_graph_u_potential_growth_positive (s n q) (hs) (hChild) (hRightBad) : 0 < 3^(q+1) * graphUPotential (canonicalEnergy s n) 0 (canonicalWidth s) (s+2+(q+1)) - graphUPotential (canonicalEnergy s n) 0 (canonicalWidth s) (s+2)` [L70]

### B.32 GSTGraphV2CanonicalTerminalExtinctionProbe.lean (PASS)
- `theorem physical_happy_forces_negative_u_jump (E t p) (hH : HappyCell (graph E t p) ..) : gstUJumpExact (graph E t p).seven.carry (graph E t p).seven.digit < 0` [L18]
- `theorem physical_bad_forces_nonnegative_u_jump (E t p) (hB : ¬ HappyCell ..) : 0 ≤ gstUJumpExact ..` [L31]
- `theorem canonical_width_u_derivative_positive (s n p) (hLeft : HappyCell (graph 1 (3^(s+1) * n) p) ..) (hRight : ¬ HappyCell (graph 1 (3^(s+1) * n + 3^s) p) ..) : 0 < 3 * graphUPotential 1 (3^(s+1) * n) (3^s) (p+1) - graphUPotential 1 (3^(s+1) * n) (3^s) p` [L46]
- `theorem seeded_weighted_u_jump_exact (D X K) : Σ_{j<K} 3^j * gstUJumpExact (affineCarry D X j) (digit X j) = 3^K * gstUChargeExact (affineCarry D X K) - gstUChargeExact D - 24 * (X % 3^K)` [L64]
- `theorem seeded_zero_weighted_u_prefix_negative_of_happy (X q) (hHappy : GSTV2.Happy (naturalCarry X q) (digit X q)) : Σ_{j<q+1} 3^j * gstUJumpExact (affineCarry 0 X j) (digit X j) < 0` [L109]
- `theorem affineCarry_one_lt_four (X j) : GSTV2.affineCarry 1 X j < 4` [L182]
- `theorem seeded_one_bad_weighted_u_prefix_nonnegative (X K) (hBad : GSTV2.SeededBadTrace 1 X) : 0 ≤ Σ_{j<K} 3^j * gstUJumpExact (affineCarry 1 X j) (digit X j)` [L191]
- `theorem seeded_coupled_weighted_u_gap_positive (A child parent q) (hA : 0 < A) (hChild : GSTV2.Happy (naturalCarry child q) (digit child q)) (hParentBad : SeededBadTrace 1 parent) : 0 < Σ_{j<q+1} 3^j * (gstUJumpExact (affineCarry 1 parent j) (digit parent j) - A * gstUJumpExact (affineCarry 0 child j) (digit child j))` [L219]
- `theorem carryWord_eq_zero_of_window_neutral (E p start) : ∀ N, (∀ j < N, carry = 0) → carryWord E p start N = 0` [L269]
- `theorem graph_u_potential_vacuum_baseline_of_window_neutral (E start N p) (hLeft) (hRight) (hWindow : all carries 0) : graphUPotential E start N p = 5 - 4^N * 5` [L286]
- `theorem unit_graph_cell_neutral_of_pow_lt (t p) (hpow : 4^(t+1) < 3^p) : (graph 1 t p).seven.carry = 0 ∧ ..digit = 0` [L302]

### B.33 GSTGraphV2CanonicalTransparentBridgeProbe.lean (PASS)
- `theorem canonicalWidth_eq_three_mul (s) (hs : 1 ≤ s) : ∃ r : Nat, canonicalWidth s = 3 * 3^r` [L15]

### B.34 GSTGraphV2CoupledUFlux.lean (PASS; deliberately does not import ErdosTernary2)
- `structure State where parentSeed, parentOffset, childCarry, childTail : Nat` [L19]
- `def childDigit (st) : Nat := st.childTail % 3` [L26]; `def parentDigit (A) (st) : Nat := (st.parentOffset + A * childDigit st) % 3` [L28]
- `def stepWith (nextCarry) (A) (st) : State := { parentSeed := nextCarry st.parentSeed (parentDigit A st), parentOffset := (st.parentOffset + A * childDigit st) / 3, childCarry := nextCarry st.childCarry (childDigit st), childTail := st.childTail / 3 }` [L31]
- `def jumpWith (charge : Nat → Int) (nextCarry) (C d : Nat) : Int := 3 * charge (nextCarry C d) - charge C - 24 * (d : Int)` [L39]; `parentJumpWith` [L44]; `childJumpWith` [L49]
- `def potentialWith (charge) (A) (st) : Int := charge st.parentSeed - (A : Int) * charge st.childCarry + 24 * (st.parentOffset : Int)` [L54]
- `theorem coupled_u_flux_step_exact (charge) (nextCarry) (A) (st) : parentJumpWith charge nextCarry A st - A * childJumpWith charge nextCarry st = 3 * potentialWith charge A (stepWith nextCarry A st) - potentialWith charge A st` [L66] (Equation III)
- `def orbitWith (nextCarry) (A) (initial) : Nat → State | 0 => initial | K+1 => stepWith nextCarry A (orbitWith nextCarry A initial K)` [L95]
- `theorem coupled_u_flux_telescope_exact (charge) (nextCarry) (A) (initial) (K) : Σ_{j<K} 3^j * (parentJump .. (orbit .. j) - A * childJump .. (orbit .. j)) = 3^K * potentialWith charge A (orbit .. K) - potentialWith charge A initial` [L102]
- `def gstStepCarryExact (C d) : Nat := (C + 4*d) / 3` [L128]; `def gstUChargeExact (C : Nat) : Int := if C = 0 then 5 else if C = 3 then 21 else 15` [L130]; `def gstUJumpExact (C d) : Int := jumpWith gstUChargeExact gstStepCarryExact C d` [L133]
- `theorem gst_u_jump_exact_table : gstUJumpExact 0 0 = 10 ∧ 0 1 = 16 ∧ 0 2 = -8 ∧ 1 0 = 0 ∧ 1 1 = 6 ∧ 1 2 = 0 ∧ 2 0 = 0 ∧ 2 1 = 6 ∧ 2 2 = 0 ∧ 3 0 = 24 ∧ 3 1 = 0 ∧ 3 2 = -6` [L136]
- `theorem gst_coupled_u_flux_step_exact (A) (st) : GST specialization of Equation III` [L151]
- `theorem mixed_world_scale_exact (K) : 6^K = 2^K * 3^K` [L160]

### B.35 GSTGraphV2CoupledUPhysicalBridge.lean (PASS)
- `structure PhysicalState where core : State; childResidue : Nat` [L14]
- `def PhysicalInvariant (A) (st) : Prop := st.core.parentSeed + 4 * st.core.parentOffset = st.childResidue + A * st.core.childCarry` [L20]
- `def reducedChargeWith (charge) (C) : Int := charge C - 6 * (C : Int)` [L25]
- `theorem potential_shared_rewrite (charge) (A) (st) (hInv : PhysicalInvariant A st) : potentialWith charge A st.core = reducedChargeWith charge st.core.parentSeed - A * reducedChargeWith charge st.core.childCarry + 6 * (st.childResidue : Int)` [L29]
- `def base4Digit (S i) : Nat := S / 4^i % 4` [L46]; `theorem base4_prefix_value (S N) : Σ_{i<N} 4^i * base4Digit S i = S % 4^N` [L49]
- `def horizontalFluxWith (charge) (S i) : Int := charge (base4Digit S i) - 4 * reducedChargeWith charge (base4Digit S (i+1))` [L62]
- `theorem horizontal_flux_telescope_raw (charge) (S N) : Σ_{i<N} 4^i * horizontalFluxWith charge S i = reducedChargeWith charge (base4Digit S 0) - 4^N * reducedChargeWith charge (base4Digit S N) + 6 * Σ_{i<N} 4^i * base4Digit S i` [L67]; `horizontal_flux_telescope` (last term 6 * (S % 4^N)) [L86]
- `theorem coupled_potential_is_horizontal_base4_flux (charge) (A N) (st) (hA : A = 4^N) (hInv) (hResidue : st.childResidue < A) (hParent : parentSeed < 4) (hChild : childCarry < 4) : potentialWith charge A st.core = Σ_{i<N} 4^i * horizontalFluxWith charge (parentSeed + 4 * parentOffset) i` [L109]
- `theorem gst_u_potential_is_horizontal_base4_flux` (GST specialization) [L151]

### B.36 GSTGraphV2DescentOntology.lean (PASS)
- `theorem graph_descent_vertical_exact (E t p) : (graph E t p).seven.descent = (graph E t p).seven.digit + 3 * (graph E t p).seven.nextDescent` [L28]
- `theorem graph_descent_horizontal_step_exact (E t p) : (graph E (t+1) p).seven.descent = (graph E t p).seven.carry + 4 * (graph E t p).seven.descent` [L39]
- `theorem graph_descent_horizontal_block_exact (E p start) : ∀ N, (graph E (start+N) p).seven.descent = carryWord E p start N + 4^N * (graph E start p).seven.descent` [L67]
- `theorem coupledInvariant_euclidean_decode (A) (st : CoupledState) (hA : 0 < A) (hInv : CoupledInvariant A st) : st.childCarry = (st.parentSeed + 4 * st.parentOffset) / A ∧ st.childResidue = (st.parentSeed + 4 * st.parentOffset) % A` [L86]
- `theorem coupledInvariant_sector_bounds (A) (st) (hInv) : A * st.childCarry ≤ st.parentSeed + 4 * st.parentOffset ∧ st.parentSeed + 4 * st.parentOffset < A * (st.childCarry + 1)` [L102]
- `theorem child_happy_extreme_sector (A) (st) (hInv) (hHappy : Happy st.childCarry (st.childTail % 3)) : (childTail % 3 = 2 ∧ childCarry = 0 ∧ parentSeed + 4 * parentOffset < A) ∨ (childTail % 3 = 2 ∧ childCarry = 3 ∧ 3 * A ≤ parentSeed + 4 * parentOffset ∧ parentSeed + 4 * parentOffset < 4 * A)` [L119]
- `theorem graphCoupledState_childTail_eq_left_descent (E N p) : (graphCoupledState E N p).childTail = (graph E 0 p).seven.descent` [L148]
- `theorem graphCoupledState_parentOffset_descent_exact (E N p) : (graph E N p).seven.descent = (graphCoupledState E N p).parentOffset + 4^N * (graph E 0 p).seven.descent` [L157]
- `theorem graphCoupledState_parentWord_eq_right_descent (E N p) : (graphCoupledState E N p).parentWord (4^N) = (graph E N p).seven.descent` [L167]
- `theorem graphCoupledState_childResidue_descent_exact (E N p) : (graph E (N+1) p).seven.descent = (graphCoupledState E N p).childResidue + 4^N * (graph E 1 p).seven.descent` [L177]
- `theorem graphCoupledState_euclidean_decode (E N p) : childCarry = (parentSeed + 4 * parentOffset) / 4^N ∧ childResidue = (parentSeed + 4 * parentOffset) % 4^N` [L186]

### B.37 GSTGraphV2FluxScratch.lean (PASS)
- `def gstCellMassV2S (C d) : Nat := C + 4*d` [L28]; `gstCellOutputV2S := (C + 4*d) % 3` [L30]; `gstCellNextCarryV2S := (C + 4*d) / 3` [L32]
- `theorem gst_cell_mass_conservationV2S (C d) : mass = output + 3 * nextCarry` [L35]
- `theorem gst_cell_survive_iff_massV2S (C d) (hC : C < 4) (hd : d < 3) : (d = 2 ∧ output = 2) ↔ (mass = 8 ∨ mass = 11)` [L43]
- `theorem gst_cell_create_iff_massV2S (C d) (hC) (hd) : (d ≠ 2 ∧ output = 2) ↔ (mass = 2 ∨ mass = 5)` [L54]
- `theorem gst_cell_destroy_iff_massV2S (C d) (hC) (hd) : (d = 2 ∧ output ≠ 2) ↔ (mass = 9 ∨ mass = 10)` [L65]
- `theorem gst_parent_cell_mass_from_sharedV2S (S D Z r) (hD : D < 4) (hr : r < 3) (hS : S = D + 4*Z) : gstCellMassV2S D ((Z+r)%3) = (S + 4*r) % 12` [L77]
- `theorem gst_parent_survive_iff_shared_mass_sectorV2S (S D Z r) (hD) (hr) (hS) : (((Z+r)%3 = 2) ∧ output = 2) ↔ ((S + 4*r) % 12 = 8 ∨ = 11)` [L100]
- `theorem gst_local_rotate_mass_mod11V2S (C d) (hC) (hd) : let y := gstLocalRotateS (C,d); gstCellMassV2S y.1 y.2 % 11 = (4 * gstCellMassV2S C d) % 11` [L120]
- `def GSTBig2MassSpeciesV2S (M : Nat) : Prop := M = 2 ∨ M = 6 ∨ M = 7 ∨ M = 8 ∨ M = 10 ∨ M = 11` [L133]
- `theorem gst_child_happy_has_big2_mass_speciesV2S (C) (hC : C = 0 ∨ C = 3) : GSTBig2MassSpeciesV2S (gstCellMassV2S C 2)` [L137]
- `theorem gst_big2_species_rotate_closedV2S (C d) (hC) (hd) (hbig) : the rotated cell stays in the BIG2 species` [L144]
- `theorem gst_big2_species_hits_survive_within_fourV2S (C d) (hC) (hd) (hbig) : among x0..x4 (five iterates of gstLocalRotateS) some one has mass 8 or 11` [L158]

### B.38 GSTGraphV2FourPowerCanonicalParentObstruction.lean (PASS)
- `theorem pure_power_right_edge_no_happy_to_parent_bad (s n) (hs : 1 ≤ s) (hNo : ¬ ∃ q : Nat, 1 ≤ q ∧ HappyCell (graph 1 (3^(s+1) * n + 3^s) q) ..) : ∀ j : Nat, ¬ SeedHappy 1 1 (canonicalParentTail s n) j` [L23]
- `theorem pure_power_right_edge_bad_forbids_origin_mod9_three_four (s n) (hs : 2 ≤ s) (hNo : same) : n % 9 ≠ 3 ∧ n % 9 ≠ 4` [L41]

### B.39 GSTGraphV2FourPowerForcingBridge.lean (PASS)
- `def FourPowerGraphForcing : Prop := ∀ K : Nat, 5 ≤ K → K ≠ 7 → ∃ p : Nat, 1 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p)` [L17]
- `theorem direct_existence_to_graph_forcing (hDirect : FourPowerDirectExistence) : FourPowerGraphForcing` [L24]
- `theorem graph_forcing_to_creation_master (hGraph : FourPowerGraphForcing) : FourPowerCreationMaster` [L32]
- `theorem creation_master_to_graph_forcing (hMaster : FourPowerCreationMaster) : FourPowerGraphForcing` [L48]
- `theorem graph_forcing_iff_creation_master : FourPowerGraphForcing ↔ FourPowerCreationMaster` [L61]

### B.40 GSTGraphV2FourPowerRelocation.lean (PASS)
- `def FourPowerHappyPropagation : Prop := ∀ K p : Nat, 8 ≤ K → 1 ≤ p → HappyCell (graph 1 K p) .. → ∃ q : Nat, 1 ≤ q ∧ HappyCell (graph 1 (K+1) q) ..` [L22]
- `theorem graph_happy_iff_consecutive_digit_two (E t p) : HappyCell (graph E t p) .. ↔ (graph E t p).seven.digit = 2 ∧ (graph E (t+1) p).seven.digit = 2` [L31]
- `theorem four_power_happy_iff_consecutive_digit_two (K p) : GSTCanonicalTailStateIso.HappyCell (carry4 (4^K) p) (digit3 (4^K) p) ↔ digit3 (4^K) p = 2 ∧ digit3 (4^(K+1)) p = 2` [L77]
- `def FourPowerCanonicalHappyTarget : Prop := ∀ K, 5 ≤ K → K ≠ 7 → ∃ p, 1 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p)` [L96]
- `def FourPowerDigitOverlap : Prop := ∀ K, 5 ≤ K → K ≠ 7 → ∃ p, 1 ≤ p ∧ digit3 (4^K) p = 2 ∧ digit3 (4^(K+1)) p = 2` [L104]
- `theorem four_power_canonical_target_iff_digit_overlap : FourPowerCanonicalHappyTarget ↔ FourPowerDigitOverlap` [L111]
- `theorem four_power_digit_overlap_base_5` (row 2) [L122]; `_base_6` (row 2) [L131]; `_base_8` (row 4) [L140]
- `theorem four_power_exponent_trit_lift (p m a) (ha : a < 3) : digit3 (4^(m + a*3^p)) (p+1) = (digit3 (4^m) (p+1) + a) % 3` [L151]
- `def fourPowerSupportCutoff (K) : Nat := 4^(K+2) + 1` [L162]
- `theorem four_power_support_cutoff_pow_lt (K) : 4^((K+1)+1) < 3^(fourPowerSupportCutoff K)` [L175]; `four_power_digit_zero_at_support_cutoff (K) : digit3 (4^(K+1)) (fourPowerSupportCutoff K) = 0` [L185]; `four_power_graph_neutral_at_support_cutoff (K) : (graph 1 (K+1) (fourPowerSupportCutoff K)) carry = 0 ∧ digit = 0` [L198]
- `theorem latent_vertical_future_packet (K p) (hNext : (graph 1 (K+1) (p+1)).seven.carry = 3) : C 0 = 3 ∧ (∀ r, C r < 4) ∧ (∀ r, d r < 3) ∧ (∀ r, nextCarry (C r) (d r) = C (r+1))` [L211]
- `theorem future_bad_of_no_relocated_happy (K p) (hNoRelocated : ¬ ∃ q, 1 ≤ q ∧ HappyCell (graph 1 (K+1) q) ..) : ∀ r, ¬ HappyCell (graph 1 (K+1) (p+1+r)) ..` [L238]

### B.41 GSTGraphV2FourPowerRelocationClosure.lean (FAIL — line 24:62: error: Type mismatch)
- `theorem four_power_happy_propagates : FourPowerHappyPropagation` [L20] — FAILS at L24
- `theorem four_power_happy_base_5` [L30]; `_base_6` [L42]; `_base_8` [L54]
- `theorem four_power_happy_all_from_eight (K) (hK : 8 ≤ K) : ∃ p, 1 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p)` [L69] (same failing call at L76)
- `theorem four_power_graph_forcing : FourPowerGraphForcing` [L83]; `theorem four_power_creation_master : FourPowerCreationMaster` [L96]
- FAIL (L24, col 62 = the `(by omega)` argument): `GSTInfiniteFourPowerNavigation.four_power_happy_ge_three` has signature `(hClimb : four_power_happy_climb) (k : Nat) (hk : 8 ≤ k)` (GSTInfiniteFourPowerNavigation.lean L148), but the file feeds `K+1` into the climb slot. One-line repair plausible: NO without weakening — the five theorems are stated unconditionally and can only hold under the open climb hypothesis; a correct version must add `(hClimb : four_power_happy_climb)` to each statement (as B.1 does).

### B.42 GSTGraphV2FourPowerResidueObstruction.lean (PASS; digit3 = GSTCanonicalSevenAxisBridge.digit3)
- `theorem digit3_eq_of_mod_next (R S p) (hmod) : digit3 R p = digit3 S p` [L14]; `pow4_digit_period (p K u) : digit3 (4^(K + 3^p*u)) p = digit3 (4^K) p` [L44]
- `theorem row_two_overlap_of_mod9_five_or_six (L) (hres) : digit3 (4^L) 2 = 2 ∧ digit3 (4^(L+1)) 2 = 2` [L54]; `row_two_overlap_iff_mod9_five_or_six (L)` [L93]
- `theorem no_common_two_forbids_mod9_five_six (K) (hNo) : K % 9 ≠ 5 ∧ K % 9 ≠ 6` [L131]
- `theorem no_relocated_happy_forbids_mod9_five_six (K) (hNo : ¬ ∃ q, 1 ≤ q ∧ HappyCell (graph 1 (K+1) q) ..) : (K+1) % 9 ≠ 5 ∧ (K+1) % 9 ≠ 6` [L148]

### B.43 GSTGraphV2HandwrittenAnchoredCocycle.lean (PASS)
- `def graphUPotential (E start N p) : Int := gstUChargeExact (graph E (start+N) p).seven.carry - 4^N * gstUChargeExact (graph E start p).seven.carry + 24 * (carryWord E p start N : Int)` [L30]
- `theorem carryWord_append_exact (E p start P) : ∀ N, carryWord E p start (P+N) = 4^N * carryWord E p start P + carryWord E p (start+P) N` [L36]
- `theorem graph_u_potential_cocycle_exact (E start P N p) : graphUPotential E start (P+N) p = graphUPotential E (start+P) N p + 4^N * graphUPotential E start P p` [L50]
- `theorem graph_u_equationIII_shifted_exact (E start N p) : gstUJumpExact (right cell) - 4^N * gstUJumpExact (left cell) = 3 * graphUPotential E start N (p+1) - graphUPotential E start N p` [L65]
- `theorem graph_u_equationIII_shifted_telescope (E start N p K) : Σ_{j<K} 3^j * (jump right − 4^N jump left) = 3^K * graphUPotential E start N (p+K) - graphUPotential E start N p` [L102]
- `theorem happy_iff_gst_u_jump_negative (C d) (hC : C < 4) (hd : d < 3) : HappyCell C d ↔ gstUJumpExact C d < 0` [L127]
- `theorem gst_u_jump_nonnegative_of_not_happy (C d) (hC) (hd) (hbad : ¬ HappyCell C d) : 0 ≤ gstUJumpExact C d` [L138]
- `theorem graph_u_derivative_positive_of_child_happy_right_bad (E start N p) (hChild : HappyCell (graph E start p) ..) (hRight : ¬ HappyCell (graph E (start+N) p) ..) : 0 < 3 * graphUPotential E start N (p+1) - graphUPotential E start N p` [L148]
- `theorem graph_u_jump_cocycle_exact (E start P N p) : jump(start+P+N) − 4^(P+N) jump(start) = [jump(start+P+N) − 4^N jump(start+P)] + 4^N [jump(start+P) − 4^P jump(start)]` [L173]
- `theorem canonical_u_recoordinate_exact (s n q x p) : carry, digit, eventCode, uCharge of (graph (canonicalEnergy s n) x p) equal those of (graph (uTailEnergy (s+1) n (q+1)) (uPhaseShift (s+1) n (q+1) + x) p)` [L205]
- `theorem handwritten_u_anchored_cocycle_exact (s n q) (hs : 1 ≤ s) : (graph T 0 p) neutral ∧ child/right cells equal (graph T P p), (graph T (P+N) p) ∧ graphUPotential T 0 (P+N) p = graphUPotential T P N p + 4^N * graphUPotential T 0 P p (T = uTailEnergy (s+1) n (q+1), P = uPhaseShift (s+1) n (q+1), N = canonicalWidth s, p = s+2+q)` [L223]

### B.44 GSTGraphV2HandwrittenExponentialCascade.lean (PASS)
- `def originPrefix (n K) := n % 3^K` [L28]; `originSuffix (n K) := n / 3^K` [L30]; `uPhaseShift (t n K) := 3^t * originPrefix n K` [L32]; `uTailExponent (t n K) := 3^(t+K) * originSuffix n K` [L34]; `uTailEnergy (t n K) := 4^(uTailExponent t n K)` [L36]
- `theorem origin_block_split_exact (n K) : n = originPrefix n K + 3^K * originSuffix n K` [L39]; `u_exponent_block_split_exact (t n K) : 3^t * n = uPhaseShift t n K + uTailExponent t n K` [L46]
- `theorem perfect_power_u_block_exact (t n K) : 4^(3^t * n) = 4^(uPhaseShift t n K) * uTailEnergy t n K` [L62]; `u_absolute_energy_exact (t n K x) : 4^x * 4^(3^t * n) = 4^(uPhaseShift t n K + x) * uTailEnergy t n K` [L69]
- `theorem graph_u_block_observables_exact (t n K x p) : all ten observables of (graph (4^(3^t*n)) x p) equal those of (graph (uTailEnergy t n K) (uPhaseShift t n K + x) p)` [L82]; `graph_u_block_horizontal_axes_exact` [L109]
- `def navigationNullspace (R p) : Nat := (4 * (R % 3^p)) % 3^p` [L120]
- `theorem graph_navigation_nullspace_flux_exact (E x p) : 4 * ((4^x * E) % 3^p) = navigationNullspace (4^x * E) p + 3^p * (graph E x p).seven.carry` [L125] (Equation I)
- `theorem handwritten_exponential_navigation_flux_exact (t n K x p)` [L141]
- `theorem nat_lt_three_pow_succ : ∀ n, n < 3^(n+1)` [L155]; `originSuffix_eventually_zero (n) : originSuffix n (n+1) = 0` [L164]; `uTailEnergy_eventually_one (t n) : uTailEnergy t n (n+1) = 1` [L171]

### B.45 GSTGraphV2HandwrittenExponentialLTE.lean (PASS)
- `def lteCoeff` (same recursion as B.7) [L24]; `pow4_three_power_lte_exact` [L31]; `lteCoeff_mod3_one` [L60]; `pow4_scaled_mod_next (r u) : 4^(3^r * u) % 3^(r+1) = 1` [L74]; `pow4_scaled_mod_current (r u) (hr : 1 ≤ r) : 4^(3^r * u) % 3^r = 1` [L88]
- `theorem pow4_scaled_cut_carry_zero (r u) (hr : 2 ≤ r) : carry4 (4^(3^r * u)) r = 0` [L106]; `pow4_scaled_cut_digit_zero (r u) (hr) : digit3 (4^(3^r * u)) r = 0` [L119]
- `theorem uTailEnergy_cut_neutral (t n K) (hcut : 2 ≤ t+K) : (graph (uTailEnergy t n K) 0 (t+K)) carry = 0 ∧ digit = 0 ∧ space = .null` [L146]; `canonical_child_u_cut_neutral (s n q) (hs : 1 ≤ s)` at row s+2+q with depth q+1 [L166]

### B.46 GSTGraphV2HandwrittenOmegaUBlock.lean (PASS)
- `def originTrit (n) := n % 3` [L23]; `originTail (n) := n / 3` [L25]; `theorem origin_split_exact (n) : n = originTrit n + 3 * originTail n` [L28]
- `theorem perfect_power_u_mul_div_exact (t n) : 4^(3^t * n) = 4^(3^t * originTrit n) * 4^(3^(t+1) * originTail n)` [L37]
- `def residualEnergy (s k m) := 4^(3^(s+k) * m)` [L54]; `residualWidth (s) := 3^s` [L58]; `residualChildExponent (s k m) := 3^(s+k) * m` [L61]; `residualParentExponent (s k m) := 3^s * (1 + 3^k * m)` [L64]
- `theorem residual_energy_u_mul_div_exact (s k m)` [L68]; `residual_parent_energy_exact (s k m) : 4^(residualWidth s) * residualEnergy s k m = 4^(residualParentExponent s k m)` [L76]; `residual_parent_u_mul_div_exact (s k m)` [L88]
- `theorem residual_parent_observables_exact (s k m p) : seven observables of (graph (residualEnergy s k m) (residualWidth s) p) equal those of (graph 1 (residualParentExponent s k m) p)` [L107]
- `theorem residual_parent_happy_iff (s k m p)` [L135]

### B.47 GSTGraphV2InfiniteBigNDichotomyScratch.lean (PASS; namespace GSTInfiniteV2)
- `structure GSTInfiniteBridgePathS (a d : Nat → Nat) : Prop where bit_lt_two; digit_lt_three; bridge_step : ∀ j, gstBinaryBridgeOutputS (a j) (d j) = d (j+1)` [L17]
- `def GSTFirstBig1AtS (d) (N) : Prop := d N = 1 ∧ ∀ j, j < N → d j ≠ 1` [L22]
- `theorem gst_infinite_bridge_to_big1_clearS` [L25]; `gst_infinite_bigN_or_notBig1S (d) : (∃ N, d N = 1) ∨ (∀ j, d j ≠ 1)` [L33]; `gst_exists_first_big1S (d) (hex)` [L42]
- `theorem gst_before_first_big1_all_big2S (a d) (hpath) (h0 : d 0 ≠ 0) (N) (hN : 1 ≤ N) (hfirst : GSTFirstBig1AtS d N) : ∀ j, j < N → d j = 2` [L55]
- `theorem gst_before_first_big1_edges_surviveS (same) : ∀ j, j+1 < N → a j = 1 ∧ d j = 2 ∧ mass = 5 ∧ event = 8` [L82]
- `theorem gst_first_big1_boundary_is_destroyS (same) : let j := N-1; a j = 0 ∧ d j = 2 ∧ mass = 4 ∧ event = 5` [L105]
- `theorem gst_first_big1_survive_prefix_codeS (same) : gstBig1ProjectedPathCodeS a d (N-1) = 6^(N-1) - 1` [L134]; `gst_first_big1_exact_bigN_codeS (same) : gstBig1ProjectedPathCodeS a d N = 5 * 6^(N-1) - 1` [L161]
- `theorem gst_infinite_two_case_controlS (a d) (hpath) (h0) : (∃ N, GSTFirstBig1AtS d N) ∨ GSTBig1ClearInfinitePathS a d` [L182]
- `theorem gst_infinite_two_case_quantitativeS (a d) (hpath) (h0) : (∃ N, GSTFirstBig1AtS d N ∧ (1 ≤ N → code N = 5 * 6^(N-1) - 1)) ∨ (GSTBig1ClearInfinitePathS a d ∧ ∀ K, code K = 6^K - 1)` [L192]

### B.48 GSTGraphV2InfiniteControl.lean (PASS)
- `structure InfiniteCell where seven : GSTCanonicalSevenAxisBridge.Vertex; eventCode : Nat; uCharge : Int; mixedCharge : Int; crossingCharge : Int; survive : Int` [L29]
- `def cell (E t p) : InfiniteCell` [L39]; `def graph (E : Nat) : Nat → Nat → InfiniteCell := fun t p => cell E t p` [L51]
- `theorem graph_cell_exact (E t p) : outDigit (carry) (digit) = (graph E (t+1) p).seven.digit ∧ nextCarry (carry) (digit) = (graph E t (p+1)).seven.carry` [L55]
- `theorem graph_carry_lt_four (E t p) : carry < 4` [L64]; `graph_digit_lt_three (E t p) : digit < 3` [L70]
- `theorem graph_happy_iff_event_eight (E t p) : HappyCell .. ↔ (graph E t p).eventCode = 8` [L76]; `graph_happy_iff_crossing_positive (E t p) : HappyCell .. ↔ 0 < (graph E t p).crossingCharge` [L83]
- `theorem graph_event_balance_exact (E t p) : eventCode + 9 * nextCarry .. = 13 * digit + 3 * carry` [L92]
- `theorem graph_cross_rectangle_exact (E N K) : Σ_{p<K} 3^p * reverseCrossCode (row p) N = Σ_{p<K} 3^p * (digitPotential (graph E N p) − 4^N * digitPotential (graph E 0 p) + 84 * reverseSurviveCode .. N) + reverseCarryCode (row 0) N − 3^K * reverseCarryCode (row K) N` [L104]
- `def seededCarry (seed tail q) : Nat := (seed + 4 * (tail % 3^q)) / 3^q` [L136]
- `theorem prefix_slice_quotient_exact (b P tail q) (hP : P < 3^b) : (P + 3^b * tail) / 3^(b+q) = tail / 3^q` [L141]; `prefix_slice_digit_exact : digit3 (P + 3^b * tail) (b+q) = digit3 tail q` [L150]
- `theorem prefix_slice_carry_exact (b P tail q) (hP) : carry4 (P + 3^b * tail) (b+q) = seededCarry ((4 * P) / 3^b) tail q` [L181]; `prefix_slice_seed_zero (hseed : 4 * P < 3^b) : .. = seededCarry 0 tail q` [L198]; `prefix_slice_seed_one (hlo : 3^b ≤ 4 * P) (hhi : 4 * P < 2 * 3^b) : .. = seededCarry 1 tail q` [L209]
- `theorem graph_prefix_slice_exact (E t b P tail q) (hE : 4^t * E = P + 3^b * tail) (hP) : (graph E t (b+q)).seven.digit = digit3 tail q ∧ ..carry = seededCarry ((4 * P) / 3^b) tail q` [L227]
- `theorem graph_prefix_slice_happy_iff (E t b P tail q) (hE) (hP) : HappyCell (graph E t (b+q)) .. ↔ digit3 tail q = 2 ∧ (seededCarry ((4 * P) / 3^b) tail q = 0 ∨ = 3)` [L246]

### B.49 GSTGraphV2InfiniteControlScratch.lean (PASS; namespace GSTInfiniteV2)
- `def gstDigitS (R p) := R / 3^p % 3` [L30]; `gstCarryS (R p) := (4 * (R % 3^p)) / 3^p` [L32]; `gstStepCarryS (C d) := (C + 4*d) / 3` [L34]; `gstAffineCarryS (D X p) := (D + 4 * (X % 3^p)) / 3^p` [L36]
- `theorem gstCarryS_forward_exact_all (R p)` [L40]; `gstAffineCarryS_forward_exact_all (D X p)` [L55]; `gstAffineCarryS_lt_four (D X p) (hD : D < 4) : gstAffineCarryS D X p < 4` [L72]
- `inductive GSTSpaceV2S | null | altMinus | gstPlus` [L86]; `def gstSpaceV2S (C)` [L92]; `structure GSTSevenAxisVertexV2S` (x, xNext, carry, space, digit, boundary, descent, nextDescent) [L95]; `gstSevenAxisVertexV2S (R N p)` [L106]; `gstGraphV2InfiniteOrbitS (R N)` [L117]; `gst_graph_v2_infinite_orbit_stepS` [L120]
- `def gstBinaryBridgeOutputS (a d) := (a + 2*d) % 3` [L131]; `gstBinaryBridgeNextCarryS := (a + 2*d) / 3` [L133]; `gstBinaryBridgeMassS := a + 2*d` [L135]; `gstBinaryBridgeEventS := d + 3 * gstBinaryBridgeOutputS a d` [L137]
- `theorem gst_binary_bridge_event_seven_balanceS (a d) : event + 9 * nextCarry = 7*d + 3*a` [L142]; `gst_binary_bridge_event_ne_sixS (a d) (ha : a < 2) (hd : d < 3) : event ≠ 6` [L153]; `gst_handwritten_event_pole_six_avoided_infiniteS` [L163]
- `structure GSTBig1ClearInfinitePathS (a d) : Prop where bit_lt_two; digit_lt_three; information_ne_big1 : ∀ j, d j ≠ 1; bridge_step` [L173]
- `theorem gst_big1_clear_nonzero_bridge_forces_surviveS (a d) (ha) (hd) (hd0 : d ≠ 0) (hd1 : d ≠ 1) (hout1 : output ≠ 1) : a = 1 ∧ d = 2 ∧ output = 2 ∧ mass = 5 ∧ event = 8` [L180]
- `theorem gst_big1_clear_infinite_nonzero_forces_all_big2S (a d) (h) (h0) : ∀ j, d j = 2` [L195]; `gst_big1_clear_infinite_edges_are_surviveS` [L219]; `gst_big1_clear_infinite_every_window_chord35S : ∀ j, mass j + 6 * mass (j+1) = 35` [L241]
- `def gstBig1ProjectedPathCodeS (a d K) := Σ_{j<K} gstBinaryBridgeMassS (a j) (d j) * 6^j` [L253]; `theorem gst_big1_clear_infinite_all_six_prefixes_maximalS (a d) (h) (h0) : ∀ K, code K = 6^K - 1` [L260]
- `def gstOmegaNaturalTransferS (t T i) := 3^(t+1+i) * gstDigitS T i` [L278]; `theorem gst_omega_natural_transfer_prefixS (t T K) : Σ_{i<K} gstOmegaNaturalTransferS t T i = 3^(t+1) * (T % 3^K)` [L282]; `gst_self_lt_three_pow_succS` [L302]
- `def GSTControlledInfiniteSumS (f) (total) : Prop := ∃ K0, ∀ K, K0 ≤ K → Σ_{j<K} f j = total` [L314]; `theorem gst_omega_natural_transfer_infinite_controlS (t N) : GSTControlledInfiniteSumS (gstOmegaNaturalTransferS t N) (3^(t+1) * N)` [L318]
- `def gstOmegaPressureEnergyS (t N) := 1 + 3^(t+1) * N` [L332]; `theorem gst_handwritten_bigN_infinite_energy_controlS (t N)` [L334]
- `def gstOriginRemainingUS (t n) := 4^(3^t * n)` [L343]; `gstOriginConsumedPrefixUS (t n K) := 4^(3^t * (n % 3^K))` [L345]; `theorem gst_origin_prefix_remaining_U_conservationS (t n K) : consumed * remaining (t+K) (n / 3^K) = gstOriginRemainingUS t n` [L350]
- `def GSTOriginInfiniteMulDivControlS (t n) : Prop := ∀ K, consumed * remaining = original` [L373]; `theorem gst_origin_infinite_mul_div_controlS (t n)` [L379]
- `structure GSTOriginInfinityStateS` [L384]; `gstOriginInfinityStateS (t n K)` [L391]; `theorem gst_origin_infinity_state_energy_invariantS (t n K) : consumedU * remainingU = gstOriginRemainingUS t n` [L397]
- `def GSTHappyPairS (C d) : Prop := d = 2 ∧ (C = 0 ∨ C = 3)` [L406]; `def GSTBadPairS (C d) : Prop := ¬ GSTHappyPairS C d` [L408]; `def gstHandwrittenUChargeS (C) : Nat := if C = 0 then 5 else if C = 3 then 21 else 15` [L410]
- `theorem gst_bad_pair_iff_u_potential_nondecreaseS (C d) (hC : C < 4) (hd : d < 3) : GSTBadPairS C d ↔ 24*d + gstHandwrittenUChargeS C ≤ 3 * gstHandwrittenUChargeS (gstStepCarryS C d)` [L413]
- `theorem gst_prefix_residue_succ_exactS (X K)` [L426]
- `theorem gst_bad_prefix_u_potential_boundS (D X K) (hD : D < 4) (hbad : ∀ j < K, GSTBadPairS (gstAffineCarryS D X j) (gstDigitS X j)) : 24*(X % 3^K) + gstHandwrittenUChargeS D ≤ 3^K * gstHandwrittenUChargeS (gstAffineCarryS D X K)` [L433]
- `theorem gst_v2_infinite_bad_u_control_all_scalesS (D X) (hD) (hbad : ∀ j, bad pair) : ∀ K, 24*(X % 3^K) + gstHandwrittenUChargeS D ≤ 3^K * gstHandwrittenUChargeS (gstAffineCarryS D X K)` [L474]
- `def gstMicroHighBitS, gstMicroLowBitS, gstFirstMicroMassS, gstFirstMicroOutputS, gstSecondMicroMassS, gstHandwrittenXCoordS, gstHandwrittenZOrientS` [L486–501]; `gstHandwrittenUJumpS (C d) : Int := 3 * charge (step) - charge C - 24*d` [L503]
- `theorem gst_handwritten_x_eq_six_iff_big2_orientationS (C d) (hC) (hd) : gstHandwrittenXCoordS C d = 6 ↔ (C = 0 ∧ d = 1) ∨ (C = 0 ∧ d = 2)` [L507]
- `theorem gst_handwritten_x6_negative_iff_exposedS (C d) (hC) (hd) (hx : xcoord = 6) : gstHandwrittenUJumpS C d < 0 ↔ (C = 0 ∧ d = 2)` [L517]; `gst_handwritten_x6_infinite_orientation_controlS (C d : Nat → Nat)` [L525]
- `inductive GSTInformationRegimeS | bigN (t N : Nat) | notBig1 (a d : Nat → Nat) (path : GSTBig1ClearInfinitePathS a d) (nonzero : d 0 ≠ 0)` [L539]; `def GSTInformationRegimeControlledS` [L545]
- `theorem gst_handwritten_two_regime_infinite_controlS (r : GSTInformationRegimeS) : GSTInformationRegimeControlledS r` [L559]

### B.50 GSTGraphV2InfiniteControlSmoke.lean (PASS) — 0 declarations; 11 `#check` and 6 `#print axioms` lines on file B.48.

## C. SHARED VOCABULARY introduced by these files (exact definitions)

Four-power direct stack (namespaces GSTFourPower*):
- `digit3 (R p) := R / 3^p % 3` [DirectResidue]; `lteCoeff 0 = 1, lteCoeff (r+1) = c + 3^(r+1) c^2 + 3^(2r+1) c^3` [DirectResidue; identical recursion in HandwrittenExponentialLTE; GhostRay proves `GSTTowerFire.c = GSTCanonicalTailLTE.lteCoeff`].
- `CommonTwo K := ∃ p, 1 ≤ p ∧ digit3 (4^K) p = 2 ∧ digit3 (4^(K+1)) p = 2` and `FourPowerDirectExistence := ∀ K, 5 ≤ K → K ≠ 7 → CommonTwo K` (defined outside the batch in GSTFourPowerDirectExistence.lean; used throughout).
- `HappyCell C d := d = 2 ∧ (C = 0 ∨ C = 3)` (GSTCanonicalTailStateIso / GSTU2DEventTransport; GSTV2.Happy and GSTHappyPairS are the same predicate); `carry4 R p := (4 * (R % 3^p)) / 3^p`.
- `DirectBadDossier K` [B.1]; `CommonTwoGeThree K := ∃ p, 3 ≤ p ∧ digit3 (4^K) p = 2 ∧ digit3 (4^(K+1)) p = 2` [HappyProvider]; `PrefixHitGeThree K` [HappyProvider]; the four provider gates [Pipeline]; `HappyGeThreeProvider` [TransplantProbe]; `FourPowerHappyGeThreeFromMonolith` [HappyProvider].
- `CreationCertificate R := ∃ p, 1 ≤ p ∧ R / 3^p % 3 = 2 ∧ ((4 * (R % 3^p)) / 3^p % 3 = 0 ∨ ((4 * (R % 3^p)) / 3^p % 3 = 1 ∧ R / 3^(p+1) % 3 = 2))`; `FourPowerCreationMaster := ∀ K, 5 ≤ K → K ≠ 7 → CreationCertificate (4^K)` [OntologicalAdapter].
- `exponentPrefix K p := K % 3^p`; `exponentTrit K p := K / 3^p % 3` [ExponentTritObstruction]; killing trit `2 - digit3 (4^(exponentPrefix K p)) (p+1)`.
- `No22Ternary X := ∀ j, ¬ (digit3 X j = 2 ∧ digit3 X (j+1) = 2)` [No22Magnitude].
- `scaleOrbit m 0 = 0, scaleOrbit m (q+1) = 4^(3^m) * scaleOrbit m q + lteCoeff m` [MultiscaleRenormalization]; `ThirdWaveNoCommonDescent`, `MultiscaleBranchBadDescent` [Bridge].
- `prefixBand K p := 4 * (4^K % 3^p) < 3^p ∨ 3 * 3^p ≤ 4 * (4^K % 3^p)`; `thirdWaveRow K p := digit3 (4^K) p = 2 ∧ prefixBand K p`; `thirdWave K := ∃ p, 1 ≤ p ∧ thirdWaveRow K p` [ThirdWave].
- `RowFourClass r := r ∈ {8, 20, 41, 42, 51, 52, 53, 54, 55, 56, 57, 58, 66, 76}` [Residue81].
- `GhostRay u := ∀ k, 3 ≤ k → 3^(k-1) ≤ (GSTTowerFire.c (k-1) * u) % 3^k ∧ (GSTTowerFire.c (k-1) * u) % 3^k < 2 * 3^(k-1)` [GhostRay].

Graph V2 (namespaces GSTGraphV2* and GSTInfiniteV2):
- `graph E t p := cell E t p` with `cell E t p := { seven := vertex E t p, eventCode := event v.carry v.digit, uCharge := gstUChargeExact v.carry, mixedCharge, crossingCharge, survive }` [InfiniteControl]; `.seven.{carry, digit, space, descent, nextDescent}`; descent = `4^t * E / 3^p`.
- `seededCarry seed tail q := (seed + 4 * (tail % 3^q)) / 3^q` [InfiniteControl]; `SeedHappy D k x q := HappyCell (seededCarry D k x q) (seededDigit x q)` (GSTGraphV2SeededPrefix, outside batch); `GSTV2.affineCarry D X k := (D + 4 * (X % 3^k)) / 3^k`; `naturalCarry Y k := (4 * (Y % 3^k)) / 3^k`; `SeededBadTrace D X := ∀ k, ¬ Happy (affineCarry D X k) (digit X k)`.
- `CoupledState` (parentSeed, parentOffset, childResidue, childCarry, childTail) and `CoupledInvariant A st := parentSeed + 4 * parentOffset = childResidue + A * childCarry ∧ childResidue < A` [GSTInfiniteCollision]; `graphCoupledState E N p := { parentSeed := (graph E N p).seven.carry, parentOffset := carryWord E p 0 N, childResidue := carryWord E p 1 N, childCarry := (graph E 0 p).seven.carry, childTail := (graph E 0 p).seven.descent }`; `carryWord E p start 0 = 0, carryWord (N+1) = 4 * carryWord N + carry (start+N)`; `coupledOrbit A initial`; `canonicalController s n := graphCoupledState (canonicalEnergy s n) (canonicalWidth s) (s+2)` [CanonicalInfiniteCycle].
- `canonicalEnergy s n := 4^(3^(s+1) * n)`, `canonicalWidth s := 3^s` (GSTGraphV2PerfectPowerBlockProbe); `canonicalTail s b := 4^(3^s * b) / 3^(s+1)` (so `4^(3^s b) = 1 + 3^(s+1) * canonicalTail s b`); `unitTail s := canonicalTail s 1 = lteCoeff s`; `prefixOffset s := unitTail s / 3` (GSTPrefixOneSeedCore).
- `canonicalChildTail s n := canonicalTail (s+1) n`; `canonicalParentTail s n := prefixOffset s + 4^(3^s) * canonicalChildTail s n`; `canonicalCutOffset r n K := canonicalTail r (n % 3^K) / 3^K` [CanonicalEscape]; `phaseOffset r a := canonicalTail r a / 3` [CanonicalRenormalization].
- `originTrit n := n % 3`, `originTail n := n / 3` [OmegaUBlock]; `originPrefix n K := n % 3^K`, `originSuffix n K := n / 3^K`, `uPhaseShift t n K := 3^t * originPrefix n K`, `uTailExponent t n K := 3^(t+K) * originSuffix n K`, `uTailEnergy t n K := 4^(uTailExponent t n K)` [Cascade]; `nWaveShift s n K := uPhaseShift (s+1) n K`, `nWaveEnergy s n K := uTailEnergy (s+1) n K` [NWave].
- U-flux: `State`, `stepWith`, `jumpWith charge nextCarry C d := 3 * charge (nextCarry C d) - charge C - 24 * d`, `potentialWith charge A st := charge parentSeed - A * charge childCarry + 24 * parentOffset`, `gstStepCarryS C d := (C + 4*d) / 3`, `gstUChargeExact C := if C = 0 then 5 else if C = 3 then 21 else 15`, `gstUJumpExact C d := jumpWith gstUChargeExact gstStepCarryExact C d` [CoupledUFlux]; `graphUPotential E start N p := gstUChargeExact (graph E (start+N) p).carry - 4^N * gstUChargeExact (graph E start p).carry + 24 * carryWord E p start N` [AnchoredCocycle]; `PhysicalInvariant A st := parentSeed + 4 * parentOffset = childResidue + A * childCarry`, `base4Digit S i := S / 4^i % 4` [PhysicalBridge].
- Cell flux: `gstCellMassV2S C d := C + 4*d`; SURVIVE masses {8, 11}, CREATE {2, 5}, DESTROY {9, 10}; `GSTBig2MassSpeciesV2S M := M ∈ {2, 6, 7, 8, 10, 11}` [FluxScratch].
- Scratch arithmetic: `gstDigitS`, `gstCarryS`, `gstStepCarryS`, `gstAffineCarryS` [= affineCarry]; binary bridge `output := (a + 2d) % 3`, `mass := a + 2d`, `event := d + 3 * output`; `GSTBig1ClearInfinitePathS`, `GSTFirstBig1AtS`, `gstBig1ProjectedPathCodeS a d K := Σ_{j<K} mass j * 6^j`; `gstOmegaNaturalTransferS t T i := 3^(t+1+i) * gstDigitS T i`; `GSTControlledInfiniteSumS f total := ∃ K0, ∀ K ≥ K0, Σ_{j<K} f j = total`; `gstOriginConsumedPrefixUS t n K := 4^(3^t * (n % 3^K))`, `gstOriginRemainingUS t n := 4^(3^t * n)`; `GSTHappyPairS`, `GSTBadPairS`, `gstHandwrittenUChargeS` (= gstUChargeExact), `gstHandwrittenXCoordS`, `GSTInformationRegimeS` [InfiniteControlScratch].
- Targets: `FourPowerHappyPropagation`, `FourPowerCanonicalHappyTarget`, `FourPowerDigitOverlap`, `fourPowerSupportCutoff K := 4^(K+2) + 1` [Relocation]; `FourPowerGraphForcing` [ForcingBridge].

## D. THE OPEN HYPOTHESES (exact text of every unproved assumption these files take as input)

D1. The happy-climb hypothesis (every form):
- `hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb` — B.1 `fourPowerDirectExistence_closed`, `creation_certificate_inline_direct`, `fourPowerCreationMaster_direct`. Its definition (GSTInfiniteFourPowerNavigation.lean L141): `four_power_happy_climb : Prop := ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p)`.
- `(happy_ge_three : ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ GSTCanonicalTailStateIso.HappyCell (GSTCanonicalTailStateIso.carry4 (4^K) p) (GSTCanonicalTailStateIso.digit3 (4^K) p))` — B.2.
- `HappyGeThreeProvider : Prop := ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p)` — B.10 (abbrev); identical propositions `FourPowerHappyGeThreeProvider` [B.3 L43] and `FourPowerHappyGeThreeFromMonolith` [B.13 L203].
- B.41 `four_power_happy_propagates`, `four_power_happy_all_from_eight`, `four_power_graph_forcing`, `four_power_creation_master` are stated WITHOUT the hypothesis but need it (FAIL L24:62).
D2. Row-≥3 common-two provider: `(hProvider : FourPowerCommonTwoGeThreeProvider)` = `∀ K : Nat, 8 ≤ K → GSTFourPowerHappyProvider.CommonTwoGeThree K` [B.3 L53; B.13 L180].
D3. Prefix-hit provider: `(hProvider : ∀ K : Nat, 8 ≤ K → PrefixHitGeThree K)` [B.13 L192].
D4. Chat-2 closures: `(hClosed : FourPowerDirectNoCounterexampleClosure)` = `∀ K : Nat, 5 ≤ K → K ≠ 7 → ¬¬ CommonTwo K`; `(hNoBad : FourPowerDirectNoBadAffineChannelOne)` = `∀ K : Nat, 5 ≤ K → K ≠ 7 → ¬ BadChannel 1 (affineOrbit K)` [B.3].
D5. Descent hypothesis: `(hDesc : ThirdWaveNoCommonDescent)` = `(∀ q, ¬ CommonTwo (3*q) → ¬ CommonTwo q) ∧ (∀ q, ¬ CommonTwo (3*q+1) → ¬ CommonTwo q) ∧ (∀ q, ¬ CommonTwo (3*q+2) → ¬ CommonTwo q)` [B.18 L97 → B.19 L67].
D6. Direct existence / master / forcing as inputs: `(hDirect : FourPowerDirectExistence)` [B.5, B.17, B.39, B.40]; `(hMaster : FourPowerCreationMaster)` [B.16, B.39]; `(hGraph : FourPowerGraphForcing)` [B.39].
D7. The bad-parent / happy-child pair (escape seam): `(hChild : SeedHappy 0 0 (canonicalChildTail s n) q)` together with `(hRightBad : ∀ j, ¬ SeedHappy 1 1 (canonicalParentTail s n) j)` [B.23, B.31]; graph form `(hChild : HappyCell (graph (canonicalEnergy s n) 0 (s+2+q)) ..) (hRightBad : ∀ j, ¬ HappyCell (graph (canonicalEnergy s n) (canonicalWidth s) (s+2+j)) ..)` [B.24]; seed-free form `(hChild : GSTV2.Happy (GSTV2.naturalCarry child q) (GSTV2.digit child q)) (hParentBad : GSTV2.SeededBadTrace 1 parent)` [B.32 L219].
D8. All-bad unit sheet: `(hNo : ¬ ∃ q : Nat, 1 ≤ q ∧ HappyCell (graph 1 (3^(s+1) * n + 3^s) q).seven.carry (graph 1 (3^(s+1) * n + 3^s) q).seven.digit)` [B.38]; `(hNoRelocated : ¬ ∃ q : Nat, 1 ≤ q ∧ HappyCell (graph 1 (K+1) q) ..)` [B.40 L238]; `(hNo : ¬ ∃ q, 1 ≤ q ∧ HappyCell (graph 1 (K+1) q) ..)` [B.42 L148].
D9. Controller repetition: `(hcycle : coupledOrbit A initial a = coupledOrbit A initial (a + L))` and its canonical/graph forms [B.25] — a hypothesis, never discharged in the batch.
D10. Latent start: `(hNext : (graph 1 (K+1) (p+1)).seven.carry = 3)` [B.40 L211].
D11. Ghost ray: `(hg : GhostRay u)` [B.20] — all ghost theorems are conditional on it; the file's header names an external transcendence input but states no such hypothesis (L251).
D12. RED statement (unproved, intended): B.24 `canonical_bad_parent_forces_unbounded_origin_support_probe`.
D13. Research claim not discharged: B.17 header — gate-dodging exponent classes grow ≈ 2.48 per trie level, measured exception set {0, 1, 2, 3, 4, 7}.

## E. COMBINABLE LAWS (compositions of declarations from DIFFERENT files of this batch; each is PROPOSED — obtained by chaining the exact statements above, not machine-checked; none is stated as such in the batch)

Alien group I — GhostRay exclusion composed with GraphV2 flux / escape / renormalization:
1. [GhostRay.ghost_tower_lock] × [DirectResidue.pow4_three_power_lte_exact]: for s ≥ 2, `3^(s+1) ∣ 2*u*lteCoeff s - (2*a - 9)` with `a = (lteCoeff 1 * u) % 9` — the tower lock rewritten on the direct-residue LTE coefficient.
2. (1) × [CanonicalPhaseSteering.prefixOffset_mod3_two / unitTail = lteCoeff]: `2*u*prefixOffset s ≡ (2*a - 9 - 2*u)/3 (mod 3^s)` for s ≥ 2 (the division is exact because a ≡ 7u mod 9).
3. (1) × [CanonicalPhaseSteering.lteCoeff_mod9_seven_of_one_le] (consistency check): the lock forces `5u ≡ 2a (mod 9)`, i.e. `a ≡ 7u (mod 9)`, which is exactly `a = (c 1 * u) % 9` — the ghost head is determined by u mod 9.
4. [GhostRay.ghost_head_unit] × [exists_three_free_decomp] × [CanonicalPhaseSteering.canonicalTail_mod3_origin]: for the three-free core u = K / 3^s of any K ≥ 1, `canonicalTail r u % 3 = u % 3 ≠ 0` at every scale r, and a ghost ray on u would have a head a not divisible by 3.
5. [GhostRay.ghost_convergence] × [HandwrittenExponentialLTE.pow4_three_power_lte_exact] (Graph-V2 copy of the LTE identity): the witness integer is `3^s * (6*u*lteCoeff s - 6*a + 27)`; hence for every k and all s ≥ max 2 k it is divisible by 3^k — the same lock stated with the Graph-V2 `lteCoeff`.

Alien group II — four-power direct existence composed with canonical escapes / flux:
6. [DirectHappyBridge.commonTwo_to_physical_happy_row] × [Relocation.four_power_happy_iff_consecutive_digit_two] × [Relocation.graph_happy_iff_consecutive_digit_two] × [TerminalExtinctionProbe.physical_happy_forces_negative_u_jump]: `FourPowerDirectExistence → ∀ K ≥ 5, K ≠ 7, ∃ q ≥ 1, gstUJumpExact (graph 1 K q).seven.carry (graph 1 K q).seven.digit < 0` (value −8 or −6 by [CoupledUFlux.gst_u_jump_exact_table]).
7. [DirectResidue81.row_four_overlap_of_mod81_classes] × [HappyProvider.commonTwoAt_ge_three_to_physical_happy] × (6): `K % 81 ∈ RowFourClass → gstUJumpExact (graph 1 K 4) < 0`; likewise [DirectResidue27] gives row 3 and [DirectResidue.row_two_overlap_of_mod9_five_or_six] row 2 — residue classes become flux observables.
8. [Relocation.graph_happy_iff_consecutive_digit_two] × [InfiniteControlScratch.gst_v2_infinite_bad_u_control_all_scalesS] × [DirectNo22.no_common_pow4_forbids_all_22] × [No22Magnitude.no22_nine_power_bound]: `¬ CommonTwo K → (∀ P, 24*(4^K % 3^P) + 5 ≤ 21*3^P) ∧ (∀ m, 4^K < 9^m → 8*4^K ≤ 7*(9^m - 1))` — two independent 7/8 density bounds on a counterexample power (U-potential bound and no-22 language bound).
9. [ThirdWave.row_pair_iff_band] × [DirectResidue27 / DirectResidue81]: `K % 27 ∈ {14,18,19,25} → prefixBand K 3`; `K % 81 ∈ RowFourClass → prefixBand K 4`; `K % 9 ∈ {5,6} → prefixBand K 2` — the residue tower reads as outer-quarter bands of the prefix.
10. [DirectExistenceFromHappy.noCommonTwo_builds_direct_bad_dossier] × [ThirdWave.fourPowerDirectExistence_iff_thirdWave] × [ThirdWaveMultiscaleBridge.tail3_affineOrbit_three_mul_multiscale]: for a canonical exponent K = 3^(s+1) n (s ≥ 2, K ≥ 5) the dossier's residue fields are vacuous (K ≡ 0 mod 27 and mod 81) and the affine branch reads `BadChannel 0 (scaleOrbit 1 (K/3))`.
11. [FailedRelocationState.failed_relocation_forces_equal_non_two_row] × [FluxScratch.gst_cell_survive_iff_massV2S / _create / _destroy]: a failed relocation forces at row p+1 of sheet 4^(K+1) a cell of mass 3 or 7 — outside the SURVIVE, CREATE and DESTROY sectors (a fourth species).
12. [DirectNo22.source_two_forces_next_binary_one_of_no_common] × [InfiniteControlScratch.gst_handwritten_x_eq_six_iff_big2_orientationS] × [CoupledUFlux.gst_u_jump_exact_table]: on a sheet 4^K with ¬ CommonTwo K every cell with micro x-coordinate 6 (above row 0) is (carry 0, digit 1) and has U-jump 16; a (0,2) cell would be a common two.
13. [ExponentTritObstruction.equal_prefix_pair_has_killing_trit] × [HappyProvider.commonTwoGeThree_of_prefix_killing_trit] × [HappyProvider.commonTwoGeThree_to_physical_happy_ge_three]: every agreeing prefix pair at scale p ≥ 2 generates the arithmetic family of exponents `m + (2 - d)*3^p + 3^(p+1)*u` (all u), each with a physical Happy cell at row p+1 ≥ 3.
14. [DirectHappyBridge.directExistence_forces_relocated_physical_happy] × [Relocation.four_power_happy_iff_consecutive_digit_two] × [Relocation.graph_happy_iff_consecutive_digit_two]: `FourPowerDirectExistence → FourPowerHappyPropagation` (the propagation target of B.40 follows from direct existence for K ≥ 8; the only unconditional route in the batch, since B.41 fails).
15. [DirectResidue.pow4_exponent_trit_lift_digit] (p := s+1) × [PhaseSteering.prefixOffset_mod3_two]: `digit3 (4^(3^s + 3^(s+1) n)) (s+2) = (2 + n) % 3` for s ≥ 1 — the phase-steering law re-derived on the direct-residue spine for the right-edge unit sheet.
16. [ThirdWave.fourPowerDirectExistence_iff_thirdWave] × [ForcingBridge.graph_forcing_iff_creation_master] × [OntologicalAdapter.creation_certificate_to_navigation]: `∀ K ≥ 5, K ≠ 7, thirdWave K ↔ Navigation (4^K)`.

Alien group III — infinite control composed with four-power relocation / flux:
17. [Relocation.fourPowerSupportCutoff, four_power_support_cutoff_pow_lt] × [TerminalExtinctionProbe.unit_graph_cell_neutral_of_pow_lt, graph_u_potential_vacuum_baseline_of_window_neutral]: `graphUPotential 1 0 (K+1) (fourPowerSupportCutoff K) = 5 - 5*4^(K+1)` — the vacuum baseline of the unit sheet above its support cutoff.
18. [PhaseSteering.canonical_right_phase_zero_next_seed] × [Relocation.latent_vertical_future_packet] (right edge = unit sheet at exponent K' = 3^s*(1+3n), via the ancestry law used in B.38): if `n % 3 = 0` then the sheet K' carries a latent vertical future packet from row s+3 (carry 3, physical recurrence at every later row).
19. (18) × [Relocation.future_bad_of_no_relocated_happy] × [InfiniteControlScratch.gst_bad_pair_iff_u_potential_nondecreaseS]: if in addition no Happy cell exists on sheet K' above row 0, the carry sequence C_r of that future satisfies `24*d_r + U(C_r) ≤ 3*U(C_{r+1})` at every row r with C_0 = 3.
20. [InfiniteControlScratch.gst_omega_natural_transfer_prefixS] × [Cascade.uPhaseShift]: `uPhaseShift t n K = Σ_{i<K} gstOmegaNaturalTransferS (t-1) n i = 3^t * (n % 3^K)` — the horizontal phase of the handwritten cascade is the controlled Omega stream of the consumed origin; by [gst_omega_natural_transfer_infinite_controlS] and [Cascade.uTailEnergy_eventually_one] the whole exponent 3^t n becomes phase at depth n+1.
21. [InfiniteControlScratch.gst_origin_infinite_mul_div_controlS] (K = 1, t := s+1) × [SheetTranslation.canonicalEnergy_three_adic_translate] × [canonical_graph_three_adic_happy_iff]: the Pi conservation `consumed * remaining = original` is a horizontal translation of the Happy predicate by `(n % 3) * 3^(s+1)`.
22. [BigNDichotomy.gst_infinite_two_case_quantitativeS] × [InfiniteControlScratch.gst_handwritten_two_regime_infinite_controlS] × [CanonicalEscape.nat_no_unbounded_ternary_support]: in the BIG-N regime the transfer stream vanishes beyond index N and `gstOriginConsumedPrefixUS t N (N+1) = 4^(3^t * N)`; in the I ≠ BIG1 regime every prefix code is `2^K * 3^K - 1` ([CoupledUFlux.mixed_world_scale_exact]).
23. [BigNDichotomy.gst_first_big1_boundary_is_destroyS] × [FluxScratch.gst_cell_destroy_iff_massV2S] (dictionary caution): the bridge's DESTROY edge (a, d) = (0, 2) has bridge mass 4 / event 5, while the x4 cell (C, d) = (0, 2) has mass 8, a SURVIVE / Happy cell — the two event languages must not be identified by carry value.
24. [InfiniteControlScratch.gst_big1_clear_infinite_edges_are_surviveS] × [InfiniteControl.graph_happy_iff_event_eight]: every edge of a nonzero I ≠ BIG1 path carries event code 8, the code of a Happy cell on the main graph (numerical bridge only).
25. [InfiniteControl.graph_event_balance_exact] × [InfiniteControlScratch.gst_binary_bridge_event_seven_balanceS]: on a digit-2 SURVIVE cell both balance laws hold with event 8 and `13*2 + 3*0 = 8 + 9*2` (main graph) vs `7*2 + 3*1 = 8 + 9*1` (bridge).

Alien group IV — information scratch objects injected into graph laws:
26. [InfiniteControlScratch.gstAffineCarryS] (= GSTV2.affineCarry) × [CanonicalEscape.canonical_right_u_jump_adapter] × [SignedPrefixBridge.canonical_seeded_u_gap_positive] × [TerminalExtinctionProbe.seeded_weighted_u_jump_exact]: under (hChild at q, hRightBad) with A = 4^(3^s), `0 < 3^(q+1)*U(affineCarry 1 P (q+1)) - U(1) - 24*(P % 3^(q+1)) - 4^(3^s)*[3^(q+1)*U(affineCarry 0 C (q+1)) - U(0) - 24*(C % 3^(q+1))]` (P = parent tail, C = child tail) — the gap certificate in closed scratch form.
27. [CanonicalDescentOntology.canonical_graph_parentOffset_cut_exact] × [DescentOntology.graph_descent_horizontal_block_exact] × [PhysicalBridge.base4_prefix_value]: `prefixOffset s = Σ_{i<3^s} 4^i * c_i` where `c_i = (graph (canonicalEnergy s n) i (s+2)).seven.carry` — the canonical prefix offset is the reverse base-4 carry word of the top edge.
28. (27) × [PhysicalBridge.coupled_potential_is_horizontal_base4_flux] × [SignedPrefixBridge.canonical_graph_u_potential_growth_positive]: the positive U-potential growth across the canonical block is a positive sum of base-4 horizontal fluxes of the shared word `1 + 4*prefixOffset s`.
29. [DescentOntology.coupledInvariant_euclidean_decode] × [CanonicalDescentOntology.canonical_graphCoupledState_cut_packet]: at the cut, `childResidue = (1 + 4*prefixOffset s) % 4^(3^s)` and `childCarry = (1 + 4*prefixOffset s) / 4^(3^s) = 0`, hence `1 + 4*prefixOffset s < 4^(3^s)`; by [DescentOntology.child_happy_extreme_sector] a Happy child at the cut is necessarily in the low extreme sector.
30. [DescentOntology.graphCoupledState_parentWord_eq_right_descent] × [CanonicalDescentOntology.canonical_graph_right_descent_cut_exact] × [SheetTranslation.graph_energy_shift_physical] × [CanonicalEscape.canonicalParentTail]: `4^(3^s + 3^(s+1) n) / 3^(s+2) = prefixOffset s + 4^(3^s) * canonicalTail (s+1) n` — the parent tail is the descent coordinate of the right edge.
31. [AnchoredCocycle.graph_u_potential_cocycle_exact] × [TransparentBridgeProbe.canonicalWidth_eq_three_mul]: for s ≥ 1, `graphUPotential E 0 (3*3^(s-1)) p = Σ_{i<3} 4^((2-i)*3^(s-1)) * graphUPotential E ((2-i)*3^(s-1)) (3^(s-1)) p` — the canonical block potential splits into three width-3^(s-1) sub-blocks.
32. [InfiniteCycle.canonical_graph_observables_cycle_all_turns] × [AnchoredCocycle.graph_u_equationIII_shifted_telescope]: if the controller cycles with period L from turn a, then `Σ_{j<L} 3^j * (jump right − 4^N jump left) at row s+2+a+j = (3^L − 1) * graphUPotential (canonicalEnergy s n) 0 (canonicalWidth s) (s+2+a)`.
33. [InfiniteCycle.coupledOrbit_add_exact] × [CanonicalEscape.canonical_controller_childTail_cut_exact]: the controller childTail after K+K' rows decomposes as `cutOffset(K) + 4^((n % 3^K) 3^(s+1)) * [cutOffset(K') at scale s+1+K + 4^(((n/3^K) % 3^K') 3^(s+1+K)) * canonicalTail (s+1+K+K') (n / 3^(K+K'))]` — two successive cuts compose into one.
34. [CanonicalEscape.canonicalTail_pow_dvd_of_origin_pow_dvd] × [PhaseWaveProbe.canonicalTail_mod9_linear]: for r ≥ 1, `9 ∣ canonicalTail r n ↔ 9 ∣ n` (7 is invertible mod 9).
35. [PhaseWaveProbe.lteCoeff_mod27_sixteen_of_two_le] × [DirectResidue.pow4_three_power_lte_exact]: for s ≥ 2, `4^(3^s) ≡ 1 + 16*3^(s+1) (mod 3^(s+4))`; in particular `4^27 ≡ 28 (mod 81)` and `4^(3^s) ≡ 1 (mod 81)` for s ≥ 3.
36. [CanonicalNWave.canonical_n_wave_terminal_strip_packet_iff] × [Cascade.uTailEnergy_eventually_one] × [TerminalExtinctionProbe.unit_graph_cell_neutral_of_pow_lt]: at K = n+1 the canonical collision packet is a strip of the unit sheet at exponent 3^(s+1)*n, and that strip is neutral above the cutoff `4^(3^(s+1)*n + x + 1) < 3^p`.
37. [CanonicalEscape.canonical_child_residue_packet_nonzero] × [HandwrittenExponentialLTE.canonical_child_u_cut_neutral] × [AnchoredCocycle.handwritten_u_anchored_cocycle_exact]: under (hChild at q, hRightBad) the Happy cell at the production row s+2+q is produced entirely by the consumed-prefix phase (the residual tail sheet is neutral there) and that phase `3^(s+1)*(n % 3^(q+1))` is nonzero.
38. [InfiniteControl.graph_prefix_slice_happy_iff] × [CanonicalEscape.canonical_left_seed_adapter] × [InfiniteControl.graph_happy_iff_crossing_positive]: `SeedHappy 0 0 (canonicalChildTail s n) q ↔ 0 < (graph (4^(3^(s+1)*n)) 0 (s+2+q)).crossingCharge` — seeded Happy = positive crossing charge on the physical left boundary.
39. [FourPowerCanonicalParentObstruction.pure_power_right_edge_no_happy_to_parent_bad] × [DirectResidue81.row_four_overlap_of_mod81_classes] × [Relocation.four_power_happy_iff_consecutive_digit_two]: at s = 1 the right-edge exponent is 3 + 9n; if `n % 9 = 7` it is ≡ 66 mod 81, a RowFourClass, so the sheet has a Happy cell at row 4; therefore the hypothesis hNo forces `n % 9 ≠ 7` (a row-4 obstruction for s = 1, where the mod-9 law of B.28 does not apply since it needs s ≥ 2).
40. [CanonicalPhaseWaveProbe.canonical_parent_bad_forbids_mod9_three_four] × [FourPowerCanonicalParentObstruction.pure_power_right_edge_bad_forbids_origin_mod9_three_four] × [CanonicalNWave.canonical_n_wave_bad_trace_iff]: for s ≥ 2 an all-bad right edge transports to every n-wave layer — `∀ K j, ¬ HappyCell (graph (nWaveEnergy s n K) (nWaveShift s n K + 3^s) (s+2+j))` — and its origin avoids 3 and 4 mod 9.
41. [InfiniteControl.graph_cross_rectangle_exact] × [SheetTranslation.graph_energy_shift_physical]: crossing-charge conservation is invariant under horizontal translation of the energy, `E ↦ 4^k * E` (the rectangle [0,N] for 4^k E is the rectangle [k, k+N] for E).
42. [CanonicalPhaseSteering.canonical_right_digit_cut_phase] × [DirectResidue.pow4_digit_period] × [SheetTranslation.canonicalEnergy_three_adic_translate]: the right-edge digit `(2 + n % 3) % 3` at row s+2 is 3^p-periodic in the exponent and translates to scale s+1 with origin n/3 — the phase of the origin trit is a horizontal displacement `(n % 3)*3^(s+1)`.
