# GSTFourPowerDirectExistenceFromHappy.lean (170 lines) PASS | imports: GSTFourPowerDirectExistence, GSTFourPowerExactExponentPeriod, GSTFourPowerDirectAdditionCarry, GSTFourPowerDirectNo22, GSTFourPowerNo22Magnitude, GSTFourPowerAffinePeelClassifier, GSTFourPowerDirectFailedRelocationState, GSTFourPowerDirectHappyBridge, GSTFourPowerDirectCreationMaster, GSTInfiniteFourPowerNavigation | set_option maxRecDepth 1000000, maxHeartbeats 20000000 | namespace same | sorry 0 native_decide 0

- structure DirectBadDossier (K : Nat) : Prop where [L34]
  exactExponentPeriod : ∀ p n : Nat, 4^n % 3^(p+1) = 1 ↔ 3^p ∣ n
  noMod9Five : K % 9 ≠ 5 ; noMod9Six : K % 9 ≠ 6
  noMod27Fourteen : K % 27 ≠ 14 ; noMod27Eighteen : K % 27 ≠ 18 ; noMod27Nineteen : K % 27 ≠ 19 ; noMod27TwentyFive : K % 27 ≠ 25
  noRowFourClass : ¬ GSTFourPowerDirectResidue81.RowFourClass (K % 81)
  noSource22 : ∀ p : Nat, ¬ (digit3 (4^K) p = 2 ∧ digit3 (4^K) (p+1) = 2)
  sourceNo22MagnitudeBound : ∀ m : Nat, 4^K < 9^m → 8 * 4^K ≤ 7 * (9^m - 1)
  exponentTritLaw : ∀ p : Nat, digit3 (4^(exponentPrefix K p)) (p+1) = digit3 (4^((exponentPrefix K p)+1)) (p+1) → exponentTrit K p ≠ 2 - digit3 (4^(exponentPrefix K p)) (p+1)
  affineLowBranch : (K % 3 = 0 ∧ BadChannel 0 (tail3 (affineOrbit K))) ∨ (K % 3 = 1 ∧ BadChannel 1 (tail3 (affineOrbit K))) ∨ (K % 3 = 2 ∧ BadChannel 3 (tail3 (affineOrbit K)))
- theorem noCommonTwo_builds_direct_bad_dossier (K : Nat) (hNo : ¬ CommonTwo K) : DirectBadDossier K [L64]
- theorem happy_row_to_commonTwo (K p : Nat) (hp : 1 ≤ p) (hHappy : HappyCell (carry4 (4^K) p) (digit3 (4^K) p)) : CommonTwo K [L96]   (HappyCell = GSTCanonicalTailStateIso.HappyCell)
- theorem fourPowerDirectExistence_closed (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) : FourPowerDirectExistence [L127]   <-- OPEN HYPOTHESIS hClimb
- theorem creation_certificate_inline_direct (hClimb) (K) (hK5 : 5 ≤ K) (hK7 : K ≠ 7) : CreationCertificate (4^K) [L143]
- theorem fourPowerCreationMaster_direct (hClimb) : FourPowerCreationMaster [L153]
Purpose: the dossier bundles every structural obstruction a hypothetical no-common-two exponent must satisfy; the direct-existence theorem is closed FROM the happy climb hypothesis (K≥8 via climb, K=5,6 via mod 9, K=7 excluded).
