# GSTFourPowerOntologicalAdapter.lean (58 lines) PASS | imports: GSTCanonicalCarryDynamics | set_option maxRecDepth 1000000, maxHeartbeats 10000000 | namespace same | sorry 0 native_decide 0
- def CreationCertificate (R : Nat) : Prop := ∃ p : Nat, 1 ≤ p ∧ R / 3^p % 3 = 2 ∧ ((4 * (R % 3^p)) / 3^p % 3 = 0 ∨ ((4 * (R % 3^p)) / 3^p % 3 = 1 ∧ R / 3^(p+1) % 3 = 2)) [L12]
- def FourPowerCreationMaster : Prop := ∀ K : Nat, 5 ≤ K → K ≠ 7 → CreationCertificate (4^K) [L20]
- theorem creation_certificate_to_navigation (R : Nat) (hCreate : CreationCertificate R) : Navigation R [L25]  (Navigation from GSTCanonicalTailStateIso)
- theorem gst_four_power_ontological_navigation_of_master (hMaster : FourPowerCreationMaster) (K : Nat) (hK5 : 5 ≤ K) (hK7 : K ≠ 7) : Navigation (4^K) [L52]
Purpose: standalone CREATE certificate (carry-0 branch or carry-1 + next digit 2) converted to the Navigation predicate; the Master is the per-exponent certificate family.

# GSTFourPowerThirdWave.lean (221 lines) PASS | imports: GSTFourPowerDirectExistence | set_option maxRecDepth 1000000, maxHeartbeats 20000000 | namespace same | sorry 0 native_decide 0
- def prefixBand (K p : Nat) : Prop := 4 * (4^K % 3^p) < 3^p ∨ 3 * 3^p ≤ 4 * (4^K % 3^p) [L59]
- def thirdWaveRow (K p : Nat) : Prop := digit3 (4^K) p = 2 ∧ prefixBand K p [L63]
- def thirdWave (K : Nat) : Prop := ∃ p : Nat, 1 ≤ p ∧ thirdWaveRow K p [L67]
- theorem digit3_four_mul_of_lt (R p : Nat) (hband : 4 * (R % 3^p) < 3^p) : digit3 (4 * R) p = (4 * (R / 3^p)) % 3 [L74]
- theorem digit3_four_mul_of_ge (R p : Nat) (hband : 3 * 3^p ≤ 4 * (R % 3^p)) : digit3 (4 * R) p = (4 * (R / 3^p) + 3) % 3 [L88]
- theorem digit3_four_mul_of_mid1 (R p : Nat) (hlo : 3^p ≤ 4 * (R % 3^p)) (hhi : 4 * (R % 3^p) < 2 * 3^p) : digit3 (4 * R) p = (4 * (R / 3^p) + 1) % 3 [L107]
- theorem digit3_four_mul_of_mid2 (R p : Nat) (hlo : 2 * 3^p ≤ 4 * (R % 3^p)) (hhi : 4 * (R % 3^p) < 3 * 3^p) : digit3 (4 * R) p = (4 * (R / 3^p) + 2) % 3 [L126]
- theorem row_pair_iff_band (K p : Nat) : (digit3 (4^K) p = 2 ∧ digit3 (4^(K+1)) p = 2) ↔ thirdWaveRow K p [L151]
- theorem thirdWave_iff_commonTwo (K : Nat) : thirdWave K ↔ CommonTwo K [L187]
- theorem fourPowerDirectExistence_iff_thirdWave : FourPowerDirectExistence ↔ ∀ K : Nat, 5 ≤ K → K ≠ 7 → thirdWave K [L196]
- theorem thirdWave_of_mod9_five_or_six (K : Nat) (hres : K % 9 = 5 ∨ K % 9 = 6) : thirdWave K [L205]
- theorem thirdWave_of_mod27_row_three (K : Nat) (hres : K % 27 = 14 ∨ 18 ∨ 19 ∨ 25) : thirdWave K [L211]
Purpose: band (interval) reformulation: a common-two row is a row-2 digit whose prefix 4^K mod 3^p lies in the outer quarter bands (carry 0 or 3). Header records the strike's research claim (gate-dodging classes grow ≈ 2.48 per level; measured exception set {0,1,2,3,4,7}) — NOT discharged in the file.
