# M3 notes 04 — Navigation core / PrefixOne / SeedOne (7 files) all PASS except RectangleProbe (UNRESOLVED: imports GSTCanonicalEnergyControl which has errors)

## GSTNavigationCore.lean (114) PASS  imports: CanonicalOriginModulusScratch, GSTGraphV2HandwrittenExponentialLTE
- inductive GSTSpace | gstPlus | altMinus | null
- def gstCarry (R p) := (4 * (R % 3^p)) / 3^p
- def gstDigit (R p) := R / 3^p % 3
- def gstSpaceAt (R p) : GSTSpace := if gstCarry R p = 0 then .null else if gstCarry R p = 3 then .gstPlus else .altMinus
- def gstNavigationConstant (s b) := 4^(3^s * b) / 3^(s+1)
- def GSTNavigationWitness (R) : Prop := ∃ j, gstDigit R j = 2 ∧ (gstSpaceAt R j = .gstPlus ∨ gstSpaceAt R j = .null)
- gst_navigation_core_decompositionS (s b) (hs : 1 ≤ s) : 4^(3^s * b) = 1 + 3^(s+1) * gstNavigationConstant s b
- gst_navigation_core_origin_energyS : GSTCanonicalOriginEnergyS gstNavigationConstant
- gst_navigation_core_mul3S (s m) (hs : 1 ≤ s) : gstNavigationConstant s (3*m) = 3 * gstNavigationConstant (s+1) m
- gst_navigation_core_unit_eq_lteCoeffS (s) (hs : 1 ≤ s) : gstNavigationConstant s 1 = lteCoeff s
- gst_navigation_core_mod3_allS (s b) (hs : 1 ≤ s) : gstNavigationConstant s b % 3 = b % 3
- gst_navigation_core_witness_of_digit_carry_zeroS (R j) (hd : gstDigit R j = 2) (hC : gstCarry R j = 0) : GSTNavigationWitness R
- gst_navigation_core_witness_of_digit_carry_threeS (R j) (hd) (hC : gstCarry R j = 3) : GSTNavigationWitness R

## GSTPerfectPowerTailNavigation.lean (100) PASS  imports: GSTCanonicalTailStateIso, GSTCanonicalTailLTE
namespace GSTPerfectPowerTailNavigation
- def canonicalTail (s b) := 4^(3^s * b) / 3^(s+1)
- canonical_tail_decomposition (s b) : 4^(3^s * b) = 1 + 3^(s+1) * canonicalTail s b
- digit3_eq_next_residue_div (R p) : digit3 R p = (R % 3^(p+1)) / 3^p
- forced_prefix_not_happy (cut Q p) (hcut : 2 ≤ cut) (hp : p < cut) : ¬ HappyCell (carry4 (1 + 3^cut * Q) p) (digit3 (1 + 3^cut * Q) p)
- perfect_power_happy_position_ge_cut (s b p) (hs : 1 ≤ s) (hHappy : HappyCell (carry4 (4^(3^s * b)) p) (digit3 (4^(3^s * b)) p)) : s + 1 ≤ p
- canonical_tail_projection (s b) (hs : 1 ≤ s) (hNav : Navigation (4^(3^s * b))) : Navigation (canonicalTail s b)

## GSTPrefixOneCanonicalRectangleProbe.lean (108) UNRESOLVED  imports: GSTPrefixOneSpacetimeIncidenceControl, GSTCanonicalBoundaryRigidity, GSTCanonicalEnergyControl
namespace GSTPrefixOneCanonicalRectangleProbe
- physical_signed_rectangle_incidence_shifted_exact (R L b K) : Σ_{j<K} Σ_{r<L} signedKernelTwice (binaryColumnCarry R (b+j) r) (binaryColumnDigit R (b+j) r) = 14 * (Σ_{j<K} twoIndicator (digit R (b+j) L) - Σ_{j<K} twoIndicator (digit R (b+j) 0)) + 7 * Σ_{j<K} Σ_{r<L} twoIndicator(d r) * twoIndicator(d (r+1))
- canonical_prefix_one_shifted_signed_rectangle (s n q) (hs : 1 ≤ s) : same with E := canonicalFullEnergy s n, L := canonicalBinaryWidth s, b := s+2, K := q+1.

## GSTPrefixOneLegacyCorollaries.lean (93) PASS  imports: GSTPrefixOneSeedCore
namespace GSTPrefixOneLegacyCorollaries
- def CompleteBadTrace (R) : Prop := ∀ p, ¬ HappyCell (carry4 R p) (digit3 R p)
- def SeedOneBadTrace (X) : Prop := ∀ j, ¬ (digit3 X j = 2 ∧ (seedOneCarry X j = 0 ∨ seedOneCarry X j = 3))
- def GSTPrefixOneNavigationLift : Prop := ∀ s n, 1 ≤ s → 1 ≤ n → Navigation (canonicalTail (s+1) n) → Navigation (canonicalTail s (1 + 3*n))
- gst_prefix_one_navigation_lift_of_master (hMaster : FourPowerCreationMaster) : GSTPrefixOneNavigationLift  (child unused)
- def GSTPrefixOneSeedCore : Prop := ∀ s n, 1 ≤ s → 1 ≤ n → Navigation (canonicalTail (s+1) n) → SeedOneWitness (prefixOffset s + 4^(3^s) * canonicalTail (s+1) n)
- gst_prefix_one_seed_core_of_master (hMaster) : GSTPrefixOneSeedCore
- gst_prefix_one_seed_one_bad_impossible_of_master (hMaster) (s n) (hs) (hn) : ¬ SeedOneBadTrace (prefixOffset s + 4^(3^s) * canonicalTail (s+1) n)
- gst_prefix_one_atomic_collision_of_master (hMaster) (s n) (hs) (hn) (_hchild) (hBad : SeedOneBadTrace ...) : False
- gst_prefix_one_information_bad_descends_of_master (hMaster) (s n) (hs) (hn) (hBad) : CompleteBadTrace (canonicalTail (s+1) n)   [ex falso]
- gst_prefix_one_parent_complete_bad_impossible_of_master (hMaster) (s n) (hs) (hn) : ¬ CompleteBadTrace (canonicalTail s (1 + 3*n))

## GSTPrefixOneOntologicalEscape.lean (157) PASS  imports: GSTPerfectPowerTailNavigation, GSTFourPowerOntologicalAdapter, GSTFourPowerDirectExistence, GSTFourPowerDirectCreationMaster, GSTFourPowerDirectHappyBridge, GSTFourPowerDirectFailedRelocationState, GSTFourPowerDirectExistenceProviderPipeline, GSTFourPowerDirectExistenceFromHappy, GSTFourPowerThirdWave, GSTGraphV2OmegaWaveLaw
namespace GSTPrefixOneOntologicalEscape
- prefix_one_exponent_ge_twelve (s n) (hs : 1 ≤ s) (hn : 1 ≤ n) : 12 ≤ 3^s * (1 + 3*n)
- gst_prefix_one_ontological_escape_of_master (hMaster : FourPowerCreationMaster) (s n) (hs) (hn) : Navigation (canonicalTail s (1 + 3*n))   [POE; no child witness]
(root level)
- gst_four_power_creation_certificate_noAxiom_from_provider (hProvider : FourPowerHappyGeThreeProvider) (K) (hK5 : 5 ≤ K) (hK7 : K ≠ 7) : CreationCertificate (4^K)
- gst_four_power_creation_certificate_noAxiom_from_commonTwoGeThree (hProvider : FourPowerCommonTwoGeThreeProvider) ...
- gst_four_power_creation_certificate_noAxiom_from_prefixHitGeThree (hProvider : ∀ K, 8 ≤ K → PrefixHitGeThree K) ...
- gst_four_power_creation_certificate_noAxiom_from_no_bad_affine_channel_one (hNoBad : FourPowerDirectNoBadAffineChannelOne) ...
- gst_four_power_creation_certificate_noAxiom_from_omegaCut (K) (hK : GSTGraphV2OmegaWaveLaw.omegaClassTwo K) : ∃ p, 1 ≤ p ∧ (4^K)/3^p % 3 = 2 ∧ (...)   [class-two family: K = 3^a * core, a ≥ 1, core ≡ 2 mod 3, unconditional]
- gst_four_power_third_wave_gate (hClimb : four_power_happy_climb) : ∀ K, 5 ≤ K → K ≠ 7 → GSTFourPowerThirdWave.thirdWave K
- gst_four_power_direct_existence_inline (hClimb) : GSTFourPowerDirectExistence.FourPowerDirectExistence
- gst_four_power_creation_certificate_inline (hClimb) (K) (hK5) (hK7) : CreationCertificate (4^K)

## GSTPrefixOneSeedCore.lean (122) PASS  imports: GSTPrefixOneOntologicalEscape, GSTSeedOneShift, GSTCanonicalTailLTE
namespace GSTPrefixOneSeedCore
- def unitTail (s) := canonicalTail s 1 ; def prefixOffset (s) := unitTail s / 3
- unitTail_eq_lteCoeff (s) : unitTail s = lteCoeff s
- unitTail_mod3_one (s) : unitTail s % 3 = 1
- unitTail_prefix_one (s) : unitTail s = 1 + 3 * prefixOffset s
- canonical_prefix_recurrence (s n) : canonicalTail s (1 + 3*n) = unitTail s + 3 * 4^(3^s) * canonicalTail (s+1) n
- prefix_one_tail_shape (s n) : canonicalTail s (1 + 3*n) = 1 + 3 * (prefixOffset s + 4^(3^s) * canonicalTail (s+1) n)
- gst_prefix_one_seed_one_parent_of_master (hMaster : FourPowerCreationMaster) (s n) (hs : 1 ≤ s) (hn : 1 ≤ n) : SeedOneWitness (prefixOffset s + 4^(3^s) * canonicalTail (s+1) n)

## GSTSeedOneShift.lean (90) PASS  imports: GSTCanonicalTailStateIso
namespace GSTSeedOneShift
- def seedOneCarry (X j) := (1 + 4 * (X % 3^j)) / 3^j
- def SeedOneWitness (X) : Prop := ∃ j, digit3 X j = 2 ∧ (seedOneCarry X j = 0 ∨ seedOneCarry X j = 3)
- prefixed_one_digit_shift (X j) : digit3 (1 + 3*X) (j+1) = digit3 X j
- prefixed_one_deep_mod (X j) : (1 + 3*X) % 3^(j+1) = 1 + 3 * (X % 3^j)
- prefixed_one_carry_shift (X j) : carry4 (1 + 3*X) (j+1) = seedOneCarry X j
- prefixed_one_not_happy_zero (X) : ¬ HappyCell (carry4 (1 + 3*X) 0) (digit3 (1 + 3*X) 0)
- navigation_prefixed_one_iff_seed_one (X) : Navigation (1 + 3*X) ↔ SeedOneWitness X
