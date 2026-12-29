# M3 notes 11 — HorizontalTrap + Information* scratch family (13 files, all PASS; root namespace; "Scratch" files carry a CHRONOLOGICAL LABEL header)
Core scratch vocabulary (InformationDescentScratch.lean, 284, imports Mathlib):
- def gstCarryS (R p) := (4 * (R % 3^p)) / 3^p ; def gstDigitS (R p) := R / 3^p % 3 ; def gstStepCarryS (C d) := (C + 4*d) / 3 ; def gstAffineMulCarryS (A z T p) := (z + A * (T % 3^p)) / 3^p
- gstCarryS_forward_exact_all (R p) : gstCarryS R (p+1) = gstStepCarryS (gstCarryS R p) (gstDigitS R p)
- gst_null_two_regeneratesS (R p) (hC : gstCarryS R p = 0) (hd : gstDigitS R p = 2) : gstCarryS R (p+1) = 2
- gst_plus_two_propagatesS (R p) (hC : gstCarryS R p = 3) (hd) : gstCarryS R (p+1) = 3
- gst_seeded_affine_carry_semigroupS (D X q j) : gstAffineMulCarryS 4 D X (q+j) = gstAffineMulCarryS 4 (gstAffineMulCarryS 4 D X q) (X / 3^q) j
- gst_seeded_affine_digit_shiftS (X q j) : gstDigitS X (q+j) = gstDigitS (X / 3^q) j
- gst_child_carry_reindex_seededS (T q j) : gstCarryS T (q+j) = gstAffineMulCarryS 4 (gstCarryS T q) (T / 3^q) j
- gst_child_state_reindex_seededS ; gst_parent_state_reindex_seededS (D X q j) ; gst_child_gate_reindex_seededS (T q) (hgate)
- gst_affine_block_memoryS (z A c D T) (hD : 0 < D) (hA : A = 1 + D*c) : (z + A*(T % D))/D = c*(T % D) + (z + T % D)/D
- gst_affine_tail_div_decompositionS (z A T q) : (z + A*T)/3^q = gstAffineMulCarryS A z T q + A*(T / 3^q)
- gst_shared_information_carry_equationS (A z T q) : gstAffineMulCarryS A (1+4z) (4T) q + A * gstCarryS T q = gstAffineMulCarryS 4 1 (z + A*T) q + 4 * gstAffineMulCarryS A z T q
- gst_affine_carry_lt_multiplierS (A z T q) (hA : 0 < A) (hz : z < A) : gstAffineMulCarryS A z T q < A
- gst_gst_offsets_lt_multiplierS (D c) (hD : 9 ≤ D) (hc : 1 ≤ c) : c/3 < 1 + D*c ∧ 1 + 4*(c/3) < 1 + D*c
- gst_shared_information_null_low_quarterS (A z T q) (hA) (hz1 : 1 + 4z < A) (hnull : gstCarryS T q = 0) : gstAffineMulCarryS 4 1 (z + A*T) q + 4 * gstAffineMulCarryS A z T q < A
- gst_shared_information_plus_high_quarterS (A z T q) (hA) (hz1) (hplus : gstCarryS T q = 3) : 3A ≤ (same) ∧ (same) < 4A
- gstAffineS_forward_exact_all (D X p) : gstAffineMulCarryS 4 D X (p+1) = gstStepCarryS (gstAffineMulCarryS 4 D X p) (gstDigitS X p)
- gst_two_two_forces_happy_gateS (D X p) (hC : carry < 4) (hd0 : digit p = 2) (hd1 : digit (p+1) = 2) : one of the two digit-two vertices is Happy (digit 2 ∧ carry ∈ {0,3})

HorizontalTrapWidthDescentScratch.lean (117) imports Mathlib
- gst_trap_low_digit_exactS (N D Z W C) (hN : 1 ≤ N) (hD : D < 4) (hEq : D + 4Z = W + 4^N C) : W % 4 = D
- gst_trap_high_remainder_splitS (same) : W = D + 4*(W/4)
- gst_trap_width_peel_quotientS (same) : Z = W/4 + 4^(N-1)*C
- gst_trap_width_peel_tailS (N D Z W C Y) (same) : Z + 4^N*Y = W/4 + 4^(N-1)*(C + 4Y)
- gst_trap_width_peel_remainder_boundS (N W) (hN) (hW : W < 4^N) : W/4 < 4^(N-1)
- gst_trap_width_peel_packageS (N D Z W C Y) (hN) (hD) (hW) (hEq) : w < 4^(N-1) ∧ Z = w + 4^(N-1) C ∧ Z + 4^N Y = w + 4^(N-1) X

InformationGeometryScratch.lean (171) imports Mathlib
- gst_information_low_coordinatesS (S p Z) (hp : p < 4) (hS : S = p + 4Z) : S % 4 = p ∧ S / 4 = Z
- gst_information_high_coordinatesS (S W A C) (hA : 0 < A) (hW : W < A) (hS : S = W + A C) : S % A = W ∧ S / A = C
- def gstInformationCarryAtS (S i) := S / 4^i % 4
- gst_information_bottom_top_coordinatesS (S p Z W A C N) (hA : A = 4^N) ... : gstInformationCarryAtS S 0 = p ∧ gstInformationCarryAtS S N = C
- gst_information_word_boundS (S W A C) (hW) (hC : C < 4) (hHigh) : S < 4*A
- gst_information_gate_endpointS (S W A C N) (hA) (hC : C = 0 ∨ C = 3) (hW) (hHigh) : gstInformationCarryAtS S N = 0 ∨ = 3
- four_pow_succ_lt_three_pow_doubleS (N) (hN : 3 ≤ N) : 4^(N+1) < 3^(2N)
- gst_information_bridge_boundS (S A N) (hN) (hA) (hS : S < 4A) : S < 3^(2N) ; gst_information_bridge_nullS (same) : S / 3^(2N) = 0

InformationBadTraceScratch.lean (57) imports InformationDescentScratch
- def GSTBadPairS (C d) : Prop := ¬ (d = 2 ∧ (C = 0 ∨ C = 3))
- gst_bad_trace_forbids_22S (D X) (hD : D < 4) (hbad : ∀ j, GSTBadPairS (gstAffineMulCarryS 4 D X j) (gstDigitS X j)) : ∀ j, ¬ (digit j = 2 ∧ digit (j+1) = 2)
- gst_word_12102_synchronizesS (C) (hC : C < 4) : reading word 1,2,1,0,2 from carry C, one of the vertices (0th, 1st, or 4th) has carry 0 or 3

InformationCarryWordBridgeScratch.lean (119) imports InformationDescentScratch, CarryWordScratch
- gst_shared_information_is_carry_wordS (N D c z T q) (hD : 3 ≤ D) (hA : 4^N = 1 + D*c) (hc : c = 1 + 3z) : gstStripQuotientS (1 + 3D(T % 3^q)) (3D 3^q) (N+1) = gstAffineMulCarryS 4 1 (z + 4^N T) q + 4 * gstAffineMulCarryS (4^N) z T q

InformationStateScratch.lean (137) imports InformationDescentScratch, InformationGeometryScratch
- gst_shared_information_state_exactS (A z T q) : gstAffineMulCarryS (4A) (1+4z) T q = gstAffineMulCarryS 4 1 (z + A T) q + 4 * gstAffineMulCarryS A z T q
- gst_shared_information_state_forwardS (A z T q) : gstAffineMulCarryS (4A) (1+4z) T (q+1) = (gstAffineMulCarryS (4A) (1+4z) T q + (4A) * gstDigitS T q) / 3
- gst_shared_information_bottom_coordinatesS (A z T q) (hD : gstAffineMulCarryS 4 1 (z + A T) q < 4) : S % 4 = D ∧ S / 4 = Z
- gst_shared_information_top_coordinateS (A z T q N) (hA : A = 4^N) (hApos) (hz1 : 1 + 4z < A) : S / A = gstCarryS T q
- gst_parent_digit_from_informationS (A z T q) (hA3 : A % 3 = 1) : gstDigitS (z + A*T) q = (gstAffineMulCarryS A z T q + gstDigitS T q) % 3

InformationQuotientScratch.lean (71) imports InformationDescentScratch
- gst_shared_information_childCarry_is_quotientS (A z T q) (hA) (hz1) : gstCarryS T q = (gstAffineMulCarryS 4 1 (z + A T) q + 4 * gstAffineMulCarryS A z T q) / A
- gst_shared_information_affineCarry_is_remainderS (A z T q) (hA) (hz1) : gstAffineMulCarryS A (1+4z) (4T) q = (same) % A
- gst_prefix_one_perfect_power_energy_factorS (s n) : 4^(3^s) * 4^(3^(s+1) * n) = 4^(3^s * (1 + 3n))

InformationRegenerationScratch.lean (128) imports InformationStateScratch, InformationBadTraceScratch, OriginTransducerScratch
- def GSTSeededBadTraceS (seed R) : Prop := ∀ j, GSTBadPairS (gstAffineMulCarryS 4 seed R j) (gstDigitS R j)
- gst_relative_affine_tail_divS (A Z Y) : (Z + A*Y)/3 = (Z + A*(Y%3))/3 + A*(Y/3)
- gst_relative_affine_emitted_digitS (A Z Y) : (Z + A*Y) % 3 = (Z + A*(Y%3)) % 3
- gst_canonical_information_regeneratesS (Q) (t n childOffset childMul originA A Z) (hrec : Q t (3*(n/3) + n%3) = Q t (n%3) + 3 * originA^(n%3) * Q (t+1) (n/3)) : childOffset + childMul * Q t n = r + 3Y' ∧ Z + A*(...) = e + 3*(Z' + A*Y')
- gst_seeded_bad_trace_regenerates_tailS (D X) (hbad) : GSTSeededBadTraceS (gstAffineMulCarryS 4 D X 1) (X/3)
- gst_child_seed_after_regenerationS (C Y) : gstAffineMulCarryS 4 C Y 1 = gstStepCarryS C (Y%3) ; gst_parent_seed_after_regenerationS (D X) : same
- gst_null_gate_regenerates_seedS (Y) (hd : Y % 3 = 2) : gstAffineMulCarryS 4 0 Y 1 = 2 ; gst_plus_gate_regenerates_seedS (Y) (hd) : gstAffineMulCarryS 4 3 Y 1 = 3

InformationLocalizationScratch.lean (94) imports InformationRegenerationScratch
- gst_seeded_bad_trace_suffixS (D X q) (hbad) : GSTSeededBadTraceS (gstAffineMulCarryS 4 D X q) (X / 3^q)
- gst_seeded_gate_localizesS (C Y q) (hgate) : gate at q becomes position-zero gate with the accumulated carry as seed
- gst_relative_affine_suffixS (A Z Y q) : (Z + A*Y)/3^q = gstAffineMulCarryS A Z Y q + A*(Y / 3^q)
- gst_shared_gate_localizationS (A Z Y D C q) (hgate) (hbad) : bad trace, gate and relative affine form all survive the cut

InformationFluxScratch.lean (131) imports InformationCarryWordBridgeScratch, InformationStateScratch
- gst_shared_information_horizontal_coordinateS (N D c z T q i) (hi : i ≤ N) (hD : 3 ≤ D) (hA : 4^N = 1 + D c) (hc : c = 1 + 3z) : gstInformationCarryAtS S (N-i) = gstStripCarryS r M i
- gst_shared_information_left_endpointS (N D c z T q) (hD : 9 ≤ D) (hA) (hc) : gstStripCarryS r M 0 = gstCarryS T q
- gst_shared_information_right_endpointS (N D c z T q) (hD : 3 ≤ D) (hA) (hc) : gstStripCarryS r M N = gstAffineMulCarryS 4 1 (z + 4^N T) q

InformationForcingScratch.lean (110) imports InformationLocalizationScratch, InformationFluxScratch
- def gstOutputDigitS (C d) := (C + 4*d) % 3
- gst_shared_word_regenerates_exactS (A D Z r) : (D + 4Z + 4Ar)/3 = gstStepCarryS D ((Z + Ar) % 3) + 4*((Z + Ar)/3)
- gst_relative_parent_bad_regeneratesS (A D Z Y) (hbad : GSTSeededBadTraceS D (Z + A*Y)) : GSTSeededBadTraceS D' (Z' + A*(Y/3))
- gst_localized_gate_forcing_stepS (A D Z C Y) (hgate : Y % 3 = 2 ∧ (C = 0 ∨ C = 3)) (hbad) : bad trace regenerates ∧ C' ∈ {2,3} ∧ (D + 4Z + 8A)/3 = D' + 4Z'

InformationIterationScratch.lean (103) imports InformationForcingScratch
- gst_shared_high_regenerates_exactS (A W C r) : (W + A C + 4Ar)/3 = (W + A*gstOutputDigitS C r)/3 + A*gstStepCarryS C r
- gst_shared_high_remainder_ltS (A W C r) (hA) (hW : W < A) : (W + A*gstOutputDigitS C r)/3 < A
- gst_shared_two_endpoint_regeneratesS (A D Z W C r) (hEq : D + 4Z = W + A C) : D' + 4Z' = W' + A C'
- gst_coupled_bad_information_regeneratesS (A D Z W C Y) (hA) (hW) (hEq) (hbad) : bad trace ∧ endpoint equation ∧ W' < A
- gst_child_gate_high_realisationS (C) (hC : C = 0 ∨ C = 3) : gstOutputDigitS C 2 = 2 ∧ gstStepCarryS C 2 ∈ {2,3}
