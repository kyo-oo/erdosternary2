# M3 notes 07 — GSTTailFInfiniteRead, GSTTailFOneLane, GSTTailFProof (all PASS)

## GSTTailFInfiniteRead.lean (359) PASS  imports: GSTTailFFourthDimension, GSTGraphV2OmegaWaveLaw
namespace GSTTailFInfiniteRead; set_option maxRecDepth 1000000, maxHeartbeats 20000000
Purpose: read the survivor dust at every level at once; the dust is nonempty at every finite level (immortal), so no finite assembly of level receipts can exhaust it.
- def DustAt (m core) : Prop := ∀ k, 3 ≤ k → k ≤ m → (omegaCutWord (k-1) 1 * core) % 3^k < 2 * 3^(k-1)
- dust_at_all_iff_dust (core) : (∀ m, 3 ≤ m → DustAt m core) ↔ omega_diagonal_survivor_dust core
- dust_child_anatomy (m c) : ∃ q u, u < 3^m ∧ (omegaCutWord m 1 * c) % 3^(m+1) = q * 3^m + u ∧ ∀ j, (omegaCutWord m 1 * (c + j * 3^m)) % 3^(m+1) = ((q + j) % 3) * 3^m + u
- dust_firing_child (m c) : ∃ j < 3, 2 * 3^m ≤ (omegaCutWord m 1 * (c + j * 3^m)) % 3^(m+1)
- dust_child_inherits (m c j k) (hk3 : 3 ≤ k) (hkm : k ≤ m) (hc : DustAt m c) : (omegaCutWord (k-1) 1 * (c + j * 3^m)) % 3^k < 2 * 3^(k-1)
- dust_surviving_child (m c) (hc : DustAt m c) : ∃ j < 3, DustAt (m+1) (c + j * 3^m)
- dust_base_three : DustAt 3 1   (omegaCutWord 2 1 = 9709, 9709 % 27 = 16 < 18)
- dust_immortal : ∀ m, 3 ≤ m → ∃ c, 0 < c ∧ DustAt m c
- dust_blade_eats_one_of_three (m c) : ∃ j < 3, ∀ S, m ≤ S → digit3 (4^(3^S * (c + j * 3^m))) (S + (m+1)) = 2
- the_infinite_read : (immortality) ∧ (firing child) ∧ (surviving child) ∧ (non-dust cores die) ∧ (four_power_omega_shadow_wave_tailF ↔ ∀ K, 8 ≤ K → noTernaryTwo (4^K) = false)

## GSTTailFOneLane.lean (331) PASS  imports: GSTTailFFourthDimension, GSTGraphV2OmegaWaveLaw
namespace GSTTailFOneLane
- one_lane_three_free_decomposition (M) (h : 0 < M) : ∃ s core, M = 3^s * core ∧ ¬ 3 ∣ core
- one_lane_cut_word_one (s) : omegaCutWord s 1 = lteCoeff s
- one_lane_fire_of_mod3_two (s core) (h : core % 3 = 2) : digit3 (4^(3^s * core)) (s+1) = 2
- one_lane_fire_of_tower_mod9_one (s core) (hs : 1 ≤ s) (h : core % 9 = 1) : digit3 (4^(3^s * core)) (s+2) = 2
- one_lane_row2_fire (K) (h : K % 9 = 7) : digit3 (4^K) 2 = 2
- one_lane_complete (K) : (∃ p, digit3 (4^(K+1)) p = 2) ∨ (∃ s core, (K+1) = 3^s * core ∧ ¬ 3 ∣ core ∧ (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) ∧ (∀ i, (omegaCutWord s core) % 3^(i+1) < 2 * 3^i))
- one_lane_certificate_faces (s core) (hfam : core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) (hnever : ∀ i, (omegaCutWord s core) % 3^(i+1) < 2 * 3^i) : (window clause) ∧ (diagonal clause ∀ k, 3 ≤ k → k ≤ s+1 → (omegaCutWord s 1 * core) % 3^k < 2 * 3^(k-1)) ∧ (s = 0 → ∀ j ≥ 2, row clause)
- one_lane_omega_face : (cube lift) ∧ (window dichotomy) ∧ (dust middle third) ∧ (tailF ↔ even statement)
- one_lane_the_whole_construction : (case map) ∧ (certificate faces) ∧ (cube lift) ∧ (dichotomy) ∧ (dust shape) ∧ (floor identity)

## GSTTailFProof.lean (433) PASS  imports: GSTTailFFourthDimension, GSTGraphV2Ontological, GSTGraphV2PowerThreeWaveObservation, ErdosTernary2
namespace GSTTailFProof
- row_observation_law (core j) (hkill : 2 * 3^j ≤ (omegaCutWord 0 core) % 3^(j+1)) : digit3 (4^core) (1 + j) = 2
- tower_observation_law (s core j) (hkill) : digit3 (4^(3^s * core)) (s+1+j) = 2
- observation_law_wave : ∀ K q, HappyCell at (0, 3+q) → (∀ j, ¬ HappyCell at (3, 3+j)) → (0 < graphPhaseWindow (4^K) 0 3 (q+1) ∧ graphPhaseWindow (4^K) 3 3 (q+1) ≤ 0 ∧ width-three conservation ∧ 0 < coupled-U derivative)
- universe_current_happy_iff (C d) (hC : C < 4) (hd : d < 3) : HappyCell C d ↔ 0 < GSTGraphV2Ontological.ontDensity C d
- universe_window_positive_of_happy (E N b q) (hN : 1 ≤ N) (hHappy : HappyCell at (0, b+q)) : 0 < GSTGraphV2Ontological.graphOntWindow E N b (q+1)
- emergent_dimension_stabilizes (s core) : ∃ t, omegaCutWord (s+1) core = omegaCutWord s core + 3^(s+1) * t
- emergent_dimension_descent (core k) : ∀ s, k-1 ≤ s → (omegaCutWord s 1 * core) % 3^k = (omegaCutWord (k-1) 1 * core) % 3^k
- tower_dodge_is_diagonal_dodge (core s k) (hk : k ≤ s+1) : same identity
- emergent_dimension_kill (core k S) (hk1) (hkS) (hTwo) : digit3 (4^(3^S * core)) (S + k) = 2
- hTailF (hClimb : four_power_happy_climb) : four_power_omega_shadow_wave_tailF   [climb subsumes both primitives; shadow package unused]
- new_law_four_pow_mod2187 (m) : (4^m) % 2187 = (4^(m % 729)) % 2187
- hTailF_of_tower_and_row_mod729 (hTower : tailF_tower_primitive) (hRowMod : tailF_row_primitive_mod729) : four_power_omega_shadow_wave_tailF
- hTailF_of_tower_and_row_mod2187 (hTower) (hRowMod : tailF_row_primitive_mod2187) : tailF
- new_law_four_pow_mod6561 (m) : (4^m) % 6561 = (4^(m % 2187)) % 6561
- hTailF_iff_even_conjecture : four_power_omega_shadow_wave_tailF ↔ ∀ K, 8 ≤ K → noTernaryTwo (4^K) = false
- meta_view_all_classes_all_levels : (observation law) ∧ (uniform blade) ∧ (dust boundary) ∧ (floor identity)
- even_conjecture_of_climb (hClimb) : ∀ K, 8 ≤ K → noTernaryTwo (4^K) = false
- wave_engine_cube_lift_law (s core) ; wave_engine_sheet_dichotomy_law (s core) (hs) (hfree) ; wave_engine_dust_shape_law (core) (hfree) (hwin) (hdust) ; wave_engine_all_sheets_one_lane  [receipt forms of the 4th-dimension engine]
