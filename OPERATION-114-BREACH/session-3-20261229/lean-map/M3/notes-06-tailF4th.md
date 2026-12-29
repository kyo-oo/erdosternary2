# M3 notes 06 — GSTTailFFourthDimension.lean (2332 lines) PASS  imports: GSTGraphV2OmegaWaveLaw, ErdosTernary2
set_option maxRecDepth 1000000, maxHeartbeats 20000000. namespace GSTTailFFourthDimension. opens: GSTCanonicalSevenAxisBridge, GSTFourPowerDirectResidue (lteCoeff ..), GSTGraphV2InfiniteControl, GSTGraphV2HandwrittenOmegaUBlock, GSTGraphV2InfiniteControllerBridge, GST2DMixedEmergence, GSTU2DEventTransport, GSTGraphV2OmegaWaveLaw
Purpose: the "tailF observation chamber" for the second-observer input `four_power_omega_shadow_wave_tailF`; extended observation law, descent blade, diagonal ignition bands, decomposition of the input into two named 3-adic trit primitives, row lattice (levels 27..2187), uniform law, survivor dust, wave engine (cube lift).
Key external: omegaCutWord s core (cut word; 4^(3^s*core) = 1 + 3^(s+1) * omegaCutWord s core via omega_cut_factor), omega_observed_digit, omega_row_level_digit_two, erdos_even_conjecture_iff_tailF, erdos_ternary_2_universal_of_tailF, prefix_slice_digit_exact, digit3_window, omega_cut_word_linear.

§1 EXTENDED OBSERVATION LAW
- tower_observation_digit_two (s core j) (hkill : 2 * 3^j ≤ (omegaCutWord s core) % 3^(j+1)) : digit3 (4^(3^s * core)) (s+1+j) = 2
§2 DESCENT BLADE
- omega_cut_word_stabilizes (s core) : ∃ t, omegaCutWord (s+1) core = omegaCutWord s core + 3^(s+1) * t
- omega_tower_word_mod_stable (s core k) (hk : k ≤ s+1) : (omegaCutWord (s+1) 1 * core) % 3^k = (omegaCutWord s 1 * core) % 3^k
- omega_tower_word_mod_chain (core k) : ∀ s, k-1 ≤ s → (omegaCutWord s 1 * core) % 3^k = (omegaCutWord (k-1) 1 * core) % 3^k
- omega_tower_kill_of_diagonal_two (core k S) (hk1 : 1 ≤ k) (hkS : k ≤ S+1) (hTwo : digit3 (4^(3^(k-1) * core)) (2*k - 1) = 2) : digit3 (4^(3^S * core)) (S + k) = 2
§3 IGNITION (first bands)  [all: digit3 (4^(3^(k-1) * core)) (2*k - 1) = 2]
- omega_diagonal_two_of_mod_nine_one (core) (h : core % 9 = 1)  [k=2; word omegaCutWord 1 1 = 7]
- omega_diagonal_two_of_mod27_thirteen (core % 27 = 13) ; omega_diagonal_two_of_mod27_twentyfive (core % 27 = 25)  [k=3; word 9709]
- omega_tower_digit_two_of_mod_nine_one (core) (h : core % 9 = 1) : ∀ S, 1 ≤ S → digit3 (4^(3^S * core)) (S + 2) = 2
- omega_tower_digit_two_of_mod27_band (core) (h : core % 27 = 13 ∨ core % 27 = 25) : ∀ S, 2 ≤ S → digit3 (4^(3^S * core)) (S + 3) = 2
§3b DEEP IGNITION
- omega_diagonal_two_of_mod81_four / _thirtyfour / _fortynine / _seventy (core % 81 = 4 / 34 / 49 / 70)  [k=4; word omegaCutWord 3 1 = 222399981598543 ≡ 16 mod 81]
- omega_tower_digit_two_of_mod81_band (core) (h : ∈ {4,34,49,70} mod 81) : ∀ S, 3 ≤ S → digit3 (4^(3^S * core)) (S + 4) = 2
- omega_diagonal_two_of_mod243_sixteen / _thirtyone / _sixtyone / _seventysix / _onehundredtwentyfour / _onehundredthirtynine / _onehundredsixtynine / _onehundredeightyfour (core % 243 = 16/31/61/76/124/139/169/184)  [k=5; word omegaCutWord 4 1 ≡ 178 mod 243]
- omega_tower_digit_two_of_mod243_band (core) (h : ∈ that 8-set) : ∀ S, 4 ≤ S → digit3 (4^(3^S * core)) (S + 5) = 2
§4 THE TWO NAMED PRIMITIVES
- def tailF_row_primitive : Prop := ∀ core, 500 < core → ¬ 3 ∣ core → (core % 9 = 1 ∨ core % 9 = 4) → ∃ j, 2 * 3^j ≤ (omegaCutWord 0 core) % 3^(j+1)
- def tailF_tower_primitive : Prop := ∀ s core, 1 ≤ s → ¬ 3 ∣ core → (core % 9 = 4 ∨ core % 9 = 7) → (∀ k, 3 ≤ k → k ≤ s+1 → (omegaCutWord s 1 * core) % 3^k < 2 * 3^(k-1)) → ∃ i, s+2 ≤ i ∧ 2 * 3^i ≤ (omegaCutWord s core) % 3^(i+1)
- tailF_of_row_and_tower (hRow : tailF_row_primitive) (hTower : tailF_tower_primitive) : four_power_omega_shadow_wave_tailF
- even_conjecture_of_row_and_tower (hRow) (hTower) : ∀ K, 8 ≤ K → noTernaryTwo (4^K) = false
- erdos_ternary_2_universal_of_row_and_tower (hRow) (hTower) (n) (hn : 9 ≤ n) : noTernaryTwo (2^n) = false
§5
- tower_dodge_dead_of_mod27_band (s core) (hs : 2 ≤ s) (h : core % 27 = 13 ∨ core % 27 = 25) : ¬ (∀ k, 3 ≤ k → k ≤ s+1 → (omegaCutWord s 1 * core) % 3^k < 2 * 3^(k-1))
§6 ROW LATTICE (cycle laws + fired classes)
- four_pow_mod243 (m) : (4^m) % 243 = (4^(m % 81)) % 243 ; four_pow_mod729 (m) : (4^m) % 729 = (4^(m % 243)) % 729
- four_pow_19_mod81 : (4^19) % 81 = 58 ; four_pow_22_mod81 : = 67 ; four_pow_55_mod243 : = 166 ; _58 : 175 ; _64 : 193 ; _67 : 202 ; four_pow_85_mod729 : 499 ; _91 : 517 ; _112 : 580 ; _163 : 490 ; _175 : 526 ; _190 : 571 ; _202 : 607
- digit3_pow4_pos3_of_class (core c v) (h : core % 27 = c) (hv : (4^c) % 81 = v) (hv2 : v / 27 = 2) : digit3 (4^core) 3 = 2
- digit3_pow4_pos4_of_class (core c v) (h : core % 81 = c) (hv : (4^c) % 243 = v) (hv2 : v / 81 = 2) : digit3 (4^core) 4 = 2
- digit3_pow4_pos5_of_class (core c v) (h : core % 243 = c) (hv : (4^c) % 729 = v) (hv2 : v / 243 = 2) : digit3 (4^core) 5 = 2
§7
- def s0_lattice_fire_class (core) : Prop := core % 27 ∈ {19,22} ∨ core % 81 ∈ {55,58,64,67} ∨ core % 243 ∈ {85,91,112,163,175,190,202}
- s0_lattice_fire (core) (h : s0_lattice_fire_class core) : ∃ p, digit3 (4^core) p = 2
- def tailF_row_survivor_class (core) : Prop := core % 243 ∈ {1,4,10,13,28,31,37,40,82,94,109,118,121,166,172,193,199}
- tailF_row_survivor_of_hard_nonfire (core) (hc14 : core % 9 = 1 ∨ core % 9 = 4) (hf : ¬ s0_lattice_fire_class core) : tailF_row_survivor_class core
- def tailF_row_primitive_mod243 : Prop := ∀ core, 500 < core → ¬ 3 ∣ core → tailF_row_survivor_class core → ∃ j, 2 * 3^j ≤ (omegaCutWord 0 core) % 3^(j+1)
- tailF_row_primitive_mod243_of_row (hRow : tailF_row_primitive) : tailF_row_primitive_mod243
- tailF_of_tower_and_row_mod243 (hTower) (hRowMod : tailF_row_primitive_mod243) : four_power_omega_shadow_wave_tailF
- even_conjecture_of_tower_and_row_mod243 (hTower) (hRowMod) : ∀ K, 8 ≤ K → noTernaryTwo (4^K) = false
- erdos_ternary_2_universal_of_tower_and_row_mod243 (hTower) (hRowMod) (n) (hn : 9 ≤ n) : noTernaryTwo (2^n) = false
§8 LEVEL SIX
- four_pow_mod2187 (m) : (4^m) % 2187 = (4^(m % 729)) % 2187
- four_pow_31_mod2187 : 1795 ; _37 : 1813 ; _118 : 2056 ; _172 : 1489 ; _253 : 1732 ; _256 : 1498 ; _271 : 1543 ; _337 : 1741 ; _352 : 1786 ; _409 : 1471 ; _487 : 1462 ; _490 : 1714 ; _526 : 1579 ; _568 : 1705 ; _607 : 1822 ; _679 : 1552 ; _685 : 1570  [all (4^c) % 2187 = v]
- digit3_pow4_pos6_of_class (core c v) (h : core % 729 = c) (hv : (4^c) % 2187 = v) (hv2 : v / 729 = 2) : digit3 (4^core) 6 = 2
- def s0_lattice_fire_class_mod729 (core) : core % 729 ∈ {31,37,118,172,253,256,271,337,352,409,487,490,526,568,607,679,685}
- s0_lattice_fire_mod729 (core) (h) : ∃ p, digit3 (4^core) p = 2
- def tailF_row_survivor_class_mod729 (core) : core % 729 ∈ 34 classes {1,4,10,13,28,40,82,94,109,121,166,193,199,244,247,274,280,283,325,361,364,415,436,442,496,499,514,517,523,580,595,604,652,658}
- tailF_row_survivor_mod729_of_nonfire (core) (hc14) (hf) (hf6 : ¬ s0_lattice_fire_class_mod729 core) : tailF_row_survivor_class_mod729 core
- def tailF_row_primitive_mod729 ; tailF_row_primitive_mod729_of_mod243 (h : ..mod243) : ..mod729 ; tailF_row_primitive_mod729_of_row (hRow) : ..mod729
- tailF_of_tower_and_row_mod729 (hTower) (hRowMod) : tailF ; even_conjecture_of_tower_and_row_mod729 ; erdos_ternary_2_universal_of_tower_and_row_mod729
§7b LEVEL SEVEN
- four_pow_mod6561 (m) : (4^m) % 6561 = (4^(m % 2187)) % 6561
- 34 value theorems four_pow_<c>_mod6561 : (4^c) % 6561 = v for c ∈ {10,28,199,274,415,442,499,517,652,658,742,769,811,895,1012,1054,1090,1309,1324,1333,1459,1462,1552,1567,1579,1651,1702,1705,1738,1822,1894,1954,1972,1981}
- digit3_pow4_pos7_of_class (core c v) (h : core % 2187 = c) (hv : (4^c) % 6561 = v) (hv2 : v / 2187 = 2) : digit3 (4^core) 7 = 2
- def s0_lattice_fire_class_mod2187 (core) : core % 2187 in that 34-set ; s0_lattice_fire_mod2187 (core) (h) : ∃ p, digit3 (4^core) p = 2
- def tailF_row_survivor_class_mod2187 (core) : core % 2187 ∈ 68 classes {1,4,13,40,82,94,109,121,166,193,244,247,280,283,325,361,364,436,496,514,523,580,595,604,730,733,739,757,823,838,850,922,928,973,976,1003,1009,1093,1144,1165,1171,1225,1228,1243,1246,1252,1381,1387,1468,1471,1486,1498,1540,1624,1657,1732,1741,1783,1819,1873,1900,1957,1975,2038,2053,2062,2110,2116}
- tailF_row_survivor_mod2187_of_nonfire (core) (hc14) (hf) (hf6) (hf7) : tailF_row_survivor_class_mod2187 core
- def tailF_row_primitive_mod2187 ; tailF_row_primitive_mod2187_of_mod729 ; tailF_row_primitive_mod2187_of_row ; tailF_of_tower_and_row_mod2187 (hTower) (hRowMod) : tailF ; even_conjecture_of_tower_and_row_mod2187 ; erdos_ternary_2_universal_of_tower_and_row_mod2187
§9 META-VIEW
- omega_diagonal_two_universal (k core) (hk : 1 ≤ k) (hfire : 2 * 3^(k-1) ≤ (omegaCutWord (k-1) 1 * core) % 3^k) : digit3 (4^(3^(k-1) * core)) (2*k - 1) = 2
- omega_tower_digit_two_universal (k core S) (hk) (hkS : k ≤ S+1) (hfire : same) : digit3 (4^(3^S * core)) (S + k) = 2
- def omega_diagonal_survivor_dust (core) : Prop := ∀ k, 3 ≤ k → (omegaCutWord (k-1) 1 * core) % 3^k < 2 * 3^(k-1)
- omega_diagonal_fire_of_not_dust (core) (h : ¬ omega_diagonal_survivor_dust core) : ∃ k, 3 ≤ k ∧ digit3 (4^(3^(k-1) * core)) (2*k - 1) = 2
- omega_tower_dies_of_not_dust (core) (h : ¬ dust) : ∃ k, 3 ≤ k ∧ ∀ S, k-1 ≤ S → digit3 (4^(3^S * core)) (S + k) = 2
- tailF_tower_primitive_iff_diagonal : tailF_tower_primitive ↔ (same with dodge clause on omegaCutWord (k-1) 1 * core)
- omega_diagonal_two_of_mod_nine_one_from_universal (core) (h : core % 9 = 1) ; omega_diagonal_two_of_mod81_four_from_universal (core) (h : core % 81 = 4)
§7c WAVE ENGINE
- omega_cut_word_mod3 (s core) : omegaCutWord s core % 3 = core % 3
- omega_cut_word_cube_lift_exact (s core) : omegaCutWord (s+1) core = omegaCutWord s core + 3^(s+1) * (W*W + 3^s * (W*W*W))   [W = omegaCutWord s core]
- omega_cut_word_lift_one (s core) (hs : 1 ≤ s) (hfree : core % 3 = 1 ∨ core % 3 = 2) : omegaCutWord (s+1) core % 3^(s+2) = (omegaCutWord s core + 3^(s+1)) % 3^(s+2)
- omega_sheet_window_dichotomy (s core) (hs : 1 ≤ s) (hfree) : (2*3^(s+1) ≤ W % 3^(s+2) ∧ digit3 (4^(3^s * core)) (2*s+2) = 2) ∨ (W % 3^(s+2) < 3^(s+1)) ∨ (3^(s+1) ≤ W % 3^(s+2) ∧ W % 3^(s+2) < 2*3^(s+1) ∧ ∀ S, s+1 ≤ S → digit3 (4^(3^S * core)) (S + (s+2)) = 2)
- omega_window_dodge_escalates (core) (hfree) (hwin : ∀ s, 1 ≤ s → (omegaCutWord s core) % 3^(s+2) < 2 * 3^(s+1)) : ∀ k, 3 ≤ k → 3^(k-1) ≤ (omegaCutWord (k-1) 1 * core) % 3^k
- omega_dust_shape_middle_third (core) (hfree) (hwin) (hdust : ∀ k, 3 ≤ k → (omegaCutWord (k-1) 1 * core) % 3^k < 2 * 3^(k-1)) : ∀ k, 3 ≤ k → 3^(k-1) ≤ (omegaCutWord (k-1) 1 * core) % 3^k ∧ (omegaCutWord (k-1) 1 * core) % 3^k < 2 * 3^(k-1)
