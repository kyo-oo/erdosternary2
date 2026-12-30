# notes 05 (part 2) — GSTGraphV2OmegaWaveLaw.lean lines 1081-1840
§7.7 Ω-second-sheet gate (section with set_option maxHeartbeats 4000000, opened L1070)
- theorem omega_binom_two_mul (core : Nat) : 2 * (core * (core - 1) / 2) = core * (core - 1)
- theorem omega_half_mod9_of_mod9_three (P : Nat) (hP : P % 9 = 3) (hE : 2 * (P / 2) = P) : (P / 2) % 9 = 6
- theorem omega_half_mod9_of_mod9_six (P : Nat) (hP : P % 9 = 6) (hE : 2 * (P / 2) = P) : (P / 2) % 9 = 3
- theorem omega_binom_mod9_four (core : Nat) (hcore : core % 9 = 4) : (core * (core - 1) / 2) % 9 = 6   (binomial trit two)
- theorem omega_binom_mod9_seven (core : Nat) (hcore : core % 9 = 7) : (core * (core - 1) / 2) % 9 = 3   (binomial trit one)
- theorem omega_mul_mod9_six (X Y : Nat) (hX : X % 3 = 1) (hY : Y % 9 = 6) : (X * Y) % 9 = 6
- theorem omega_mul_mod9_three (X Y : Nat) (hX : X % 3 = 1) (hY : Y % 9 = 3) : (X * Y) % 9 = 3
- theorem omega_powmul_mod_cubed (s X : Nat) : (3^(s+1) * X) % 3^(s+3) = (3^(s+1) * (X % 9)) % 3^(s+3)
- theorem omega_cut_word_full3 (s core : Nat) (hs : 1 ≤ s) : omegaCutWord s core % 3^(s+3) = (lteCoeff s * core + 3^(s+1) * lteCoeff s * lteCoeff s * (core * (core - 1) / 2)) % 3^(s+3)   (SECOND-ORDER CUT WORD LAW)
- theorem omega_sheet2_digit (s core : Nat) : digit3 (4^(3^s * core)) (2*s+3) = ((omegaCutWord s core) % 3^(s+3)) / 3^(s+2)
- theorem omega_sheet2_gate_four (s core : Nat) (hs : 1 ≤ s) (hcore : core % 9 = 4) (hq : (lteCoeff s * core) % 3^(s+3) < 3^(s+2)) : digit3 (4^(3^s * core)) (2*s+3) = 2   (FOUR-SHEET +2 SHIFT)
- theorem omega_sheet2_gate_seven (s core : Nat) (hs : 1 ≤ s) (hcore : core % 9 = 7) (hq : 3^(s+2) ≤ (lteCoeff s * core) % 3^(s+3)) (hq2 : (lteCoeff s * core) % 3^(s+3) < 2 * 3^(s+2)) : digit3 (4^(3^s * core)) (2*s+3) = 2   (SEVEN-SHEET +1 SHIFT)
§7.8 exponent-cycle gates (sheet zero rides the base's period; order of 4 mod 3^m is 3^(m-2) from m=3)
- theorem omega_expcycle_period81 (j : Nat) : ((4^27)^j) % 81 = 1
- theorem omega_expcycle_period243 (j : Nat) : ((4^81)^j) % 243 = 1
- theorem omega_expcycle_row3_digit_two (K : Nat) (hK : K % 27 = 19 ∨ K % 27 = 22) : digit3 (4^K) 3 = 2
- theorem omega_expcycle_row4_digit_two_one (K : Nat) (hK : K % 81 = 55 ∨ K % 81 = 64 ∨ K % 81 = 73) : digit3 (4^K) 4 = 2
- theorem omega_expcycle_row4_digit_two_four (K : Nat) (hK : K % 81 = 58 ∨ K % 81 = 67 ∨ K % 81 = 76) : digit3 (4^K) 4 = 2
§7.9 fifth weakening — levels five and six + row-five exponent-cycle gate
- theorem omega_lteCoeff_mod243 (a : Nat) (ha : 4 ≤ a) : lteCoeff a % 243 = 178
- theorem omega_base_mod243 : ∀ a : Nat, 4 ≤ a → (4^(3^a)) % 243 = 1
- theorem omega_geo_mod243 (a core : Nat) (ha : 4 ≤ a) : omegaGeoSum a core % 243 = core % 243
- theorem omega_cut_word_mod243 (a core : Nat) (ha : 4 ≤ a) : omegaCutWord a core % 243 = (178 * core) % 243
- theorem omega_level5_digit (a core : Nat) : digit3 (4^(3^a * core)) (a+5) = (omegaCutWord a core % 243) / 81
- theorem omega_level5_digit_two (a core : Nat) (ha : 4 ≤ a) (hgate : 162 ≤ (178 * core) % 243) : digit3 (4^(3^a * core)) (a+5) = 2
- theorem omega_lteCoeff_mod729 (a : Nat) (ha : 5 ≤ a) : lteCoeff a % 729 = 664
- theorem omega_base_mod729 : ∀ a : Nat, 5 ≤ a → (4^(3^a)) % 729 = 1
- theorem omega_geo_mod729 (a core : Nat) (ha : 5 ≤ a) : omegaGeoSum a core % 729 = core % 729
- theorem omega_cut_word_mod729 (a core : Nat) (ha : 5 ≤ a) : omegaCutWord a core % 729 = (664 * core) % 729
- theorem omega_level6_digit (a core : Nat) : digit3 (4^(3^a * core)) (a+6) = (omegaCutWord a core % 729) / 243
- theorem omega_level6_digit_two (a core : Nat) (ha : 5 ≤ a) (hgate : 486 ≤ (664 * core) % 729) : digit3 (4^(3^a * core)) (a+6) = 2
- theorem omega_expcycle_period729 (j : Nat) : ((4^243)^j) % 729 = 1
- theorem omega_expcycle_row5_digit_two_one (K : Nat) (hK : K % 243 = 91 ∨ K % 243 = 118 ∨ K % 243 = 163 ∨ K % 243 = 190) : digit3 (4^K) 5 = 2
- theorem omega_expcycle_row5_digit_two_four (K : Nat) (hK : K % 243 = 85 ∨ K % 243 = 112 ∨ K % 243 = 175 ∨ K % 243 = 202) : digit3 (4^K) 5 = 2
