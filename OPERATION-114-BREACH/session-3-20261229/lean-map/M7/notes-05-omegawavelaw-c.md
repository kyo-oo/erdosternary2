# notes 05 (part 3) — GSTGraphV2OmegaWaveLaw.lean lines 1841-3042 (END). `end` of section L2175; `end GSTGraphV2OmegaWaveLaw` L3025; one root-level theorem L3032.
- theorem omega_four_pow_243_mod_2187 : (4^243) % 2187 = 730
- theorem omega_four_pow_729_mod_2187 : (4^729) % 2187 = 1
- theorem omega_expcycle_period2187 (j : Nat) : ((4^729)^j) % 2187 = 1
- theorem omega_lteCoeff_mod2187 (a : Nat) (ha : 6 ≤ a) : lteCoeff a % 2187 = 664
- theorem omega_base_mod2187 : ∀ a : Nat, 6 ≤ a → (4^(3^a)) % 2187 = 1
- theorem omega_geo_mod2187 (a core : Nat) (ha : 6 ≤ a) : omegaGeoSum a core % 2187 = core % 2187
- theorem omega_cut_word_mod2187 (a core : Nat) (ha : 6 ≤ a) : omegaCutWord a core % 2187 = (664 * core) % 2187
- theorem omega_level7_digit (a core : Nat) : digit3 (4^(3^a * core)) (a+7) = (omegaCutWord a core % 2187) / 729
- theorem omega_level7_digit_two (a core : Nat) (ha : 6 ≤ a) (hgate : 1458 ≤ (664 * core) % 2187) : digit3 (4^(3^a * core)) (a+7) = 2
- theorem omega_expcycle_row6_digit_two_one (K : Nat) (hK : K % 729 = 37 ∨ 172 ∨ 253 ∨ 271 ∨ 352 ∨ 487 ∨ 568 ∨ 685) : digit3 (4^K) 6 = 2
- theorem omega_expcycle_row6_digit_two_four (K : Nat) (hK : K % 729 = 31 ∨ 256 ∨ 337 ∨ 409 ∨ 490 ∨ 526 ∨ 607 ∨ 679) : digit3 (4^K) 6 = 2
Ω-shadow tail family (all OPEN residual inputs; "kernel base" = 500):
- def omegaShadowTail2 (K : Nat) : Prop := ∃ s core : Nat, K = 3^s * core ∧ ¬ 3 ∣ core ∧ (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) ∧ (2 ≤ s → core % 27 ≠ 13 ∧ core % 27 ≠ 25) ∧ (3 ≤ s → (16 * core) % 81 < 54) ∧ ((omegaCutWord s core) % 3^(s+2) < 2 * 3^(s+1))
- def four_power_omega_shadow_wave_tail2 : Prop := ∀ K : Nat, 500 < K → omegaShadowTail2 K → ∃ p : Nat, digit3 (4^K) p = 2
- def omegaShadowTail (K : Nat) : Prop := (shadow ∧ (2 ≤ s → core % 27 ≠ 13 ∧ core % 27 ≠ 25))
- def four_power_omega_shadow_wave_tail : Prop := ∀ K : Nat, 500 < K → omegaShadowTail K → ∃ p : Nat, digit3 (4^K) p = 2
- def omegaShadowTail3 (K : Nat) : Prop := shadow ∧ level3 dodge ∧ sheet-gate dodge ∧ second-sheet dodges (four-sheet: 3^(s+2) ≤ (lteCoeff s * core) % 3^(s+3); seven-sheet: outside middle third) ∧ sheet-zero exponent-cycle dodges (core%27≠19, %81≠55,64,73 for 1-sheet; %27≠22, %81≠58,67,76 for 4-sheet)
- def four_power_omega_shadow_wave_tail3 : Prop := ∀ K : Nat, 500 < K → omegaShadowTail3 K → ∃ p : Nat, digit3 (4^K) p = 2
- def omegaShadowTail4 (K : Nat) : Prop := Tail3 ∧ (4 ≤ s → (178 * core) % 243 < 162) ∧ (5 ≤ s → (664 * core) % 729 < 486) ∧ (s = 0 → core % 243 ∉ {85,91,112,118,163,175,190,202})
- def four_power_omega_shadow_wave_tail4 : Prop := ∀ K : Nat, 500 < K → omegaShadowTail4 K → ∃ p : Nat, digit3 (4^K) p = 2
- def omegaShadowTail5 (K : Nat) : Prop := Tail4 ∧ (6 ≤ s → (664 * core) % 2187 < 1458) ∧ (s = 0 → core % 729 ∉ {31,37,172,253,256,271,337,352,409,487,490,526,568,607,679,685})
- def four_power_omega_shadow_wave_tail5 : Prop := ∀ K : Nat, 500 < K → omegaShadowTail5 K → ∃ p : Nat, digit3 (4^K) p = 2
- def four_power_omega_shadow_wave_closed : Prop := four_power_omega_shadow_wave   (alias; "the closed target IS the Ω-shadow wave")
§7.10 tripling-cube law (cross-sheet digit transfer)
- theorem omega_tripling_cut_word (s core : Nat) : omegaCutWord (s+1) core = omegaCutWord s core + 3^(s+1) * (omegaCutWord s core)^2 + 3^(2*s+1) * (omegaCutWord s core)^3
- theorem omega_tripling_digit_transfer (s core : Nat) (hs : 1 ≤ s) (hcore : core % 3 = 1) : digit3 (4^(3^(s+1) * core)) (2*s+3) = (digit3 (4^(3^s * core)) (2*s+2) + 1) % 3
- theorem omega_tripling_gate (s core : Nat) (hs : 1 ≤ s) (hcore : core % 3 = 1) (hparent : digit3 (4^(3^s * core)) (2*s+2) = 1) : digit3 (4^(3^(s+1) * core)) (2*s+3) = 2
- theorem omega_tripling_child_digit_two (s core : Nat) (hs : 1 ≤ s) (hcore : core % 3 = 1) (hparent : digit3 (4^(3^s * core)) (2*s+2) = 1) : ∃ p : Nat, digit3 (4^(3^(s+1) * core)) p = 2
§7.11 infinite-controller chokehold
- theorem graph_column_digit_exact (E t p : Nat) : (graph E t p).seven.digit = digit3 (4^t * E) p   (rfl)
- theorem graph_column_carry_exact (E t p : Nat) : (graph E t p).seven.carry = carry4 (4^t * E) p   (rfl)
- theorem graph_pure_power_digit_exact (K p : Nat) : (graph 1 K p).seven.digit = digit3 (4^K) p
- theorem graph_pure_power_carry_exact (K p : Nat) : (graph 1 K p).seven.carry = carry4 (4^K) p
- theorem omega_shadow_wave_graph (hClosed : four_power_omega_shadow_wave_closed) (K : Nat) (hK : 8 ≤ K) (hS : omegaShadow K) : ∃ p : Nat, (graph 1 K p).seven.digit = 2
- theorem omega_digit_two_cases_graph (K : Nat) (hK : 8 ≤ K) : omegaShadow K ∨ ∃ p : Nat, (graph 1 K p).seven.digit = 2
- theorem controller_parent_digit_wave (hClosed) (K : Nat) (hK : 8 ≤ K) (hS : omegaShadow K) : ∃ q : Nat, ((graphCoupledState 1 K q).parentOffset + 4^K * ((graphCoupledState 1 K q).childTail % 3)) % 3 = 2
- theorem omega_tripling_graph_digit_transfer (s core : Nat) (hs : 1 ≤ s) (hcore : core % 3 = 1) : (graph 1 (3^(s+1) * core) (2*s+3)).seven.digit = ((graph 1 (3^s * core) (2*s+2)).seven.digit + 1) % 3
- theorem graph_column_parity_energy (n : Nat) : 4^(n/2) * (1 + n % 2) = 2^n
- theorem omega_small_digit_two (K : Nat) (hK5 : 5 ≤ K) (hK7 : K ≤ 7) : ∃ p : Nat, digit3 (4^K) p = 2   (interval_cases + decide; 1024 = 1101221_3, 4096 = 12121201_3, 16384 = 211110211_3)
- theorem infinite_graph_ternary_two_chokehold (hClosed : four_power_omega_shadow_wave_closed) (n : Nat) (hn : 9 ≤ n) : ∃ p : Nat, (graph (1 + n % 2) (n / 2) p).seven.digit = 2   (odd wing row 0 by pow4_mod3_one; even wing by coverage)
- theorem infinite_graph_chokehold_envelope (hClosed) (n : Nat) (hn : 9 ≤ n) : (∀ p : Nat, outDigit (graph (1 + n % 2) (n / 2) p).seven.carry (graph (1 + n % 2) (n / 2) p).seven.digit = (graph (1 + n % 2) (n / 2 + 1) p).seven.digit ∧ nextCarry (graph (1 + n % 2) (n / 2) p).seven.carry (graph (1 + n % 2) (n / 2) p).seven.digit = (graph (1 + n % 2) (n / 2) (p+1)).seven.carry) ∧ ∃ p : Nat, (graph (1 + n % 2) (n / 2) p).seven.digit = 2
§7.13 observer layer (one law, all generations)
- theorem omega_cut_word_linear (s core : Nat) : ∃ t : Nat, omegaCutWord s core = omegaCutWord s 1 * core + 3^(s+1) * t   (CUT-WORD LINEARITY LAW)
- theorem omega_observed_digit (s core k : Nat) (hk : 1 ≤ k) (hks : k ≤ s+1) : digit3 (4^(3^s * core)) (s + k) = ((omegaCutWord s 1 * core) % 3^k) / 3^(k-1)   (THE OBSERVER LAW)
- theorem omega_tower_level_digit_two (s core k : Nat) (hk : 3 ≤ k) (hks : k ≤ s+1) (hg : 2 * 3^(k-1) ≤ (omegaCutWord s 1 * core) % 3^k) : digit3 (4^(3^s * core)) (s + k) = 2   (UNIFORM TOWER GATE)
- def omegaShadowTailE (K : Nat) : Prop := shadow ∧ sheet-gate dodge ∧ second-sheet dodges ∧ sheet-zero row-3..6 exclusion lists ∧ (∀ k : Nat, 3 ≤ k → k ≤ s+1 → (omegaCutWord s 1 * core) % 3^k < 2 * 3^(k-1))
- def four_power_omega_shadow_wave_tailE : Prop := ∀ K : Nat, 500 < K → omegaShadowTailE K → ∃ p : Nat, digit3 (4^K) p = 2
§7.14 second observer layer (one law, all rows)
- theorem omega_row_level_digit_two (core : Nat) (j : Nat) (hkill : 2 * 3^j ≤ (omegaCutWord 0 core) % 3^(j+1)) : digit3 (4^core) (1 + j) = 2   (UNIFORM ROW LAW; omegaCutWord 0 core = (4^core - 1)/3)
- def omegaShadowTailF (K : Nat) : Prop := shadow ∧ sheet-gate dodge ∧ second-sheet dodges ∧ (s = 0 → ∀ j : Nat, 2 ≤ j → (omegaCutWord 0 core) % 3^(j+1) < 2 * 3^j) ∧ (∀ k : Nat, 3 ≤ k → k ≤ s+1 → (omegaCutWord s 1 * core) % 3^k < 2 * 3^(k-1))
- def four_power_omega_shadow_wave_tailF : Prop := ∀ K : Nat, 500 < K → omegaShadowTailF K → ∃ p : Nat, digit3 (4^K) p = 2
ROOT LEVEL (outside namespace):
- theorem gst_four_power_creation_certificate_of_omega_cut (K : Nat) (hK : GSTGraphV2OmegaWaveLaw.omegaClassTwo K) : ∃ p : Nat, 1 ≤ p ∧ (4^K) / 3^p % 3 = 2 ∧ ((4 * ((4^K) % 3^p)) / 3^p % 3 = 0 ∨ ((4 * ((4^K) % 3^p)) / 3^p % 3 = 1 ∧ (4^K) / 3^(p+1) % 3 = 2))   ("monolith transplant route")
#check / #print axioms blocks at L524-548, 2651-2763, 2927-2936, 3018-3023, 3042.
