# GSTGraphV2CanonicalNWave.lean (133 lines) PASS | imports: GSTGraphV2CanonicalEscape, GSTGraphV2CanonicalSheetTranslation, GSTGraphV2CanonicalPhaseWaveProbe | set_option maxRecDepth 1000000, maxHeartbeats 20000000 | namespace same | sorry 0 native_decide 0
- def nWaveShift (s n K : Nat) : Nat := uPhaseShift (s+1) n K [L19]
- def nWaveEnergy (s n K : Nat) : Nat := uTailEnergy (s+1) n K [L23]
- theorem canonical_n_wave_physical (s n K x p : Nat) : (graph (canonicalEnergy s n) x p).seven.carry = (graph (nWaveEnergy s n K) (nWaveShift s n K + x) p).seven.carry ∧ digit likewise [L27]
- theorem canonical_n_wave_happy_iff (s n K x p : Nat) : HappyCell (graph (canonicalEnergy s n) x p) .. ↔ HappyCell (graph (nWaveEnergy s n K) (nWaveShift s n K + x) p) .. [L37]
- theorem canonical_n_wave_bad_trace_iff (s n K x b : Nat) : (∀ j, ¬ HappyCell (graph (canonicalEnergy s n) x (b+j)) ..) ↔ (∀ j, ¬ HappyCell (graph (nWaveEnergy s n K) (nWaveShift s n K + x) (b+j)) ..) [L50]
- theorem canonical_n_wave_strip_packet_iff (s n K x b q : Nat) : (HappyCell at x,(b+q) ∧ ∀ j, ¬ HappyCell at (x + canonicalWidth s),(b+j)) on canonicalEnergy ↔ same packet on nWaveEnergy with shift [L66]
- theorem canonical_n_wave_terminal_energy (s n K : Nat) (hK : n / 3^K = 0) : nWaveEnergy s n K = 1 [L96]
- theorem canonical_n_wave_terminal_strip_packet_iff (s n K x b q : Nat) (hK : n / 3^K = 0) : the strip packet on canonicalEnergy ↔ the same packet on graph 1 at shift nWaveShift s n K + x [L104]
Purpose: the collision packet (Happy gate at x + all-bad boundary at x+width) is transported through any number of origin-strip layers; at an exhausting cutoff it is a shifted strip of the unit-energy graph.

# GSTGraphV2CanonicalPhaseSteering.lean (150 lines + no trailing newline) PASS | imports: GSTGraphV2CanonicalRenormalization, GSTGraphV2CanonicalDescentOntology | set_option maxRecDepth 1000000, maxHeartbeats 10000000 | namespace same | sorry 0 native_decide 0
- theorem lteCoeff_mod9_seven_of_one_le : ∀ s : Nat, 1 ≤ s → lteCoeff s % 9 = 7 [L20]  (lteCoeff = GSTCanonicalTailLTE.lteCoeff)
- theorem prefixOffset_mod3_two (s : Nat) (hs : 1 ≤ s) : prefixOffset s % 3 = 2 [L48]
- theorem canonicalTail_mod3_origin (r n : Nat) : canonicalTail r n % 3 = n % 3 [L65]
- theorem canonical_right_digit_cut_phase (s n : Nat) (hs : 1 ≤ s) : (graph (canonicalEnergy s n) (canonicalWidth s) (s+2)).seven.digit = (2 + n % 3) % 3 [L81]
- theorem canonical_right_phase_zero_next_seed (s n : Nat) (hs : 1 ≤ s) (ha : n % 3 = 0) : (graph (canonicalEnergy s n) (canonicalWidth s) (s+3)).seven.carry = 3 [L98]
- theorem canonical_right_phase_one_next_seed (s n) (hs) (ha : n % 3 = 1) : (graph .. (s+3)).seven.carry = 0 [L113]
- theorem canonical_right_phase_two_next_seed (s n) (hs) (ha : n % 3 = 2) : (graph .. (s+3)).seven.carry = 1 [L128]
Purpose: the origin trit n mod 3 steers the right-edge digit (2 + n mod 3) and the next right seed (3, 0, 1).

# GSTGraphV2CanonicalPhaseWaveProbe.lean (190 lines) PASS | imports: GSTGraphV2CanonicalPhaseSteering | set_option maxRecDepth 1000000, maxHeartbeats 20000000 | namespace same | sorry 0 native_decide 0
- theorem canonicalTail_zero_exact (r : Nat) : canonicalTail r 0 = 0 [L17]
- theorem canonicalTail_succ_exact (r n : Nat) : canonicalTail r (n+1) = canonicalTail r n + 4^(n * 3^r) * canonicalTail r 1 [L26]
- theorem pow4_canonical_multiple_mod9_one (r n : Nat) (hr : 1 ≤ r) : 4^(n * 3^r) % 9 = 1 [L36]
- theorem canonicalTail_mod9_linear (r n : Nat) (hr : 1 ≤ r) : canonicalTail r n % 9 = (7*n) % 9 [L50]
- theorem lteCoeff_mod27_sixteen_of_two_le : ∀ r : Nat, 2 ≤ r → lteCoeff r % 27 = 16 [L68]
- theorem prefixOffset_mod9_five (s : Nat) (hs : 2 ≤ s) : prefixOffset s % 9 = 5 [L102]
- theorem canonical_parent_tail_mod9 (s n : Nat) (hs : 2 ≤ s) : (prefixOffset s + 4^(3^s) * canonicalTail (s+1) n) % 9 = (5 + 7*n) % 9 [L121]
- theorem canonical_parent_mod9_three_happy (s n : Nat) (hs : 2 ≤ s) (hn : n % 9 = 3) : SeedHappy 1 1 (prefixOffset s + 4^(3^s) * canonicalTail (s+1) n) 1 [L135]
- theorem canonical_parent_mod9_four_happy (s n) (hs) (hn : n % 9 = 4) : SeedHappy 1 1 (parent tail) 1 [L153]
- theorem canonical_parent_bad_forbids_mod9_three_four (s n : Nat) (hs : 2 ≤ s) (hBad : ∀ j, ¬ SeedHappy 1 1 (parent tail) j) : n % 9 ≠ 3 ∧ n % 9 ≠ 4 [L171]
Purpose: second ternary layer of the phase wave: parent tail ≡ 5 + 7n mod 9; an all-bad parent excludes origin residues 3 and 4 mod 9.
