# GSTFourPowerExactExponentPeriod.lean (88 lines) PASS | imports: GSTFourPowerDirectResidue | set_option maxRecDepth 1000000, maxHeartbeats 20000000 | namespace same | sorry 0 native_decide 0
- private theorem three_pow_succ_gt_one (p : Nat) : 1 < 3^(p+1) [L10]
- theorem pow4_mod_one_iff_three_pow_dvd : ∀ p n : Nat, 4^n % 3^(p+1) = 1 ↔ 3^p ∣ n [L17]
Purpose: the exponent period 3^p modulo 3^(p+1) is EXACT (both directions).

# GSTFourPowerExponentTritObstruction.lean (213 lines) PASS | imports: GSTFourPowerDirectResidue | same opts | namespace same | sorry 0 native_decide 0
- def exponentPrefix (K p : Nat) : Nat := K % 3^p [L11]
- def exponentTrit (K p : Nat) : Nat := K / 3^p % 3 [L14]
- theorem exponent_prefix_trit_decomposition (K p : Nat) : K = exponentPrefix K p + exponentTrit K p * 3^p + 3^(p+1) * ((K / 3^p) / 3) [L18]
- theorem pow4_shared_trit_pair (p m a u : Nat) (ha : a < 3) : let K := m + a * 3^p + 3^(p+1) * u; digit3 (4^K) (p+1) = (digit3 (4^m) (p+1) + a) % 3 ∧ digit3 (4^(K+1)) (p+1) = (digit3 (4^(m+1)) (p+1) + a) % 3 [L38]
- theorem pow4_pair_from_exponent_trit (K p : Nat) : digit3 (4^K) (p+1) = (digit3 (4^(exponentPrefix K p)) (p+1) + exponentTrit K p) % 3 ∧ digit3 (4^(K+1)) (p+1) = (digit3 (4^((exponentPrefix K p)+1)) (p+1) + exponentTrit K p) % 3 [L70]
- theorem shifted_pair_eq_two_iff (d0 d1 a : Nat) (hd0 : d0 < 3) (hd1 : d1 < 3) (ha : a < 3) : ((d0 + a) % 3 = 2 ∧ (d1 + a) % 3 = 2) ↔ (d0 = d1 ∧ a = 2 - d0) [L101]
- theorem row_common_two_iff_prefix_killing_trit (K p : Nat) : (digit3 (4^K) (p+1) = 2 ∧ digit3 (4^(K+1)) (p+1) = 2) ↔ (digit3 (4^(exponentPrefix K p)) (p+1) = digit3 (4^((exponentPrefix K p)+1)) (p+1) ∧ exponentTrit K p = 2 - digit3 (4^(exponentPrefix K p)) (p+1)) [L111]
- theorem pow4_digit_from_exponent_trit (K p : Nat) : digit3 (4^K) (p+1) = (digit3 (4^(exponentPrefix K p)) (p+1) + exponentTrit K p) % 3 [L134]
- theorem equal_prefix_pair_has_killing_trit (p m u : Nat) (heq : digit3 (4^m) (p+1) = digit3 (4^(m+1)) (p+1)) : let d := digit3 (4^m) (p+1); let a := 2 - d; a < 3 ∧ digit3 (4^(m + a * 3^p + 3^(p+1) * u)) (p+1) = 2 ∧ digit3 (4^((m + a * 3^p + 3^(p+1) * u)+1)) (p+1) = 2 [L143]
- theorem no_common_two_exponent_trit_obstruction (K p : Nat) (hNo : ¬ ∃ q, 1 ≤ q ∧ digit3 (4^K) q = 2 ∧ digit3 (4^(K+1)) q = 2) (heq : digit3 (4^(exponentPrefix K p)) (p+1) = digit3 (4^((exponentPrefix K p)+1)) (p+1)) : exponentTrit K p ≠ 2 - digit3 (4^(exponentPrefix K p)) (p+1) [L180]
Purpose: a common-two row p+1 is EQUIVALENT to: prefix-pair equal AND trit = killing trit 2-d. This is the recursive trit-by-trit restriction on a counterexample exponent.
