# GSTFourPowerDirectNo22.lean (109 lines) PASS | imports: GSTFourPowerDirectAdditionCarry | set_option maxRecDepth 1000000, maxHeartbeats 20000000 | namespace same | sorry 0 native_decide 0
- theorem next_binary_zero_after_two_iff (prev bit : Nat) (hprev : prev < 3) (hbit : bit < 2) : (2 + prev + bit) / 3 = 0 ↔ (prev = 0 ∧ bit = 0) [L13]
- theorem source_two_forces_next_binary_one_of_no_common (R p : Nat) (hp : 1 ≤ p) (hNo : ¬ ∃ q, 1 ≤ q ∧ digit3 R q = 2 ∧ digit3 (4*R) q = 2) (h2 : digit3 R p = 2) : binaryCarry R (p+1) = 1 [L21]
- theorem no_common_forbids_source_22 (R p) (hp : 1 ≤ p) (hNo : same) (h2 : digit3 R p = 2) : digit3 R (p+1) ≠ 2 [L50]
- theorem no_common_pow4_forbids_positive_22 (K p) (hp : 1 ≤ p) (hNo : ¬ ∃ q, 1 ≤ q ∧ digit3 (4^K) q = 2 ∧ digit3 (4^(K+1)) q = 2) : ¬ (digit3 (4^K) p = 2 ∧ digit3 (4^K) (p+1) = 2) [L68]
- theorem no_common_pow4_forbids_all_22 (K) (hNo : same) : ∀ p, ¬ (digit3 (4^K) p = 2 ∧ digit3 (4^K) (p+1) = 2) [L86]  (row 0 is 1)
Purpose: a power with no common-two row has no `22` block anywhere; each of its 2-digits forces the next binary carry bit to be 1.
