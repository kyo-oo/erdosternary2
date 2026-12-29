# M3 notes 10 — GSTWorldtraceArithmetic, GSTWorldtraceMahlerRelativePrecision (PASS)

## GSTWorldtraceArithmetic.lean (1221) PASS  imports: Mathlib, GSTTowerFire, GSTTheActConstruction, GSTFourPowerDirectResidue
set_option maxHeartbeats 2000000, maxRecDepth 20000. namespace GSTWorldtraceArithmetic; opens digit3, CantorianPower, no22_of_digit_two, feedback_fire_of_class, cantorian_dust_mod_729, digit3_eq_of_mod_next
Purpose: "worldtrace" transformation 4^(1+3m) = 4*64^m = 4*(1+63)^m — dust powers as binomial sums; deep rows are explicit polynomials in m; cascade levels six and seven; pair-read fire families; top-split / addition-window descent engine.
§1 binomial ladder
- wt_choose_one (n) : Nat.choose n 1 = n
- one_add_pow_three_term (x j) : ∃ R, (1+x)^j = 1 + j*x + C(j,2) x² + x³ R
- one_add_pow_four_term (x j) : ∃ R, (1+x)^j = 1 + j x + C(j,2) x² + C(j,3) x³ + x⁴ R
- one_add_pow_five_term (x j) : ∃ R, (1+x)^j = 1 + j x + C(j,2) x² + C(j,3) x³ + C(j,4) x⁴ + x⁵ R
§2 transformation
- wt_rebase (m) : 4^(1+3*m) = 4 * 64^m
- wt_quad_mod729 (m) : 4^(1+3*m) ≡ 4 + 252*m + 15876*C(m,2) [MOD 729]
- wt_cubic_mod6561 (m) : 4^(1+3*m) ≡ 4 + 252 m + 15876 C(m,2) + 1000188 C(m,3) [MOD 6561]
- wt_quartic_mod19683 (m) : 4^(1+3*m) ≡ 4 + 252 m + 15876 C(m,2) + 1000188 C(m,3) + 63011844 C(m,4) [MOD 19683]
§3 reads
- wt_row_five_read (m) : digit3 (4^(1+3*m)) 5 = digit3 (4 + 252*m + 15876*C(m,2)) 5
- wt_row_seven_read (m) : digit3 (4^(1+3*m)) 7 = digit3 (cubic blade) 7
- wt_row_eight_read (m) : digit3 (4^(1+3*m)) 8 = digit3 (quartic blade) 8
- wt_quartic_fire_demo : digit3 (4^(1+3*27)) 8 = 2 ; wt_quad_fire_demo : digit3 (4^(1+3*28)) 5 = 2
§4 cascade level six
- fire_of_mod2187 (K r t) (hr : r < 729) (ht : t < 3) (hnoise : (digit3 (4^r) 7 + t) % 3 = 2) (hclass : K % 2187 = r + 729 * t) : digit3 (4^K) 7 = 2
- dust_fire_row_seven (K) (hK : K % 2187 ∈ 32 classes {10,28,199,274,415,442,499,517,652,658,742,769,811,895,1012,1054,1309,1324,1459,1462,1552,1567,1579,1651,1702,1705,1738,1822,1894,1954,1972,1981}) : digit3 (4^K) 7 = 2
- cantorian_dust_mod_2187 (K) (hd : K % 3 = 1) (hc : CantorianPower K) : K % 2187 ∈ 64 classes
- no22_of_cascade_six (K) (h : same 32 classes) : noTernaryTwo (4^K) = false
§5 cascade level seven
- fire_of_mod6561 (K r t) (hr : r < 2187) (ht) (hnoise : (digit3 (4^r) 8 + t) % 3 = 2) (hclass : K % 6561 = r + 2187 * t) : digit3 (4^K) 8 = 2
- dust_fire_row_eight (K) (hK : K % 6561 ∈ 64 classes starting 82,247,580,757,976,1246,1381,...) : digit3 (4^K) 8 = 2
- cantarian_dust_mod_6561 (K) (hd) (hc) : K % 6561 ∈ 128 classes  [name spelled "cantarian"]
- no22_of_cascade_seven (K) (h) : noTernaryTwo (4^K) = false
§6 pair-read fire
- pair_read_formula (T u j) (hj : 1 ≤ j) (hT : 4^T < 3^(j+2)) : digit3 (4^(T + 3^(j+1)*u)) (j+4) = digit3 (4^T * u * GSTTowerFire.c (j+1)) 2
- pair_read_fire (u j) (hj : 4 ≤ j) (hu : u = 1 ∨ u = 4 ∨ u = 7) : digit3 (4^(4 + 3^(j+1)*u)) (j+4) = 2
- no22_of_pair_read (u j) (hj) (hu) : noTernaryTwo (4^(4 + 3^(j+1)*u)) = false
- the_pair_read_receipt : conjunction of the three
§7 general trunk-uniform fire
- digit3_row_two_of_residue (x) (hx : 18 ≤ x % 27) : digit3 x 2 = 2
- pair_residue_mod27 (T u j) (hj : 2 ≤ j) : (4^T * u * GSTTowerFire.c (j+1)) % 27 = (4^T * u * 16) % 27
- pair_read_fire_general (T u j) (hj : 4 ≤ j) (hT : 4^T < 3^(j+2)) (hkill : 18 ≤ (4^T * u * 16) % 27) : digit3 (4^(T + 3^(j+1)*u)) (j+4) = 2
- no22_of_pair_read_general (same hyps) : noTernaryTwo (4^(T + 3^(j+1)*u)) = false
- pair_read_fire_demo_two (j) (hj : 15 ≤ j) : digit3 (4^(13 + 3^(j+1))) (j+4) = 2
- pair_read_fire_demo_three (j) (hj : 11 ≤ j) : digit3 (4^(10 + 3^(j+1)*2)) (j+4) = 2
- the_general_fire_receipt : conjunction
§8 top split / addition window
- top_split (K H) (hK : K < 3^(H+1)) : ∃ Y, 4^K = 4^(K % 3^H) + 3^(H+1) * ((K / 3^H) * GSTTowerFire.c H * 4^(K % 3^H) + 3^(H+1) * Y)
- window_congr (K H r) (hK) (hr : r + 1 ≤ 2*H+2) : digit3 (4^K) r = digit3 (4^(K % 3^H) + 3^(H+1) * ((K / 3^H) * c H * 4^(K % 3^H))) r
- window_row_two (K H) (hH : 1 ≤ H) (hK) : digit3 (4^K) (H+2) = (digit3 (4^(K % 3^H)) (H+2) + ((K / 3^H) * c H * 4^(K % 3^H)) / 3 % 3 + (digit3 (4^(K % 3^H)) (H+1) + K / 3^H) / 3) % 3
- the_descent_engine_receipt : conjunction
§9 dust window laws
- four_pow_mod9 (r) : 4^r % 9 = 4^(r % 3) % 9
- dust_branch_mod9 (t trunk H) (hH : 1 ≤ H) (htr : trunk % 3 = 1) (ht : t < 3) : (t * c H * 4^trunk) % 9 = t
- window_row_two_dust (K H) (hH) (hK) (hdust : K % 3 = 1) : digit3 (4^K) (H+2) = (digit3 (4^(K % 3^H)) (H+2) + (digit3 (4^(K % 3^H)) (H+1) + K / 3^H) / 3) % 3
- window_reduce (A X H s) : digit3 (A + 3^(H+1) * X) (H+1+s) = digit3 (A + 3^(H+1) * (X % 3^(s+1))) (H+1+s)
- the_dust_window_receipt ; the_worldtrace_receipt ; the_worldtrace_receipt_seven (big conjunctions)

## GSTWorldtraceMahlerRelativePrecision.lean (250) PASS  imports: ErdosTernary2, GSTGhostRayExclusion, GSTClimbInfiniteFamily, GSTTheAct
set_option maxHeartbeats 20000000, maxRecDepth 20000. namespace GSTWorldtraceMahler
- def worldtraceHead (u) := (GSTTowerFire.c 1 * u) % 9
- def worldtraceWitness (u s) : ℤ := 2 * u * (4^(3^s) - 1) - (6 * worldtraceHead u - 27) * 3^s
- def RelativeLock (u) : Prop := ∀ q, ∃ S, ∀ s ≥ S, (3:ℤ)^(s+q) ∣ worldtraceWitness u s
- def MahlerSharp : Prop := ¬ ∃ a u, (a < 9 ∧ ¬ 3 ∣ a) ∧ ¬ 3 ∣ u ∧ ∀ q, ∃ S, ∀ s ≥ S, 3^(s+q) ∣ 2u(4^(3^s) - 1) - (6a - 27) 3^s     [THE NAMED SLOT 1]
- def ResidualGhostCompression : Prop := ∀ K sigma u, 500 < K → K = 3^sigma * u → ¬ 3 ∣ u → CantorianPower K → GhostRay u
- def WorldtraceScaledCompression : Prop := ∀ K sigma u, 500 < K → K = 3^sigma * u → ¬ 3 ∣ u → CantorianPower K → RelativeLock u     [THE NAMED SLOT 2]
- structure WorldtraceMahlerTheory : Prop (mahler : MahlerSharp ; compression : WorldtraceScaledCompression)
- worldtraceWitness_factor (u s) : worldtraceWitness u s = 3^(s+1) * (2 u c s - 2 worldtraceHead u + 9)
- worldtraceWitness_baseline (u s) : 3^(s+1) ∣ worldtraceWitness u s
- ghost_implies_relative_lock (u) (hg : GhostRay u) : RelativeLock u
- scaled_compression_of_residual_ghost (H : ResidualGhostCompression) : WorldtraceScaledCompression
- worldtraceHead_admissible (u) (hu : ¬ 3 ∣ u) : worldtraceHead u < 9 ∧ ¬ 3 ∣ worldtraceHead u
- mahler_excludes_relative_lock (H : MahlerSharp) (u) (hu) : ¬ RelativeLock u
- worldtrace_mahler_fracture (H) (u) (hu) : ∃ q, ∀ S, ∃ s ≥ S, ¬ 3^(s+q) ∣ worldtraceWitness u s
- worldtrace_mahler_fracture_ge_two (H) (u) (hu) : same with 2 ≤ q
- worldtrace_mahler_extinction (H : MahlerSharp) (HC : WorldtraceScaledCompression) : ∀ K, 500 < K → ¬ CantorianPower K
- worldtrace_mahler_no_cantorian (H) (HC) : ¬ ∃ K, 8 ≤ K ∧ CantorianPower K   (K ≤ 500 by modular_check_base)
- worldtrace_mahler_kill_all (H) (HC) : ∀ K, 8 ≤ K → ∃ p, digit3 (4^K) p = 2
- structure WorldtraceMahlerCrown : Prop (noCantorian, killAll, theAct, tailF, fullErdos, controller)
- worldtrace_mahler_relative_precision_crown (T : WorldtraceMahlerTheory) : WorldtraceMahlerCrown
- worldtrace_mahler_crown_of_residual_ghost (H : MahlerSharp) (HC : ResidualGhostCompression) : WorldtraceMahlerCrown
