# M3 notes 08 — GSTTheAct, GSTTheActConstruction, GSTTowerAxis, GSTTowerFire (all PASS)

## GSTTheAct.lean (147) PASS  imports: Mathlib, GSTInfiniteFourPowerNavigation, GSTTailFProof, GSTClimbTruthValue, GSTCanonicalTailLTE, GSTFinalPurePowerResidueTransplant
namespace GSTTheAct; open GSTCanonicalSevenAxisBridge (digit3)
- def the_act : Prop := ∀ K : Nat, 8 ≤ K → noTernaryTwo (4^K) = false
- the_act_iff_hTailF : the_act ↔ GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF   [erdos_even_conjecture_iff_tailF]
- the_act_of_full_erdos (hFull : ∀ n, 9 ≤ n → noTernaryTwo (2^n) = false) : the_act
- hTailF_of_full_erdos (hFull) : four_power_omega_shadow_wave_tailF
- full_erdos_of_the_act (h : the_act) : ∀ n, 9 ≤ n → noTernaryTwo (2^n) = false   (odd half green: erdos_ternary_2_conjecture_odd; K=5,6,7 by no22_four_pow_five/six/seven)
- the_act_iff_full_erdos : the_act ↔ (∀ n, 9 ≤ n → noTernaryTwo (2^n) = false)
- climb_gives_the_act (hClimb : four_power_happy_climb) : the_act := GSTClimbTruthValue.climb_implies_erdos hClimb
- front_law (v) (a) : digit3 (4^(3^v * a)) (v + 1) = a % 3

## GSTTheActConstruction.lean (545) PASS  imports: Mathlib, GSTClimbInfiniteFamily, GSTCanonicalTailLTE
namespace GSTTheActConstruction; open GSTClimbInfiniteFamily (CantorianPower prefaced_window_full dust_fire_row_two/three/four no22_of_digit_two pow4_mod3 the_act_iff_no_cantorian)
Purpose: the "feedback read": digit (j+1) of 4^K = digit (j+1) of 4^(K mod 3^j) + digit j of K (mod 3) — the repo's odometer/self-read law; the act as tree-escape; uniform kill engine; cascade levels four and five; Cantorian dust pinned mod 9/27/81/243/729.
- self_read (K j) : digit3 (4^K) (j + 1) = (digit3 (4^(K % 3^j)) (j + 1) + digit3 K j) % 3
- row_one_read (K) : digit3 (4^K) 1 = K % 3
- row_one_kill (K) (h : K % 3 = 2) : digit3 (4^K) 1 = 2
- cantorian_iff_feedback (K) : CantorianPower K ↔ ∀ j, (digit3 (4^(K % 3^j)) (j + 1) + digit3 K j) % 3 ≠ 2
- the_act_iff_feedback : GSTTheAct.the_act ↔ ∀ K, 8 ≤ K → ∃ j, (digit3 (4^(K % 3^j)) (j + 1) + digit3 K j) % 3 = 2
- prefix_unpack (K j r t) (hr : r < 3^j) (ht : t < 3) (hK : K % 3^(j+1) = r + 3^j * t) : K % 3^j = r ∧ digit3 K j = t
- feedback_fire_of_class (j r t K) (hr : r < 3^j) (ht : t < 3) (hnoise : (digit3 (4^r) (j + 1) + t) % 3 = 2) (hK : K % 3^(j+1) = r + 3^j * t) : digit3 (4^K) (j + 1) = 2
- fire_of_mod243 (K r t) (hr : r < 81) (ht) (hnoise : (digit3 (4^r) 5 + t) % 3 = 2) (hclass : K % 243 = r + 81 * t) : digit3 (4^K) 5 = 2
- dust_fire_row_five (K) (hK : K % 243 ∈ {85,91,112,118,163,175,190,202}) : digit3 (4^K) 5 = 2
- no22_of_cascade_four (K) (h : same classes) : noTernaryTwo (4^K) = false
- cantorian_dust_mod_9 (K) (hd : K % 3 = 1) (hc : CantorianPower K) : K % 9 = 1 ∨ K % 9 = 4
- cantorian_dust_mod_27 (K) (hd) (hc) : K % 27 ∈ {1,4,10,13}
- cantorian_dust_mod_81 (K) (hd) (hc) : K % 81 ∈ {1,4,10,13,28,31,37,40}
- cantorian_dust_mod_243 (K) (hd) (hc) : K % 243 ∈ {1,4,10,13,28,31,37,40,82,94,109,121,166,172,193,199} (16 nodes)
- noise_window_law (r j) (h : 4^r < 3^(j+1)) : digit3 (4^r) (j + 1) = 0
- unique_dead_child (r j) : ∃! t, t < 3 ∧ (digit3 (4^r) (j + 1) + t) % 3 = 2
- fire_of_mod729 (K r t) (hr : r < 243) (ht) (hnoise : (digit3 (4^r) 6 + t) % 3 = 2) (hclass : K % 729 = r + 243 * t) : digit3 (4^K) 6 = 2
- dust_fire_row_six (K) (hK : K % 729 ∈ {31,37,172,253,256,271,337,352,409,487,490,526,568,607,679,685}) : digit3 (4^K) 6 = 2
- no22_of_cascade_five (K) (h) : noTernaryTwo (4^K) = false
- cantorian_dust_mod_729 (K) (hd) (hc) : K % 729 ∈ 32 classes {1,4,10,13,28,40,82,94,109,121,166,193,199,244,247,274,280,283,325,364,415,436,442,496,499,514,517,523,580,595,652,658}
- the_level_five_receipt : conjunction of (window law, unique dead child, row-six fires, kills, dust map mod 729)
- hTailF_of_feedback (h : ∀ K, 8 ≤ K → ∃ j, (digit3 (4^(K % 3^j)) (j + 1) + digit3 K j) % 3 = 2) : four_power_omega_shadow_wave_tailF
- the_construction_receipt : conjunction of (self_read, act iff feedback, socket, row-five fires, dust mod 243, kills)

## GSTTowerFire.lean (255) PASS  imports: Mathlib, GSTBladeWave   (set_option maxHeartbeats 400000)
namespace GSTTowerFire; open GSTCanonicalSevenAxisBridge (digit3), GSTBladeWave (digit3_mod_pow)
- def c (n) : Nat := (4^(3^n) - 1) / 3^(n+1)
- c_zero : c 0 = 1
- four_pow_three_pow_eq (n) : 4^(3^n) = 1 + 3^(n+1) * c n
- c_succ_eq (n) : c (n+1) = c n + 3^(n+1) * (c n * c n + 3^n * (c n * c n * c n))
- c_mod3 (n) : c n % 3 = 1
- c_mod9_all (n) (h : 1 ≤ n) : c n % 9 = 7 ; c_mod9 (n) (hn : 1 ≤ n) : c n % 9 = 7
- c_mod81_all (n) (h : 3 ≤ n) : c n % 81 = 16 ; c_mod81 (n) (hn : 3 ≤ n) : c n % 81 = 16
- div_add_lt (k q s) (hs : s < 3^k) : (3^k * q + s) / 3^k = q
- prefaced_digit (A s n k) (hs : s < 3^(n+1)) : digit3 (3^(n+1) * A + s) (n+1+k) = digit3 A k
- one_add_pow_two_term (x j) : ∃ R, (1+x)^j = 1 + j*x + x*x*R
- tower_digit_read (j n k) (hk : k ≤ n) : digit3 (4^(j * 3^n)) (n+1+k) = digit3 (j * c n) k   [DEEP-HIDER MASTER LEMMA]
- three_pow_fires (n) (hn : 1 ≤ n) : digit3 (4^(3^n)) (n+2) = 2
- two_mul_three_pow_fires (n) : digit3 (4^(2 * 3^n)) (n+1) = 2
- three_pow_plus_one_fires (n) (hn : 3 ≤ n) : digit3 (4^(3^n + 1)) (n+4) = 2

## GSTTowerAxis.lean (198) PASS  imports: Mathlib, GSTClimbInfiniteFamily, GSTTowerFire  (set_option maxHeartbeats 400000)
namespace GSTTowerAxis
- tower_axis_level_one (s c) (hs : 1 ≤ s) (hc : c % 9 = 1) : digit3 (4^(3^s * c)) (s+2) = 2
- c_mod27_ge_two (s) (hs : 2 ≤ s) : GSTTowerFire.c s % 27 = 16
- tower_axis_level_two (s c) (hs : 2 ≤ s) (hc : c % 27 = 13 ∨ c % 27 = 25) : digit3 (4^(3^s * c)) (s+3) = 2
- tower_axis_level_three (s c) (hs : 3 ≤ s) (hc : c % 81 ∈ {4,34,49,70}) : digit3 (4^(3^s * c)) (s+4) = 2
- not_cantorian_of_tower_axis {K s c} (hK : K = 3^s * c) (hs : 1 ≤ s) (hclass : c % 9 = 1 ∨ (2 ≤ s ∧ (c % 27 = 13 ∨ 25)) ∨ (3 ≤ s ∧ c % 81 ∈ {4,34,49,70})) : ¬ CantorianPower K
- no22_of_tower_axis (same hyps) : noTernaryTwo (4^K) = false
- the_tower_axis_receipt : conjunction of the five above
