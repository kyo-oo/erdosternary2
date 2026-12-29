| line | kind | name | statement (verbatim, up to :=) |
|---|---|---|---|
| 148 | def | `noTernaryTwo` | `def noTernaryTwo (n : Nat) : Bool` |
| 158 | def | `noTernaryTwoStruct` | `def noTernaryTwoStruct : Nat → Nat → Bool \| _, 0 => true \| n, k+1 => if n = 0 then true else if n % 3 = 2 then false else noTernaryTwoStruct (n / 3) k -- noTernaryTwo_eq_struct: equivalence holds when k >= n+1 (covers all ternary digits) theorem noTernaryTwo_eq_struct (n k : Nat) (hk : n + 1 ≤ k) : noTernaryTwo n = noTernaryTwoStruct n k` |
| 165 | theorem | `noTernaryTwo_eq_struct` | `theorem noTernaryTwo_eq_struct (n k : Nat) (hk : n + 1 ≤ k) : noTernaryTwo n = noTernaryTwoStruct n k` |
| 195 | def | `hasTernaryTwo` | `def hasTernaryTwo (n : Nat) : Bool` |
| 205 | def | `hasTernaryTwoStruct` | `def hasTernaryTwoStruct : Nat → Nat → Bool \| _, 0 => false \| n, k+1 => if n = 0 then false else if n % 3 = 2 then true else hasTernaryTwoStruct (n / 3) k -- hasTernaryTwo_eq_struct: REMOVED (universal equivalence is FALSE for small k) -- Use hasTernaryTwoStruct directly for decide-compatible checks. /-- Check if R has digit 2 at position p (structural, decidable) -/ def hasD2AtPos (R p : Nat) : Bool` |
| 215 | def | `hasD2AtPos` | `def hasD2AtPos (R p : Nat) : Bool` |
| 219 | def | `carryAtPos` | `def carryAtPos (R p : Nat) : Nat` |
| 224 | theorem | `carryAtPos_bound` | `theorem carryAtPos_bound (R p : Nat) : carryAtPos R p < 4` |
| 233 | theorem | `carryAtPos_one_mod3_0` | `theorem carryAtPos_one_mod3_0 (R : Nat) (h : R % 3 = 0) : carryAtPos R 1 = 0` |
| 238 | theorem | `carryAtPos_one_mod3_1` | `theorem carryAtPos_one_mod3_1 (R : Nat) (h : R % 3 = 1) : carryAtPos R 1 = 1` |
| 243 | theorem | `carryAtPos_one_mod3_2` | `theorem carryAtPos_one_mod3_2 (R : Nat) (h : R % 3 = 2) : carryAtPos R 1 = 2` |
| 248 | theorem | `gst_decide_survival` | `theorem gst_decide_survival (R : Nat) (h : R % 3 = 2) : hasTernaryTwo (4 * R) = true` |
| 255 | def | `c` | `def c : Nat → Nat` |
| 262 | def | `powMod` | `def powMod (b e m : Nat) : Nat` |
| 267 | theorem | `powMod_eq` | `theorem powMod_eq (b e m : Nat) (hm : 0 < m) : powMod b e m = b^e % m` |
| 276 | theorem | `mul_pow_local` | `theorem mul_pow_local (a b n : Nat) : (a * b)^n = a^n * b^n` |
| 281 | theorem | `cubic_expansion` | `theorem cubic_expansion (a : Nat) : (1 + a)^3 = 1 + 3*a + 3*a*a + a*a*a` |
| 293 | theorem | `c_recursion` | `theorem c_recursion (s : Nat) (hs : 1 ≤ s) : c (s+1) = c s + 3^(s+1) * (c s)^2 + 3^(2*s+1) * (c s)^3` |
| 302 | theorem | `lte_cubic_step` | `theorem lte_cubic_step (s : Nat) (hs : 1 ≤ s) : (1 + 3^(s+1) * c s)^3 = 1 + 3^(s+2) * c (s+1)` |
| 371 | theorem | `lte_identity` | `theorem lte_identity (j : Nat) (hj : 1 ≤ j) : 4^(3^j) = 1 + 3^(j+1) * c j` |
| 396 | theorem | `pow3_mod9` | `theorem pow3_mod9 (j : Nat) (hj : 2 ≤ j) : 3^j % 9 = 0` |
| 401 | theorem | `mul_pow3_mod9` | `theorem mul_pow3_mod9 (j k : Nat) (hj : 2 ≤ j) : (3^j * k) % 9 = 0` |
| 404 | theorem | `add_mod_drop2` | `theorem add_mod_drop2 (x a b m : Nat) (ha : a % m = 0) (hb : b % m = 0) : (x + a + b) % m = x % m` |
| 413 | theorem | `c_mod9_all` | `theorem c_mod9_all : ∀ k : Nat, c (k+1) % 9 = 7` |
| 424 | theorem | `c_mod9` | `theorem c_mod9 (j : Nat) (hj : 1 ≤ j) : c j % 9 = 7` |
| 428 | theorem | `mod3_eq_mod9_mod3` | `theorem mod3_eq_mod9_mod3 (n : Nat) : n % 3 = (n % 9) % 3` |
| 435 | theorem | `c_mod3` | `theorem c_mod3 (j : Nat) (hj : 1 ≤ j) : c j % 3 = 1` |
| 439 | theorem | `three_mul_three_pow` | `theorem three_mul_three_pow (k : Nat) : 3 * 3^k = 3^(k+1)` |
| 442 | theorem | `add_mod_drop` | `theorem add_mod_drop (a x m : Nat) (hx : x % m = 0) : (a + x) % m = a % m` |
| 448 | theorem | `binom_mod_sq_local` | `theorem binom_mod_sq_local (b x : Nat) : ∃ q : Nat, (1 + x)^b = 1 + b * x + x^2 * q` |
| 461 | theorem | `cascade_universal` | `theorem cascade_universal (s b : Nat) (hs : 1 ≤ s) (_hb : 1 ≤ b) (_hb3 : b % 3 ≠ 0) : (4^(3^s * b) - 1) % 3^(s+1) = 0 ∧ ((4^(3^s * b) - 1) / 3^(s+1)) % 3 = b % 3` |
| 500 | theorem | `cascade_universal_mod9` | `theorem cascade_universal_mod9 (s b : Nat) (hs : 1 ≤ s) (_hb : 1 ≤ b) (_hb3 : b % 3 ≠ 0) : ((4^(3^s * b) - 1) / 3^(s+1)) % 9 = (b * c s) % 9` |
| 544 | theorem | `two_pow_even_mod3` | `theorem two_pow_even_mod3 (m : Nat) (hm : m % 2 = 0) : (2^m) % 3 = 1` |
| 553 | theorem | `erdos_ternary_2_odd_universal` | `theorem erdos_ternary_2_odd_universal : ∀ n, 9 ≤ n → n % 2 = 1 → noTernaryTwo (2^n) = false` |
| 569 | theorem | `mod_mod_mul` | `theorem mod_mod_mul (n a b : Nat) (_ha : 0 < a) : (n % (a * b)) % a = n % a` |
| 572 | theorem | `mul_add_div_lemma` | `theorem mul_add_div_lemma (k r d : Nat) (hpos : 0 < d) : (d * k + r) / d = k + r / d` |
| 579 | theorem | `div_mod_mul_lemma` | `theorem div_mod_mul_lemma (n a b : Nat) (ha : 0 < a) (hb : 0 < b) : (n % (a * b)) / a = (n / a) % b` |
| 614 | theorem | `three_pow_pos_lemma` | `theorem three_pow_pos_lemma (k : Nat) : 0 < 3^k` |
| 619 | theorem | `hasTernaryTwo_zero_lemma` | `theorem hasTernaryTwo_zero_lemma : hasTernaryTwo 0 = false` |
| 622 | theorem | `one_pow_local` | `theorem one_pow_local (n : Nat) : (1 : Nat)^n = 1` |
| 627 | theorem | `mod_has_two` | `theorem mod_has_two (k : Nat) : ∀ n, hasTernaryTwo (n % 3^k) = true → hasTernaryTwo n = true` |
| 661 | theorem | `has_two_imp_not_no_two` | `theorem has_two_imp_not_no_two (n : Nat) : hasTernaryTwo n = true → noTernaryTwo n = false` |
| 675 | theorem | `div_add_mod_subst` | `theorem div_add_mod_subst (a : Nat) (ha : a % 3 = 2) : a = 3 * (a / 3) + 2` |
| 680 | theorem | `four_pow_mod9_of_2` | `theorem four_pow_mod9_of_2 (a : Nat) (ha : a % 3 = 2) : (4^a) % 9 = 7` |
| 689 | theorem | `four_pow_3b_mod27` | `theorem four_pow_3b_mod27 (b : Nat) (hb : b % 3 = 2) : (4^(3*b)) % 27 = 19` |
| 697 | theorem | `four_pow_mod27_of_7` | `theorem four_pow_mod27_of_7 (a : Nat) (ha : a % 9 = 7) : (4^a) % 27 = 22` |
| 704 | theorem | `four_pow_3b_mod81_of_1` | `theorem four_pow_3b_mod81_of_1 (b : Nat) (hb : b % 9 = 1) : (4^(3*b)) % 81 = 64` |
| 711 | theorem | `seven_has_two` | `theorem seven_has_two : hasTernaryTwo 7 = true` |
| 714 | theorem | `nineteen_has_two` | `theorem nineteen_has_two : hasTernaryTwo 19 = true` |
| 718 | theorem | `twenty_two_has_two` | `theorem twenty_two_has_two : hasTernaryTwo 22 = true` |
| 722 | theorem | `sixty_four_has_two` | `theorem sixty_four_has_two : hasTernaryTwo 64 = true` |
| 728 | theorem | `even_case_a_mod3_2` | `theorem even_case_a_mod3_2 (a : Nat) (ha : a % 3 = 2) : hasTernaryTwo (4^a) = true` |
| 732 | theorem | `even_case_a_0_div3_2` | `theorem even_case_a_0_div3_2 (a : Nat) (ha0 : a % 3 = 0) (ha23 : (a/3) % 3 = 2) : hasTernaryTwo (4^a) = true` |
| 738 | theorem | `even_case_a_7_mod9` | `theorem even_case_a_7_mod9 (a : Nat) (ha : a % 9 = 7) : hasTernaryTwo (4^a) = true` |
| 742 | theorem | `even_case_a_0_div3_1_mod9` | `theorem even_case_a_0_div3_1_mod9 (a : Nat) (ha0 : a % 3 = 0) (ha19 : (a/3) % 9 = 1) : hasTernaryTwo (4^a) = true` |
| 749 | theorem | `exception_n0` | `theorem exception_n0 : noTernaryTwo (2^0) = true` |
| 753 | theorem | `exception_n2` | `theorem exception_n2 : noTernaryTwo (2^2) = true` |
| 758 | theorem | `exception_n8` | `theorem exception_n8 : noTernaryTwo (2^8) = true` |
| 767 | theorem | `erdos_ternary_2_verified_9` | `theorem erdos_ternary_2_verified_9 : noTernaryTwo (2^9) = false` |
| 768 | theorem | `erdos_ternary_2_verified_10` | `theorem erdos_ternary_2_verified_10 : noTernaryTwo (2^10) = false` |
| 771 | theorem | `erdos_ternary_2_odd` | `theorem erdos_ternary_2_odd (n : Nat) (hn : 9 ≤ n) (hnodd : n % 2 = 1) : noTernaryTwo (2^n) = false` |
| 774 | theorem | `two_pow_even_eq_four` | `theorem two_pow_even_eq_four (n : Nat) (hneven : n % 2 = 0) : 2^n = 4^(n/2)` |
| 782 | theorem | `erdos_ternary_2_even_mod3_2` | `theorem erdos_ternary_2_even_mod3_2 (n : Nat) (_hn : 10 ≤ n) (hneven : n % 2 = 0) (ha : (n / 2) % 3 = 2) : noTernaryTwo (2^n) = false` |
| 787 | theorem | `erdos_ternary_2_even_6_mod9` | `theorem erdos_ternary_2_even_6_mod9 (n : Nat) (_hn : 10 ≤ n) (hneven : n % 2 = 0) (ha : (n / 2) % 9 = 6) : noTernaryTwo (2^n) = false` |
| 794 | theorem | `erdos_ternary_2_even_7_mod9` | `theorem erdos_ternary_2_even_7_mod9 (n : Nat) (_hn : 10 ≤ n) (hneven : n % 2 = 0) (ha : (n / 2) % 9 = 7) : noTernaryTwo (2^n) = false` |
| 799 | theorem | `erdos_ternary_2_even_3_mod27` | `theorem erdos_ternary_2_even_3_mod27 (n : Nat) (_hn : 10 ≤ n) (hneven : n % 2 = 0) (ha : (n / 2) % 27 = 3) : noTernaryTwo (2^n) = false` |
| 808 | theorem | `erdos_ternary_2_conjecture_odd` | `theorem erdos_ternary_2_conjecture_odd : ∀ n, 9 ≤ n → n % 2 = 1 → noTernaryTwo (2^n) = false` |
| 812 | theorem | `erdos_ternary_2_conjecture_even_mod3_2` | `theorem erdos_ternary_2_conjecture_even_mod3_2 : ∀ n, 10 ≤ n → n % 2 = 0 → (n / 2) % 3 = 2 → noTernaryTwo (2^n) = false` |
| 817 | theorem | `erdos_ternary_2_conjecture_even_6_mod9` | `theorem erdos_ternary_2_conjecture_even_6_mod9 : ∀ n, 10 ≤ n → n % 2 = 0 → (n / 2) % 9 = 6 → noTernaryTwo (2^n) = false` |
| 822 | theorem | `erdos_ternary_2_conjecture_even_7_mod9` | `theorem erdos_ternary_2_conjecture_even_7_mod9 : ∀ n, 10 ≤ n → n % 2 = 0 → (n / 2) % 9 = 7 → noTernaryTwo (2^n) = false` |
| 827 | theorem | `erdos_ternary_2_conjecture_even_3_mod27` | `theorem erdos_ternary_2_conjecture_even_3_mod27 : ∀ n, 10 ≤ n → n % 2 = 0 → (n / 2) % 27 = 3 → noTernaryTwo (2^n) = false` |
| 832 | theorem | `erdos_exception_n0` | `theorem erdos_exception_n0 : noTernaryTwo (2^0) = true` |
| 833 | theorem | `erdos_exception_n2` | `theorem erdos_exception_n2 : noTernaryTwo (2^2) = true` |
| 834 | theorem | `erdos_exception_n8` | `theorem erdos_exception_n8 : noTernaryTwo (2^8) = true` |
| 864 | def | `d` | `def d (j : Nat) : Nat` |
| 868 | theorem | `two_pow_pos` | `theorem two_pow_pos (j : Nat) : 0 < 2^j` |
| 873 | theorem | `two_pow_factored` | `theorem two_pow_factored (j : Nat) (hj : 1 <= j) : 2^j = 2 * 2^(j-1)` |
| 879 | theorem | `two_pow_ge2` | `theorem two_pow_ge2 (j : Nat) (hj : 1 <= j) : 2 <= 2^j` |
| 886 | theorem | `three_pow_odd` | `theorem three_pow_odd (j : Nat) : 3^(2^j) % 2 = 1` |
| 891 | theorem | `three_pow_sq` | `theorem three_pow_sq (j : Nat) : (3^(2^j))^2 = 3^(2^(j+1))` |
| 896 | theorem | `sq_sub_one` | `theorem sq_sub_one (a : Nat) (ha : 1 <= a) : a^2 - 1 = (a - 1) * (a + 1)` |
| 910 | theorem | `three_pow_2j_pos` | `theorem three_pow_2j_pos (j : Nat) : 0 < 3^(2^j)` |
| 915 | theorem | `two_dvd_three_pow_2j_plus_1` | `theorem two_dvd_three_pow_2j_plus_1 (j : Nat) : 2 ∣ 3^(2^j) + 1` |
| 923 | theorem | `two_pow_divides` | `theorem two_pow_divides (j : Nat) (hj : 1 <= j) : 2^(j+2) ∣ (3^(2^j) - 1)` |
| 944 | theorem | `three_pow_2j_factored` | `theorem three_pow_2j_factored (j : Nat) (_hj : 1 <= j) : 3^(2^j) = 3 * 3^(2^j - 1)` |
| 951 | theorem | `three_pow_2j_minus_1_mod3` | `theorem three_pow_2j_minus_1_mod3 (j : Nat) (hj : 1 <= j) : (3^(2^j) - 1) % 3 = 2` |
| 967 | theorem | `d_identity` | `theorem d_identity (j : Nat) (hj : 1 <= j) : 2^(j+2) * d j = 3^(2^j) - 1` |
| 977 | theorem | `two_pow_2k_mod3` | `theorem two_pow_2k_mod3 (k : Nat) : (2^(2*k)) % 3 = 1` |
| 984 | theorem | `d_even_mod3` | `theorem d_even_mod3 (j : Nat) (hj : 2 <= j) (heven : j % 2 = 0) : d j % 3 = 2` |
| 996 | theorem | `bridge_sig_even` | `theorem bridge_sig_even (j : Nat) (hj : 2 <= j) (heven : j % 2 = 0) : hasTernaryTwo (d j) = true` |
| 1007 | theorem | `two_pow_6_mod9` | `theorem two_pow_6_mod9 : (2^6) % 9 = 1` |
| 1009 | theorem | `two_pow_6q_mod9` | `theorem two_pow_6q_mod9 (q : Nat) : (2^(6*q)) % 9 = 1` |
| 1016 | theorem | `two_pow_5_mod9` | `theorem two_pow_5_mod9 : (2^5) % 9 = 5` |
| 1018 | theorem | `two_pow_j2_mod9_j_mod6_3` | `theorem two_pow_j2_mod9_j_mod6_3 (j : Nat) (hj : j % 6 = 3) : (2^(j+2)) % 9 = 5` |
| 1023 | theorem | `three_pow_2j_mod9` | `theorem three_pow_2j_mod9 (j : Nat) (hj : 1 <= j) : (3^(2^j)) % 9 = 0` |
| 1035 | theorem | `three_pow_2j_minus_1_mod9` | `theorem three_pow_2j_minus_1_mod9 (j : Nat) (hj : 1 <= j) : (3^(2^j) - 1) % 9 = 8` |
| 1055 | theorem | `d_mod9_j_mod6_3` | `theorem d_mod9_j_mod6_3 (j : Nat) (hj : 3 <= j) (hmod : j % 6 = 3) : d j % 9 = 7` |
| 1078 | theorem | `bridge_sig_j_mod6_3` | `theorem bridge_sig_j_mod6_3 (j : Nat) (hj : 3 <= j) (hmod : j % 6 = 3) : hasTernaryTwo (d j) = true` |
| 1102 | def | `v2r` | `def v2r (k : Nat) : Nat` |
| 1108 | def | `ternaryLog3` | `def ternaryLog3 (n : Nat) : Nat` |
| 1116 | theorem | `v2r_mul_three_strong` | `theorem v2r_mul_three_strong : ∀ (n c : Nat), c ≤ n → v2r (3 * c) = v2r c` |
| 1139 | theorem | `v2r_mul_three` | `theorem v2r_mul_three (c : Nat) : v2r (3 * c) = v2r c` |
| 1142 | theorem | `v2r_mul_three_pow` | `theorem v2r_mul_three_pow (a c : Nat) : v2r (3^a * c) = v2r c` |
| 1147 | theorem | `ternaryLog3_lt_of_lt_pow` | `theorem ternaryLog3_lt_of_lt_pow (n k : Nat) (hn : 0 < n) (hk : n < 3^k) : ternaryLog3 n < k` |
| 1166 | theorem | `noTernaryTwo_div` | `theorem noTernaryTwo_div (n : Nat) (hn : 0 < n) (hntt : noTernaryTwo n = true) (hmod : n % 3 ≠ 2) : noTernaryTwo (n / 3) = true` |
| 1174 | theorem | `three_pow_gt` | `theorem three_pow_gt (k : Nat) : 3^(k+6) > 2^(k+9)` |
| 1188 | theorem | `three_pow_gt_two_pow` | `theorem three_pow_gt_two_pow (n : Nat) (hn : 9 ≤ n) : 3^(n - 3) > 2^n` |
| 1193 | theorem | `v2r_two_pow` | `theorem v2r_two_pow (n : Nat) : v2r (2^n) = n` |
| 1204 | theorem | `v2r_four_pow` | `theorem v2r_four_pow (a : Nat) : v2r (4^a) = 2 * a` |
| 1213 | def | `c_stable` | `def c_stable (k : Nat) : Nat` |
| 1215 | def | `c_mod_3k` | `def c_mod_3k (j k : Nat) : Nat` |
| 1226 | theorem | `c_stable_1` | `theorem c_stable_1 : c_stable 1 = 1` |
| 1227 | theorem | `c_stable_2` | `theorem c_stable_2 : c_stable 2 = 7` |
| 1233 | theorem | `c_stable_3` | `theorem c_stable_3 : c_stable 3 = 16` |
| 1264 | theorem | `c_stable_4` | `theorem c_stable_4 : c_stable 4 = 16` |
| 1305 | theorem | `c_stable_mod3` | `theorem c_stable_mod3 (k : Nat) (hk : 1 ≤ k) : c_stable k % 3 = 1` |
| 1308 | theorem | `c_stable_mod9` | `theorem c_stable_mod9 (k : Nat) (hk : 2 ≤ k) : c_stable k % 9 = 7` |
| 1312 | def | `hasTwoInFirstK` | `def hasTwoInFirstK (n k : Nat) : Bool` |
| 1319 | def | `hasTwoInFirstKStruct` | `def hasTwoInFirstKStruct : Nat → Nat → Bool \| _, 0 => false \| n, k+1 => if n % 3 = 2 then true else hasTwoInFirstKStruct (n / 3) k theorem hasTwoInFirstKStruct_succ (n k : Nat) : hasTwoInFirstKStruct n (Nat.succ k) = (if n % 3 = 2 then true else hasTwoInFirstKStruct (n/3) k)` |
| 1323 | theorem | `hasTwoInFirstKStruct_succ` | `theorem hasTwoInFirstKStruct_succ (n k : Nat) : hasTwoInFirstKStruct n (Nat.succ k) = (if n % 3 = 2 then true else hasTwoInFirstKStruct (n/3) k)` |
| 1326 | theorem | `hasTwoInFirstK_eq_struct` | `theorem hasTwoInFirstK_eq_struct : ∀ (k n : Nat), hasTwoInFirstK n k = hasTwoInFirstKStruct n k` |
| 1337 | theorem | `powMod_correct` | `theorem powMod_correct (b e m : Nat) (hm : 1 < m) : powMod b e m = (b^e) % m` |
| 1622 | theorem | `non_cantor_product_b_mod3_2` | `theorem non_cantor_product_b_mod3_2 (b : Nat) (_hb : 2 ≤ b) (hb3 : b % 3 = 2) : ∃ k i : Nat, i < k ∧ hasTwoInFirstK ((b * c_stable k) % (3^k)) k` |
| 1632 | theorem | `non_cantor_product_b_mod9_1` | `theorem non_cantor_product_b_mod9_1 (b : Nat) (_hb : 2 ≤ b) (hb9 : b % 9 = 1) : ∃ k i : Nat, i < k ∧ hasTwoInFirstK ((b * c_stable k) % (3^k)) k` |
| 1649 | theorem | `two_mul_three_pow_has_two` | `theorem two_mul_three_pow_has_two (s : Nat) : hasTernaryTwo (2 * 3^s) = true` |
| 1670 | theorem | `seven_mul_three_pow_has_two` | `theorem seven_mul_three_pow_has_two (s : Nat) : hasTernaryTwo (7 * 3^s) = true` |
| 1695 | theorem | `one_plus_two_three_pow_has_two` | `theorem one_plus_two_three_pow_has_two (p : Nat) : hasTernaryTwo (1 + 2 * 3^(p+1)) = true` |
| 1719 | theorem | `one_plus_seven_three_pow_has_two` | `theorem one_plus_seven_three_pow_has_two (p : Nat) : hasTernaryTwo (1 + 7 * 3^(p+1)) = true` |
| 1744 | theorem | `cascade_case_digit_two` | `theorem cascade_case_digit_two (s b : Nat) (hs : 2 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 = 2) : hasTernaryTwo (4^(3^s * b)) = true` |
| 1781 | theorem | `cascade_case_no_two_false` | `theorem cascade_case_no_two_false (s b : Nat) (hs : 2 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 = 2) : noTernaryTwo (4^(3^s * b)) = false` |
| 1786 | theorem | `cmod9_case_digit_two` | `theorem cmod9_case_digit_two (s b : Nat) (hs : 2 ≤ s) (hb : 1 ≤ b) (hb9 : b % 9 = 1) : hasTernaryTwo (4^(3^s * b)) = true` |
| 1837 | theorem | `cmod9_case_no_two_false` | `theorem cmod9_case_no_two_false (s b : Nat) (hs : 2 ≤ s) (hb : 1 ≤ b) (hb9 : b % 9 = 1) : noTernaryTwo (4^(3^s * b)) = false` |
| 1842 | theorem | `cubic_two_injection` | `theorem cubic_two_injection (n : Nat) (hn : n % 9 = 7) : n^3 % 27 = 19` |
| 1854 | theorem | `digit_two_cubic_shift_p1` | `theorem digit_two_cubic_shift_p1 (n : Nat) (hn : n % 9 = 7) : n^3 % 27 = 19` |
| 1857 | theorem | `digit_two_cubic_shift` | `theorem digit_two_cubic_shift (p : Nat) (hp : 1 ≤ p) (R : Nat) (hR : R % 3 = 2) : (1 + 3^p * R)^3 % 3^(p+2) = 1 + 2 * 3^(p+1)` |
| 1986 | theorem | `erdos_ternary_2_proven` | `theorem erdos_ternary_2_proven (n : Nat) (hn : 9 ≤ n) (hcase : n % 2 = 1 ∨ (n % 2 = 0 ∧ ((n / 2) % 3 = 2 ∨ (n / 2) % 9 = 6 ∨ (n / 2) % 9 = 7 ∨ (n / 2) % 27 = 3))) : noTernaryTwo (2^n) = false` |
| 2024 | theorem | `erdos_ternary_2_assembled` | `theorem erdos_ternary_2_assembled (n : Nat) (hn : 9 ≤ n) (hcase : n % 2 = 1 ∨ (n % 2 = 0 ∧ ((n / 2) % 3 = 2 ∨ (n / 2) % 9 = 6 ∨ (n / 2) % 9 = 7 ∨ (n / 2) % 27 = 3 ∨ (∃ s b : Nat, 2 ≤ s ∧ n / 2 = 3^s * b ∧ b % 3 = 2) ∨ (∃ s b : Nat, 2 ≤ s ∧ n / 2 = 3^s * b ∧ b % 9 = 1)))) : noTernaryTwo (2^n) = false` |
| 2058 | def | `digitCount3` | `def digitCount3 (n : Nat) : Nat` |
| 2063 | theorem | `pow_mul_rule` | `theorem pow_mul_rule (a b : Nat) : 3^a * 3^b = 3^(a+b)` |
| 2064 | theorem | `pow_pow_rule` | `theorem pow_pow_rule (a b : Nat) : (3^a)^b = 3^(a*b)` |
| 2065 | theorem | `pow_mono` | `theorem pow_mono (a b : Nat) (h : a < b) : 3^a < 3^b` |
| 2074 | theorem | `pow_le` | `theorem pow_le (a b : Nat) (h : a ≤ b) : 3^a ≤ 3^b` |
| 2078 | theorem | `digitCount3_zero` | `theorem digitCount3_zero : digitCount3 0 = 1` |
| 2080 | theorem | `digitCount3_succ` | `theorem digitCount3_succ (n : Nat) (hn : 0 < n) : digitCount3 n = 1 + digitCount3 (n / 3)` |
| 2082 | theorem | `digitCount3_pos` | `theorem digitCount3_pos (n : Nat) (hn : 0 < n) : 1 ≤ digitCount3 n` |
| 2084 | theorem | `digitCount3_monotone` | `theorem digitCount3_monotone : ∀ n m : Nat, n ≤ m → digitCount3 n ≤ digitCount3 m` |
| 2111 | theorem | `c_increasing` | `theorem c_increasing (j : Nat) (hj : 1 ≤ j) : c j ≤ c (j+1)` |
| 2120 | theorem | `c3_ge_3pow9` | `theorem c3_ge_3pow9 : 3^9 ≤ c 3` |
| 2125 | theorem | `c_j_ge_3pow9` | `theorem c_j_ge_3pow9 (j : Nat) (hj : 3 ≤ j) : 3^9 ≤ c j` |
| 2136 | theorem | `c_j_ge_c3` | `theorem c_j_ge_c3 (j : Nat) (hj : 3 ≤ j) : c 3 ≤ c j` |
| 2427 | theorem | `cubic_h_creation_lift` | `theorem cubic_h_creation_lift (m p : Nat) (hp1 : 1 ≤ p) (hp_d2 : (4^m) / 3^p % 3 = 2) (hmod : (4^m) % 3^p = 1) : ∃ q : Nat, 1 ≤ q ∧ ((4^m)^3) / 3^q % 3 = 2 ∧ ((4 * (((4^m)^3) % 3^q)) / 3^q % 3 = 0 ∨ ((4 * (((4^m)^3) % 3^q)) / 3^q % 3 = 1 ∧ ((4^m)^3) / 3^(q+1) % 3 = 2))` |
| 2537 | def | `v3` | `def v3 (a : Nat) : Nat` |
| 2546 | theorem | `v3_zero_of_not_div3` | `theorem v3_zero_of_not_div3 (a : Nat) (ha : 0 < a) (h3 : a % 3 ≠ 0) : v3 a = 0` |
| 2550 | theorem | `v3_succ_of_div3` | `theorem v3_succ_of_div3 (a : Nat) (ha : 0 < a) (h3 : a % 3 = 0) : v3 a = 1 + v3 (a / 3)` |
| 2554 | theorem | `v3_pos_of_not_div3` | `theorem v3_pos_of_not_div3 (n : Nat) (hn : 0 < n) (h3 : n % 3 ≠ 0) : v3 n = 0` |
| 2557 | theorem | `pow_v3_dvd` | `theorem pow_v3_dvd (n : Nat) (hn : 0 < n) : 3^(v3 n) ∣ n` |
| 2573 | theorem | `v3_maximal` | `theorem v3_maximal (n : Nat) (hn : 0 < n) : (n / 3^(v3 n)) % 3 ≠ 0` |
| 2586 | theorem | `generalized_cascade_terminates` | `theorem generalized_cascade_terminates (b : Nat) (hb1 : 1 < b) (hb3 : b % 3 = 1) : ∃ (k m : Nat), k ≥ 1 ∧ b = 1 + 3^k * m ∧ m < b ∧ m % 3 ≠ 0` |
| 2611 | theorem | `generalized_cascade_base_case` | `theorem generalized_cascade_base_case (b : Nat) (hb1 : 1 < b) (hb3 : b % 3 = 1) : ∃ (_s_final b_final : Nat), (b_final = 1 ∨ b_final % 3 = 2) ∧ b_final < b` |
| 2645 | theorem | `two_pow_ne_three_pow` | `theorem two_pow_ne_three_pow (a b : Nat) (ha : 1 ≤ a) : 2^a ≠ 3^b` |
| 2666 | theorem | `non_cantor_product_b_mod27_13` | `theorem non_cantor_product_b_mod27_13 (b : Nat) (_hb : 2 ≤ b) (hb27 : b % 27 = 13) : ∃ k i : Nat, i < k ∧ hasTwoInFirstK ((b * c_stable k) % (3^k)) k` |
| 2675 | theorem | `non_cantor_product_b_mod27_25` | `theorem non_cantor_product_b_mod27_25 (b : Nat) (_hb : 2 ≤ b) (hb27 : b % 27 = 25) : ∃ k i : Nat, i < k ∧ hasTwoInFirstK ((b * c_stable k) % (3^k)) k` |
| 2684 | theorem | `non_cantor_product_b_mod81_4` | `theorem non_cantor_product_b_mod81_4 (b : Nat) (_hb : 2 ≤ b) (hb81 : b % 81 = 4) : ∃ k i : Nat, i < k ∧ hasTwoInFirstK ((b * c_stable k) % (3^k)) k` |
| 2693 | theorem | `non_cantor_product_b_mod81_49` | `theorem non_cantor_product_b_mod81_49 (b : Nat) (_hb : 2 ≤ b) (hb81 : b % 81 = 49) : ∃ k i : Nat, i < k ∧ hasTwoInFirstK ((b * c_stable k) % (3^k)) k` |
| 2703 | theorem | `true_duality_theory` | `theorem true_duality_theory : (∀ a b : Nat, 1 ≤ a → 2^a ≠ 3^b) ∧ (∀ j : Nat, 1 ≤ j → c j % 9 = 7) ∧ (∀ p R : Nat, 1 ≤ p → R % 3 = 2 → (1 + 3^p * R)^3 % 3^(p+2) = 1 + 2 * 3^(p+1)) ∧ (∀ j : Nat, 1 ≤ j → 4^(3^j) = 1 + 3^(j+1) * c j) ∧ (3 = 1 + 2)` |
| 2727 | theorem | `binom_first_order` | `theorem binom_first_order (X b : Nat) : ∃ Q : Nat, (1+X)^b = 1 + b*X + X*X*Q` |
| 2767 | theorem | `digit_formula` | `theorem digit_formula (s b k : Nat) (hs1 : 1 ≤ s) (hsk : k ≤ s) (_hk1 : 1 ≤ k) : (4^(3^s * b)) % (3^(s+1+k)) = (1 + b * 3^(s+1) * c s) % (3^(s+1+k))` |
| 2798 | theorem | `c_tower_stabilizes` | `theorem c_tower_stabilizes (s k : Nat) (hsk : k + 1 ≤ s) : c s % 3^k = c (k + 1) % 3^k` |
| 2833 | theorem | `c_mod_eq_c_stable` | `theorem c_mod_eq_c_stable (s k : Nat) (hsk : k + 1 ≤ s) : c s % 3^k = c_stable k` |
| 2842 | theorem | `has_two_at_position` | `theorem has_two_at_position (p r : Nat) (hr : r < 3^p) : hasTernaryTwo (2 * 3^p + r) = true` |
| 2896 | theorem | `has_two_mul3` | `theorem has_two_mul3 (m : Nat) : hasTernaryTwo (3 * m) = hasTernaryTwo m` |
| 2908 | theorem | `has_two_mul_3pow` | `theorem has_two_mul_3pow (p m : Nat) : hasTernaryTwo (3^p * m) = hasTernaryTwo m` |
| 2914 | theorem | `has_two_one_plus_3pow_mul` | `theorem has_two_one_plus_3pow_mul (p m : Nat) (hp : 1 ≤ p) : hasTernaryTwo (1 + 3^p * m) = hasTernaryTwo m` |
| 2950 | theorem | `has_two_lift_base` | `theorem has_two_lift_base (m p : Nat) (hp : 1 ≤ p) (hm2 : m % 3 = 2) : hasTernaryTwo (1 + 3^p * m) = true` |
| 2965 | theorem | `hasTwoInFirstK_imp_hasTernaryTwo` | `theorem hasTwoInFirstK_imp_hasTernaryTwo (n k : Nat) (hn : n < 3^k) (h : hasTwoInFirstK n k = true) : hasTernaryTwo n = true` |
| 3007 | theorem | `mod_check_K16` | `theorem mod_check_K16 (a : Nat) (h_struct : hasTwoInFirstKStruct (powMod 4 a (3^16)) 16 = true) : hasTernaryTwo (4^a) = true` |
| 3019 | theorem | `mod_check_K12` | `theorem mod_check_K12 (a : Nat) (h_struct : hasTwoInFirstKStruct (powMod 4 a (3^12)) 12 = true) : hasTernaryTwo (4^a) = true` |
| 3031 | theorem | `hasTwoInFirstK_pos` | `theorem hasTwoInFirstK_pos (n k : Nat) (h : hasTwoInFirstK n k = true) : ∃ i : Nat, i < k ∧ n / 3^i % 3 = 2` |
| 3061 | theorem | `c_mod81_stable` | `theorem c_mod81_stable (k : Nat) (hk3 : 3 ≤ k) : c k % 81 = 16` |
| 3086 | theorem | `c_mod243_stable` | `theorem c_mod243_stable (k : Nat) (hk4 : 4 ≤ k) : c k % 243 = 178` |
| 3110 | theorem | `cascade_lift` | `theorem cascade_lift (s b k : Nat) (hsk : k + 1 ≤ s) (hk1 : 1 ≤ k) (hncp : hasTwoInFirstK ((b * c_stable k) % (3^k)) k) : hasTernaryTwo (4^(3^s * b)) = true` |
| 3200 | theorem | `cascade_lift_no_two_false` | `theorem cascade_lift_no_two_false (s b k : Nat) (hsk : k + 1 ≤ s) (hk1 : 1 ≤ k) (hncp : hasTwoInFirstK ((b * c_stable k) % (3^k)) k) : noTernaryTwo (4^(3^s * b)) = false` |
| 3205 | theorem | `erdos_ternary_2_full` | `theorem erdos_ternary_2_full (n : Nat) (hn : 9 ≤ n) (hcase : n % 2 = 1 ∨ (n % 2 = 0 ∧ ((n / 2) % 3 = 2 ∨ (n / 2) % 9 = 6 ∨ (n / 2) % 9 = 7 ∨ (n / 2) % 27 = 3 ∨ (∃ s b : Nat, 2 ≤ s ∧ n / 2 = 3^s * b ∧ b % 3 = 2) ∨ (∃ s b : Nat, 2 ≤ s ∧ n / 2 = 3^s * b ∧ b % 9 = 1) ∨ (∃ s b : Nat, 4 ≤ s ∧ n / 2 = 3^s * b ∧ b % 27 = 13) ∨ (∃ s b : Nat, 4 ≤ s ∧ n / 2 = 3^s * b ∧ b % 27 = 25) ∨ (∃ s b : Nat, 5 ≤ s ∧ n / 2 = 3^s * b ∧ b % 81 = 4) ∨ (∃ s b : Nat, 5 ≤ s ∧ n / 2 = 3^s * b ∧ b % 81 = 49)))) : noTernaryTwo (2^n) = false` |
| 3274 | theorem | `true_duality_theory_full` | `theorem true_duality_theory_full : (∀ a b : Nat, 1 ≤ a → 2^a ≠ 3^b) ∧ (∀ j : Nat, 1 ≤ j → c j % 9 = 7) ∧ (∀ p R : Nat, 1 ≤ p → R % 3 = 2 → (1 + 3^p * R)^3 % 3^(p+2) = 1 + 2 * 3^(p+1)) ∧ (∀ j : Nat, 1 ≤ j → 4^(3^j) = 1 + 3^(j+1) * c j) ∧ (3 = 1 + 2) ∧ (∀ s b k : Nat, 1 ≤ s → k ≤ s → 1 ≤ k → 4^(3^s * b) % 3^(s+1+k) = (1 + b * 3^(s+1) * c s) % 3^(s+1+k)) ∧ (∀ s k : Nat, k + 1 ≤ s → c s % 3^k = c_stable k) ∧ (∀ s b k : Nat, k + 1 ≤ s → 1 ≤ k → hasTwoInFirstK ((b * c_stable k) % (3^k)) k → hasTernaryTwo (4^(3^s * b)) = true) ∧ (3 = 1 + 2)` |
| 3299 | theorem | `bridge_crossing_explicit` | `theorem bridge_crossing_explicit (b : Nat) (hb : 2 ≤ b) (_hb3 : b % 3 ≠ 0) (hclass : b % 3 = 2 ∨ b % 9 = 1 ∨ b % 27 = 13 ∨ b % 27 = 25 ∨ b % 81 = 4 ∨ b % 81 = 49) : ∃ k i : Nat, i < k ∧ hasTwoInFirstK ((b * c_stable k) % (3^k)) k` |
| 3319 | theorem | `bridge_crossing_base` | `theorem bridge_crossing_base (a : Nat) (_ha : 5 ≤ a) (ha2 : a % 3 = 2) : hasTernaryTwo (4^a) = true` |
| 3345 | theorem | `four_pow_mod_six` | `theorem four_pow_mod_six (a : Nat) (ha : 1 ≤ a) : 4^a % 6 = 4` |
| 3353 | theorem | `parity_lemma` | `theorem parity_lemma (a : Nat) (ha : 1 ≤ a) : (4^a - 1) / 3 % 2 = 1` |
| 3386 | def | `bridge_k_find` | `def bridge_k_find (b : Nat) (k : Nat) : Nat` |
| 3395 | def | `bridge_k` | `def bridge_k (b : Nat) : Nat` |
| 3405 | theorem | `three_pow_ge_9` | `theorem three_pow_ge_9 (p : Nat) (hp : 2 ≤ p) : 9 ≤ 3^p` |
| 3410 | theorem | `four_lt_three_pow` | `theorem four_lt_three_pow (p : Nat) (hp : 2 <= p) : 4 < 3^p` |
| 3414 | theorem | `hasTernaryTwo_of_digit` | `theorem hasTernaryTwo_of_digit (n : Nat) (q : Nat) (h : n / 3^q % 3 = 2) : hasTernaryTwo n = true` |
| 3432 | theorem | `hasTernaryTwo_pos` | `theorem hasTernaryTwo_pos (n : Nat) (h : hasTernaryTwo n = true) : ∃ p : Nat, n / 3^p % 3 = 2` |
| 3449 | theorem | `four_mul_preserves_digit` | `theorem four_mul_preserves_digit (X p : Nat) (hp : 2 <= p) (hX_mod : X % 3^p = 1) : (4 * X) / 3^p % 3 = X / 3^p % 3` |
| 3474 | theorem | `carry_manifold_survives` | `theorem carry_manifold_survives (X p : Nat) (hp : 2 <= p) (hX_mod : X % 3^p = 1) (hX_digit : X / 3^p % 3 = 2) : (4 * X) / 3^p % 3 = 2` |
| 3479 | theorem | `carry_manifold_has_two` | `theorem carry_manifold_has_two (X p : Nat) (hp : 2 <= p) (hX_mod : X % 3^p = 1) (hX_digit : X / 3^p % 3 = 2) : hasTernaryTwo (4 * X) = true` |
| 3489 | theorem | `modular_check_base` | `theorem modular_check_base (a : Nat) (ha : 5 ≤ a) (ha500 : a ≤ 500) : hasTernaryTwo (4^a) = true` |
| 3522 | structure | `DimGraph` | `structure DimGraph where x : Nat → Nat x' : Nat → Nat y : Nat → Nat y' : Nat → Nat z : Nat → Nat z' : Nat → Nat def mockThetaAtTangent (R p : Nat) : Nat` |
| 3530 | def | `mockThetaAtTangent` | `def mockThetaAtTangent (R p : Nat) : Nat` |
| 3533 | def | `dimGraph` | `def dimGraph (a : Nat) : DimGraph` |
| 3545 | def | `gstDecide` | `def gstDecide (a K : Nat) : Bool` |
| 3548 | theorem | `gstDecide_correct` | `theorem gstDecide_correct (a K : Nat) (hK : 1 ≤ K) (h : gstDecide a K = true) : hasTernaryTwo (4^a) = true` |
| 3568 | theorem | `four_pow_mod27` | `theorem four_pow_mod27 (m : Nat) : (4^m) % 27 = (4^(m % 9)) % 27` |
| 3585 | theorem | `four_pow_mod9` | `theorem four_pow_mod9 (a : Nat) : (4^a) % 9 = (4^(a % 3)) % 9` |
| 3604 | theorem | `four_pow_mod81` | `theorem four_pow_mod81 (m : Nat) : (4^m) % 81 = (4^(m % 27)) % 81` |
| 3621 | theorem | `cubic_lift_mod81` | `theorem cubic_lift_mod81 (m : Nat) (hm9 : m % 9 = 1 ∨ m % 9 = 2 ∨ m % 9 = 5 ∨ m % 9 = 6 ∨ m % 9 = 8) : hasTernaryTwo ((4^m)^3) = true` |
| 3677 | theorem | `mul4_lift_a9_6` | `theorem mul4_lift_a9_6 (a : Nat) (ha9 : a % 9 = 6) : hasTernaryTwo (4^a) = true` |
| 3723 | theorem | `mod_eq_one_of_sub_mod_zero` | `theorem mod_eq_one_of_sub_mod_zero (n m : Nat) (hn : 1 ≤ n) (hm_pos : 1 < m) (hm : (n - 1) % m = 0) : n % m = 1` |
| 3739 | theorem | `mul4_lift_cascade` | `theorem mul4_lift_cascade (a : Nat) (ha : 5 ≤ a) (ha3 : a % 3 = 1) (s b : Nat) (hs : 2 ≤ s) (hb1 : 1 ≤ b) (hb3 : b % 3 = 2) (hab : a - 1 = 3^s * b) : hasTernaryTwo (4^a) = true` |
| 3779 | theorem | `div_add_of_dvd` | `theorem div_add_of_dvd (a b c : Nat) (hpos : 0 < a) (hdvd : a ∣ b) : (b + c) / a = b / a + c / a` |
| 3792 | theorem | `four_mul_mod3_eq` | `theorem four_mul_mod3_eq (n : Nat) : (4 * n) % 3 = n % 3` |
| 3795 | theorem | `four_mul_d2_equation` | `theorem four_mul_d2_equation (X p : Nat) (hp : 1 ≤ p) (hX_div : X / 3^p % 3 = 2) : (4 * X) / 3^p % 3 = (2 + (4 * (X % 3^p)) / 3^p) % 3` |
| 3816 | theorem | `gst_duality_carry0` | `theorem gst_duality_carry0 (R : Nat) (p : Nat) (hp1 : 1 ≤ p) (hp_d2 : R / 3^p % 3 = 2) (hcarry0 : (4 * (R % 3^p)) / 3^p % 3 = 0) : hasTernaryTwo (4 * R) = true` |
| 3826 | theorem | `gst_duality_carry1` | `theorem gst_duality_carry1 (R : Nat) (p : Nat) (hp1 : 1 ≤ p) (hp_d2 : R / 3^p % 3 = 2) (hcarry1 : (4 * (R % 3^p)) / 3^p % 3 = 1) (hnext_d2 : R / 3^(p+1) % 3 = 2) : hasTernaryTwo (4 * R) = true` |
| 3880 | theorem | `gst_duality` | `theorem gst_duality (R : Nat) (hR_mod3 : R % 3 = 1) (hR_has : hasTernaryTwo R = true) (h_creation : ∃ p : Nat, 1 ≤ p ∧ R / 3^p % 3 = 2 ∧ ((4 * (R % 3^p)) / 3^p % 3 = 0 ∨ ((4 * (R % 3^p)) / 3^p % 3 = 1 ∧ R / 3^(p+1) % 3 = 2))) : hasTernaryTwo (4 * R) = true` |
| 3898 | theorem | `h_creation_4pow_survive` | `theorem h_creation_4pow_survive (k : Nat) (hk5 : 5 ≤ k) (hv3k : 1 ≤ v3 k) (hb3 : (k / 3^(v3 k)) % 3 = 2) : ∃ p : Nat, 1 ≤ p ∧ (4^k) / 3^p % 3 = 2 ∧ ((4 * ((4^k) % 3^p)) / 3^p % 3 = 0 ∨ ((4 * ((4^k) % 3^p)) / 3^p % 3 = 1 ∧ (4^k) / 3^(p+1) % 3 = 2))` |
| 3958 | theorem | `digit_identity` | `theorem digit_identity (n p : Nat) : n / 3^p % 3 = (n % 3^(p+1)) / 3^p % 3` |
| 4033 | theorem | `four_mul_mod_eq` | `theorem four_mul_mod_eq (R p : Nat) (hp : 1 ≤ p) : (4 * R) % 3^p = (4 * (R % 3^p)) % 3^p` |
| 4059 | theorem | `carry_four_mul_eq` | `theorem carry_four_mul_eq (R p : Nat) (hp : 1 ≤ p) : (4 * ((4 * R) % 3^p)) / 3^p % 3 = (4 * ((4 * (R % 3^p)) % 3^p)) / 3^p % 3` |
| 4068 | theorem | `carry_four_mul_bound` | `theorem carry_four_mul_bound (R p : Nat) (hp : 1 ≤ p) : (4 * ((4 * R) % 3^p)) / 3^p < 4` |
| 4091 | theorem | `hCreationCheck_univ` | `theorem hCreationCheck_univ : ∀ k < 501, 5 ≤ k → k = 7 ∨ ∃ p < 50, 1 ≤ p ∧ (powMod 4 k (3^(p+1))) / 3^p % 3 = 2 ∧ ((4 * (powMod 4 k (3^p))) / 3^p % 3 = 0 ∨ ((4 * (powMod 4 k (3^p))) / 3^p % 3 = 1 ∧ (powMod 4 k (3^(p+2))) / 3^(p+1) % 3 = 2))` |
| 4108 | theorem | `hasTernaryTwo_first_pos` | `theorem hasTernaryTwo_first_pos (n : Nat) (h : hasTernaryTwo n = true) : ∃ q : Nat, n / 3^q % 3 = 2 ∧ ∀ p, p < q → n / 3^p % 3 ≠ 2` |
| 4139 | theorem | `three_pow_mod2` | `theorem three_pow_mod2 (q : Nat) : 3^q % 2 = 1` |
| 4146 | theorem | `mod_bound_all_digits_le_one` | `theorem mod_bound_all_digits_le_one (n q : Nat) (h_d0 : n % 3 ≤ 1) (h_digits : ∀ j, 1 ≤ j → j < q → n / 3^j % 3 ≤ 1) : n % 3^q ≤ (3^q - 1) / 2` |
| 4207 | theorem | `first_d2_carry_ne_2` | `theorem first_d2_carry_ne_2 (n q : Nat) (h_qfirst : ∀ p, p < q → n / 3^p % 3 ≠ 2) (_h_d2 : n / 3^q % 3 = 2) (h_d0 : n % 3 ≤ 1) : (4 * (n % 3^q)) / 3^q % 3 ≠ 2` |
| 4232 | theorem | `first_d2_carry_lt_two` | `theorem first_d2_carry_lt_two (n q : Nat) (h_qfirst : ∀ p, p < q → n / 3^p % 3 ≠ 2) (_h_d2 : n / 3^q % 3 = 2) (h_d0 : n % 3 ≤ 1) : (4 * (n % 3^q)) / 3^q < 2` |
| 4248 | theorem | `four_mul_digit_equation` | `theorem four_mul_digit_equation (X p : Nat) (hp : 1 ≤ p) : (4 * X) / 3^p % 3 = (X / 3^p % 3 + (4 * (X % 3^p)) / 3^p) % 3` |
| 4269 | theorem | `carry_propagation` | `theorem carry_propagation (R p : Nat) (hp : 1 ≤ p) : (4 * (R % 3^(p+1))) / 3^(p+1) = ((4 * (R % 3^p)) / 3^p + 4 * (R / 3^p % 3)) / 3` |
| 4303 | theorem | `carry_reset_after_d2` | `theorem carry_reset_after_d2 (R p : Nat) (hp : 1 ≤ p) (h_carry : (4 * (R % 3^p)) / 3^p = 1 ∨ (4 * (R % 3^p)) / 3^p = 2) (h_d2 : R / 3^p % 3 = 2) : (4 * (R % 3^(p+1))) / 3^(p+1) = 3` |
| 4313 | theorem | `carry_bound` | `theorem carry_bound (R p : Nat) (hp : 1 ≤ p) : (4 * (R % 3^p)) / 3^p < 4` |
| 4326 | theorem | `highest_d2_carry` | `theorem highest_d2_carry (R h : Nat) (hh : 1 ≤ h) (h_d2 : R / 3^h % 3 = 2) : (4 * (R % 3^(h+1))) / 3^(h+1) = 2 ∨ (4 * (R % 3^(h+1))) / 3^(h+1) = 3` |
| 4347 | theorem | `bridge_carry_zero` | `theorem bridge_carry_zero (k : Nat) (hk : 2 ≤ k) : (4 * ((4^k) % 3^(2*k))) / 3^(2*k) = 0` |
| 4414 | theorem | `carry_zero_exists_after` | `theorem carry_zero_exists_after (k : Nat) (hk : 2 ≤ k) (q : Nat) (hq : q < 2*k) : ∃ p, q ≤ p ∧ p ≤ 2*k ∧ (4 * ((4^k) % 3^p)) / 3^p % 3 = 0` |
| 4426 | theorem | `carry_state3_all_ones_imp_state2` | `theorem carry_state3_all_ones_imp_state2 (R : Nat) (p : Nat) (hp : 1 ≤ p) : ∀ N, p ≤ N → (4 * (R % 3^p)) / 3^p = 3 → (∀ j, p ≤ j → j < N → R / 3^j % 3 = 1) → (N = p ∨ (4 * (R % 3^N)) / 3^N = 2)` |
| 4464 | theorem | `carry_state2_all_ones_imp_state2` | `theorem carry_state2_all_ones_imp_state2 (R : Nat) (p : Nat) (hp : 1 ≤ p) : ∀ N, p ≤ N → (4 * (R % 3^p)) / 3^p = 2 → (∀ j, p ≤ j → j < N → R / 3^j % 3 = 1) → (4 * (R % 3^N)) / 3^N = 2` |
| 4501 | theorem | `bridge_forces_non_one` | `theorem bridge_forces_non_one (R : Nat) (p N : Nat) (hp : 1 ≤ p) (hN : p < N) (h_state3 : (4 * (R % 3^p)) / 3^p = 3) (h_bridge : (4 * (R % 3^N)) / 3^N = 0) : ∃ j, p ≤ j ∧ j < N ∧ R / 3^j % 3 ≠ 1` |
| 4520 | theorem | `carry_state_after_zero` | `theorem carry_state_after_zero (R p : Nat) (hp : 1 ≤ p) (h_c1 : (4 * (R % 3^p)) / 3^p = 1 ∨ (4 * (R % 3^p)) / 3^p = 2 ∨ (4 * (R % 3^p)) / 3^p = 3) (h_digit : R / 3^p % 3 = 0) : (4 * (R % 3^(p+1))) / 3^(p+1) = 0 ∨ (4 * (R % 3^(p+1))) / 3^(p+1) = 1` |
| 4533 | theorem | `carry_state_after_two` | `theorem carry_state_after_two (R p : Nat) (hp : 1 ≤ p) (h_c1 : (4 * (R % 3^p)) / 3^p = 1 ∨ (4 * (R % 3^p)) / 3^p = 2 ∨ (4 * (R % 3^p)) / 3^p = 3) (h_digit : R / 3^p % 3 = 2) : (4 * (R % 3^(p+1))) / 3^(p+1) = 3` |
| 4549 | theorem | `carry_in_123` | `theorem carry_in_123 (R p : Nat) (hp : 1 ≤ p) (h_ne0 : (4 * (R % 3^p)) / 3^p ≠ 0) : (4 * (R % 3^p)) / 3^p = 1 ∨ (4 * (R % 3^p)) / 3^p = 2 ∨ (4 * (R % 3^p)) / 3^p = 3` |
| 4563 | theorem | `carry_state1_all_ones_imp_state1` | `theorem carry_state1_all_ones_imp_state1 (R : Nat) (p : Nat) (hp : 1 ≤ p) : ∀ N, p ≤ N → (4 * (R % 3^p)) / 3^p = 1 → (∀ j, p ≤ j → j < N → R / 3^j % 3 = 1) → (4 * (R % 3^N)) / 3^N = 1` |
| 4595 | theorem | `bridge_forces_non_one_state1` | `theorem bridge_forces_non_one_state1 (R : Nat) (p N : Nat) (hp : 1 ≤ p) (hN : p < N) (h_state1 : (4 * (R % 3^p)) / 3^p = 1) (h_bridge : (4 * (R % 3^N)) / 3^N = 0) : ∃ j, p ≤ j ∧ j < N ∧ R / 3^j % 3 ≠ 1` |
| 4612 | theorem | `find_highest_d2` | `theorem find_highest_d2 : ∀ (N R : Nat), 2 ≤ N → R < 3^N → R % 3 ≠ 2 → hasTernaryTwo R = true → ∃ h, 1 ≤ h ∧ h < N ∧ R / 3^h % 3 = 2` |
| 4719 | theorem | `div_sub_of_mul_dvd` | `theorem div_sub_of_mul_dvd (a b c : Nat) (hbc : b * c <= a) (hc : 0 < c) : (a - b * c) / c = a / c - b` |
| 4735 | theorem | `bridge_forces_non_one_state2` | `theorem bridge_forces_non_one_state2 (R : Nat) (p N : Nat) (hp : 1 ≤ p) (hN : p < N) (h_state2 : (4 * (R % 3^p)) / 3^p = 2) (h_bridge : (4 * (R % 3^N)) / 3^N = 0) : ∃ j, p ≤ j ∧ j < N ∧ R / 3^j % 3 ≠ 1` |
| 4759 | inductive | `GSTSpace` | `inductive GSTSpace where \| gstPlus \| altMinus \| null deriving DecidableEq, Repr /-- Carry coordinate `y` at position `p`. -/ def gstCarry (R p : Nat) : Nat` |
| 4766 | def | `gstCarry` | `def gstCarry (R p : Nat) : Nat` |
| 4769 | def | `gstDigit` | `def gstDigit (R p : Nat) : Nat` |
| 4772 | def | `gstWindow9` | `def gstWindow9 (R p : Nat) : Nat` |
| 4775 | def | `gstDescent` | `def gstDescent (R p : Nat) : Nat` |
| 4778 | def | `gstSpaceAt` | `def gstSpaceAt (R p : Nat) : GSTSpace` |
| 4785 | structure | `GSTGraphNode` | `structure GSTGraphNode (R N : Nat) where x : Nat xNext : Nat y : Nat yPrime : GSTSpace z : Nat zPrime : Nat nAxis : Nat × Nat xNext_eq : xNext = x + 1 y_eq : y = gstCarry R x yPrime_eq : yPrime = gstSpaceAt R x z_eq : z = gstDigit R x zPrime_eq : zPrime = N - x` |
| 4801 | def | `gstGraphNode` | `def gstGraphNode (R N p : Nat) : GSTGraphNode R N where x` |
| 4818 | def | `GSTForwardEdge` | `def GSTForwardEdge {R N : Nat} (u v : GSTGraphNode R N) : Prop` |
| 4822 | def | `GSTGraphWitness` | `def GSTGraphWitness (R N p : Nat) : Prop` |
| 4828 | theorem | `gstGoodSpace_carry_mod3_zero` | `theorem gstGoodSpace_carry_mod3_zero (R p : Nat) (hgood : gstSpaceAt R p = .gstPlus ∨ gstSpaceAt R p = .null) : gstCarry R p % 3 = 0` |
| 4839 | theorem | `gstGraphWitness_to_carry_mod3` | `theorem gstGraphWitness_to_carry_mod3 {R N p : Nat} (h : GSTGraphWitness R N p) : 1 ≤ p ∧ p < N ∧ gstDigit R p = 2 ∧ gstCarry R p % 3 = 0` |
| 4853 | theorem | `gstSpaceAt_of_carry_one_or_two` | `theorem gstSpaceAt_of_carry_one_or_two (R p : Nat) (h : gstCarry R p = 1 ∨ gstCarry R p = 2) : gstSpaceAt R p = .altMinus` |
| 4858 | theorem | `gstGraphNode_forward` | `theorem gstGraphNode_forward (R N p : Nat) : GSTForwardEdge (gstGraphNode R N p) (gstGraphNode R N (p + 1))` |
| 4862 | theorem | `gstDescent_forward_exact` | `theorem gstDescent_forward_exact (R p : Nat) : gstDescent R (p + 1) = gstDescent R p / 3` |
| 4866 | theorem | `gstDigit_eq_descent_mod` | `theorem gstDigit_eq_descent_mod (R p : Nat) : gstDigit R p = gstDescent R p % 3` |
| 4871 | def | `gstStepCarry` | `def gstStepCarry (C d : Nat) : Nat` |
| 4874 | def | `gstOutputDigit` | `def gstOutputDigit (C d : Nat) : Nat` |
| 4877 | def | `gstStep` | `def gstStep (C d : Nat) : Nat × Nat` |
| 4880 | theorem | `gstCarry_forward_exact` | `theorem gstCarry_forward_exact (R p : Nat) (hp : 1 ≤ p) : gstCarry R (p + 1) = gstStepCarry (gstCarry R p) (gstDigit R p)` |
| 4884 | theorem | `gstOutputDigit_forward_exact` | `theorem gstOutputDigit_forward_exact (R p : Nat) (hp : 1 ≤ p) : (4 * R) / 3^p % 3 = gstOutputDigit (gstCarry R p) (gstDigit R p)` |
| 4889 | theorem | `gstCarry_lt_four` | `theorem gstCarry_lt_four (R p : Nat) (hp : 1 ≤ p) : gstCarry R p < 4` |
| 4892 | theorem | `gstDigit_lt_three` | `theorem gstDigit_lt_three (R p : Nat) : gstDigit R p < 3` |
| 4896 | theorem | `gstDigit_mul_three_shift` | `theorem gstDigit_mul_three_shift (R j : Nat) : gstDigit (3 * R) (j + 1) = gstDigit R j` |
| 4904 | theorem | `gstCarry_mul_three_shift` | `theorem gstCarry_mul_three_shift (R j : Nat) : gstCarry (3 * R) (j + 1) = gstCarry R j` |
| 4912 | theorem | `gstSpace_mul_three_shift` | `theorem gstSpace_mul_three_shift (R j : Nat) : gstSpaceAt (3 * R) (j + 1) = gstSpaceAt R j` |
| 4918 | theorem | `gst_hCreation_exists_iff_pure` | `theorem gst_hCreation_exists_iff_pure (R : Nat) : (∃ p, 1 ≤ p ∧ gstDigit R p = 2 ∧ (gstCarry R p % 3 = 0 ∨ (gstCarry R p % 3 = 1 ∧ gstDigit R (p + 1) = 2))) ↔ ∃ q, 1 ≤ q ∧ gstDigit R q = 2 ∧ gstCarry R q % 3 = 0` |
| 4940 | theorem | `gst_pure_lift_or_forced_cascade` | `theorem gst_pure_lift_or_forced_cascade (R p : Nat) (hp : 1 ≤ p) (hd : gstDigit R p = 2) (hgood : gstCarry R p = 0 ∨ gstCarry R p = 3) : (gstDigit (4 * R) p = 2 ∧ (gstCarry (4 * R) p = 0 ∨ gstCarry (4 * R) p = 3)) ∨ (gstDigit (4 * R) p = 2 ∧ (gstCarry (4 * R) p = 1 ∨ gstCarry (4 * R) p = 2) ∧ gstCarry (4 * R) (p + 1) = 3)` |
| 4970 | theorem | `gstStepCarry_table` | `theorem gstStepCarry_table : gstStepCarry 0 0 = 0 ∧ gstStepCarry 0 1 = 1 ∧ gstStepCarry 0 2 = 2 ∧ gstStepCarry 1 0 = 0 ∧ gstStepCarry 1 1 = 1 ∧ gstStepCarry 1 2 = 3 ∧ gstStepCarry 2 0 = 0 ∧ gstStepCarry 2 1 = 2 ∧ gstStepCarry 2 2 = 3 ∧ gstStepCarry 3 0 = 1 ∧ gstStepCarry 3 1 = 2 ∧ gstStepCarry 3 2 = 3` |
| 4978 | theorem | `gstStep_table` | `theorem gstStep_table : gstStep 0 0 = (0, 0) ∧ gstStep 0 1 = (1, 1) ∧ gstStep 0 2 = (2, 2) ∧ gstStep 1 0 = (1, 0) ∧ gstStep 1 1 = (2, 1) ∧ gstStep 1 2 = (0, 3) ∧ gstStep 2 0 = (2, 0) ∧ gstStep 2 1 = (0, 2) ∧ gstStep 2 2 = (1, 3) ∧ gstStep 3 0 = (0, 1) ∧ gstStep 3 1 = (1, 2) ∧ gstStep 3 2 = (2, 3)` |
| 4988 | theorem | `gstStepCarry_product_bounded` | `theorem gstStepCarry_product_bounded (C d : Nat) (hC : C < 4) (hd : d < 3) : gstStepCarry C d < 4` |
| 4996 | def | `GSTBadPair` | `def GSTBadPair (C d : Nat) : Prop` |
| 5001 | theorem | `gstBadPair_classifier` | `theorem gstBadPair_classifier (C d : Nat) (hC : C < 4) (hd : d < 3) : GSTBadPair C d ↔ (((C = 0 ∨ C = 3) ∧ (d = 0 ∨ d = 1)) ∨ ((C = 1 ∨ C = 2) ∧ (d = 0 ∨ d = 1 ∨ d = 2)))` |
| 5009 | theorem | `gstForward_from_null` | `theorem gstForward_from_null (R p : Nat) (hp : 1 ≤ p) (hC : gstCarry R p = 0) : (gstDigit R p = 0 → gstCarry R (p + 1) = 0) ∧ (gstDigit R p = 1 → gstCarry R (p + 1) = 1) ∧ (gstDigit R p = 2 → gstCarry R (p + 1) = 2)` |
| 5021 | theorem | `gstForward_from_gstPlus` | `theorem gstForward_from_gstPlus (R p : Nat) (hp : 1 ≤ p) (hC : gstCarry R p = 3) : (gstDigit R p = 0 → gstCarry R (p + 1) = 1) ∧ (gstDigit R p = 1 → gstCarry R (p + 1) = 2) ∧ (gstDigit R p = 2 → gstCarry R (p + 1) = 3)` |
| 5033 | theorem | `gstForward_from_altOne` | `theorem gstForward_from_altOne (R p : Nat) (hp : 1 ≤ p) (hC : gstCarry R p = 1) : (gstDigit R p = 0 → gstCarry R (p + 1) = 0) ∧ (gstDigit R p = 1 → gstCarry R (p + 1) = 1) ∧ (gstDigit R p = 2 → gstCarry R (p + 1) = 3)` |
| 5045 | theorem | `gstForward_from_altTwo` | `theorem gstForward_from_altTwo (R p : Nat) (hp : 1 ≤ p) (hC : gstCarry R p = 2) : (gstDigit R p = 0 → gstCarry R (p + 1) = 0) ∧ (gstDigit R p = 1 → gstCarry R (p + 1) = 2) ∧ (gstDigit R p = 2 → gstCarry R (p + 1) = 3)` |
| 5059 | theorem | `gst_first_d2_navigation` | `theorem gst_first_d2_navigation (R q : Nat) (hq : 1 ≤ q) (hfirst : ∀ p, p < q → gstDigit R p ≠ 2) (hd2 : gstDigit R q = 2) (hd0 : R % 3 ≤ 1) : gstCarry R q = 0 ∨ (gstCarry R q = 1 ∧ gstCarry R (q + 1) = 3)` |
| 5074 | theorem | `gst_bridge_is_null` | `theorem gst_bridge_is_null (k : Nat) (hk : 2 ≤ k) : gstSpaceAt (4^k) (2*k) = .null` |
| 5079 | theorem | `gstGraphNode_bridge_is_null` | `theorem gstGraphNode_bridge_is_null (k : Nat) (hk : 2 ≤ k) : (gstGraphNode (4^k) (2*k) (2*k)).yPrime = .null` |
| 5083 | theorem | `gstGraphNode_bridge_distance_decreases` | `theorem gstGraphNode_bridge_distance_decreases (R N p : Nat) (hp : p < N) : (gstGraphNode R N (p + 1)).zPrime < (gstGraphNode R N p).zPrime` |
| 5088 | theorem | `gstGraphWitness_of_null` | `theorem gstGraphWitness_of_null (R N p : Nat) (hp1 : 1 ≤ p) (hpN : p < N) (hd2 : gstDigit R p = 2) (hnull : gstCarry R p = 0) : GSTGraphWitness R N p` |
| 5093 | theorem | `gstGraphWitness_of_gstPlus` | `theorem gstGraphWitness_of_gstPlus (R N p : Nat) (hp1 : 1 ≤ p) (hpN : p < N) (hd2 : gstDigit R p = 2) (hplus : gstCarry R p = 3) : GSTGraphWitness R N p` |
| 5102 | def | `gstNavigationConstant` | `def gstNavigationConstant (s b : Nat) : Nat` |
| 5108 | def | `GSTNavigationWitness` | `def GSTNavigationWitness (R : Nat) : Prop` |
| 5114 | theorem | `gstBadTrace_of_no_navigation_witness` | `theorem gstBadTrace_of_no_navigation_witness (R : Nat) (hno : ¬ GSTNavigationWitness R) (j : Nat) : GSTBadPair (gstCarry R j) (gstDigit R j)` |
| 5127 | theorem | `gstNavigationWitness_iff_not_badTrace` | `theorem gstNavigationWitness_iff_not_badTrace (R : Nat) : GSTNavigationWitness R ↔ ¬ (∀ j, GSTBadPair (gstCarry R j) (gstDigit R j))` |
| 5146 | theorem | `gstNavigationWitness_mul_three` | `theorem gstNavigationWitness_mul_three (R : Nat) (h : GSTNavigationWitness R) : GSTNavigationWitness (3 * R)` |
| 5155 | theorem | `gstNavigationWitness_of_digit_carry_zero` | `theorem gstNavigationWitness_of_digit_carry_zero (R j : Nat) (hd : gstDigit R j = 2) (hC : gstCarry R j = 0) : GSTNavigationWitness R` |
| 5160 | theorem | `gstNavigationWitness_of_digit_carry_three` | `theorem gstNavigationWitness_of_digit_carry_three (R j : Nat) (hd : gstDigit R j = 2) (hC : gstCarry R j = 3) : GSTNavigationWitness R` |
| 5167 | theorem | `gst_navigation_origin` | `theorem gst_navigation_origin (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0) : gstDigit (4^(3^s * b)) (s + 1) = b % 3 ∧ gstCarry (4^(3^s * b)) (s + 1) = 0` |
| 5209 | theorem | `gst_navigation_constant_b2_witness` | `theorem gst_navigation_constant_b2_witness (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 = 2) : GSTNavigationWitness (gstNavigationConstant s b)` |
| 5220 | theorem | `gst_navigation_decomposition` | `theorem gst_navigation_decomposition (s b : Nat) (hs : 1 ≤ s) : 4^(3^s * b) = 1 + 3^(s+1) * gstNavigationConstant s b` |
| 5251 | theorem | `gst_orthogonal_origin_split` | `theorem gst_orthogonal_origin_split (s b j : Nat) (hs : 1 ≤ s) : 4^(3^s * b) = 1 + 3^(s + 1 + j) * gstDescent (gstNavigationConstant s b) j + 3^(s + 1) * (gstNavigationConstant s b % 3^j)` |
| 5275 | theorem | `gst_orthogonal_origin_fingerprint` | `theorem gst_orthogonal_origin_fingerprint (s b j : Nat) (hs : 1 ≤ s) : 4^(3^s * b) % 3^(s + 1 + j) = (1 + 3^(s + 1) * (gstNavigationConstant s b % 3^j)) % 3^(s + 1 + j)` |
| 5294 | theorem | `gst_orthogonal_badTrace_system` | `theorem gst_orthogonal_badTrace_system (s b j : Nat) (hs : 1 ≤ s) (hno : ¬ GSTNavigationWitness (gstNavigationConstant s b)) : 4^(3^s * b) % 3^(s + 1 + j) = (1 + 3^(s + 1) * (gstNavigationConstant s b % 3^j)) % 3^(s + 1 + j) ∧ (((gstCarry (gstNavigationConstant s b) j = 0 ∨ gstCarry (gstNavigationConstant s b) j = 3) ∧ (gstDigit (gstNavigationConstant s b) j = 0 ∨ gstDigit (gstNavigationConstant s b) j = 1)) ∨ ((gstCarry (gstNavigationConstant s b) j = 1 ∨ gstCarry (gstNavigationConstant s b) j = 2) ∧ (gstDigit (gstNavigationConstant s b) j = 0 ∨ gstDigit (gstNavigationConstant s b) j = 1 ∨` |
| 5320 | theorem | `gst_navigation_constant_b1_recurrence` | `theorem gst_navigation_constant_b1_recurrence (s m : Nat) (hs : 1 ≤ s) : gstNavigationConstant s (1 + 3*m) = c s + 3 * 4^(3^s) * gstNavigationConstant (s+1) m` |
| 5358 | theorem | `gst_generalized_navigation_algebra` | `theorem gst_generalized_navigation_algebra (D A c0 Q Qnext K : Nat) (hD : 0 < D) (hA : A = 1 + D*c0) (hQ : 1 + D*Q = A * (1 + D*K*Qnext)) : Q = c0 + K*A*Qnext` |
| 5378 | theorem | `gst_navigation_constant_general_recurrence` | `theorem gst_navigation_constant_general_recurrence (s k m : Nat) (hs : 1 ≤ s) : gstNavigationConstant s (1 + 3^k*m) = c s + 3^k * 4^(3^s) * gstNavigationConstant (s+k) m` |
| 5408 | theorem | `gst_affine_prefix_mod` | `theorem gst_affine_prefix_mod (c0 A T k j : Nat) (hj : j ≤ k) : (c0 + 3^k*A*T) % 3^j = c0 % 3^j` |
| 5416 | theorem | `gst_affine_prefix_carry` | `theorem gst_affine_prefix_carry (c0 A T k j : Nat) (hj : j ≤ k) : gstCarry (c0 + 3^k*A*T) j = gstCarry c0 j` |
| 5420 | theorem | `gst_affine_prefix_digit` | `theorem gst_affine_prefix_digit (c0 A T k j : Nat) (hj : j < k) : gstDigit (c0 + 3^k*A*T) j = gstDigit c0 j` |
| 5429 | theorem | `gst_affine_prefix_witness` | `theorem gst_affine_prefix_witness (c0 A T k j : Nat) (hj : j < k) (h : gstDigit c0 j = 2 ∧ (gstSpaceAt c0 j = .gstPlus ∨ gstSpaceAt c0 j = .null)) : gstDigit (c0 + 3^k*A*T) j = 2 ∧ (gstSpaceAt (c0 + 3^k*A*T) j = .gstPlus ∨ gstSpaceAt (c0 + 3^k*A*T) j = .null)` |
| 5443 | theorem | `gst_div_add_of_dvd` | `theorem gst_div_add_of_dvd (a b c0 : Nat) (hpos : 0 < a) (hdvd : a ∣ b) : (b + c0) / a = b / a + c0 / a` |
| 5458 | theorem | `gst_affine_cut_digit` | `theorem gst_affine_cut_digit (c0 A T k : Nat) : gstDigit (c0 + 3^k*A*T) k = (gstDigit c0 k + (A % 3) * (T % 3)) % 3` |
| 5483 | theorem | `gst_affine_cut_pure` | `theorem gst_affine_cut_pure (c0 A T k r : Nat) (hA : A % 3 = 1) (hT : T % 3 = r) (hd : (gstDigit c0 k + r) % 3 = 2) (hC : gstCarry c0 k = 0 ∨ gstCarry c0 k = 3) : gstDigit (c0 + 3^k*A*T) k = 2 ∧ (gstCarry (c0 + 3^k*A*T) k = 0 ∨ gstCarry (c0 + 3^k*A*T) k = 3)` |
| 5498 | theorem | `gst_exact_residue_graph_transport` | `theorem gst_exact_residue_graph_transport (P T c0 k j : Nat) (hc0 : c0 < 3^k) (hmargin : 4*c0 < 3^k) (hres0 : P % 3^(k+j) = c0 + 3^k * (T % 3^j)) (hres1 : P % 3^(k+j+1) = c0 + 3^k * (T % 3^(j+1))) : gstDigit P (k+j) = gstDigit T j ∧ gstCarry P (k+j) = gstCarry T j` |
| 5532 | theorem | `gst_badPair_descends_at_transportable_vertex` | `theorem gst_badPair_descends_at_transportable_vertex (P T c0 k j : Nat) (hc0 : c0 < 3^k) (hmargin : 4*c0 < 3^k) (hres0 : P % 3^(k+j) = c0 + 3^k * (T % 3^j)) (hres1 : P % 3^(k+j+1) = c0 + 3^k * (T % 3^(j+1))) (hparent : GSTBadPair (gstCarry P (k+j)) (gstDigit P (k+j))) : GSTBadPair (gstCarry T j) (gstDigit T j)` |
| 5544 | theorem | `gst_shifted_residue_exact` | `theorem gst_shifted_residue_exact (c0 X T k q : Nat) (hc0 : c0 < 3^k) (hX : X % 3^q = T % 3^q) : (c0 + 3^k*X) % 3^(k+q) = c0 + 3^k*(T % 3^q)` |
| 5568 | theorem | `gst_origin_block_graph_transport` | `theorem gst_origin_block_graph_transport (P X T c0 k j : Nat) (hP : P = c0 + 3^k*X) (hc0 : c0 < 3^k) (hmargin : 4*c0 < 3^k) (hX0 : X % 3^j = T % 3^j) (hX1 : X % 3^(j+1) = T % 3^(j+1)) : gstDigit P (k+j) = gstDigit T j ∧ gstCarry P (k+j) = gstCarry T j` |
| 5583 | theorem | `gst_navigation_affine_split` | `theorem gst_navigation_affine_split (s k m : Nat) (hs : 1 ≤ s) : gstNavigationConstant s (1 + 3^k*m) = c s % 3^k + 3^k * (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m)` |
| 5600 | theorem | `gst_affine_shift_digit_exact` | `theorem gst_affine_shift_digit_exact (c0 X k j : Nat) (hc0 : c0 < 3^k) : gstDigit (c0 + 3^k*X) (k+j) = gstDigit X j` |
| 5611 | theorem | `gst_affine_shift_carry_exact` | `theorem gst_affine_shift_carry_exact (c0 X k j : Nat) (hc0 : c0 < 3^k) : gstCarry (c0 + 3^k*X) (k+j) = ((4*c0) / 3^k + 4*(X % 3^j)) / 3^j` |
| 5628 | theorem | `gst_navigation_affine_product_state` | `theorem gst_navigation_affine_product_state (s k m j : Nat) (hs : 1 ≤ s) : let X` |
| 5643 | theorem | `gst_navigation_tail_congruent` | `theorem gst_navigation_tail_congruent (s k m q : Nat) (hs : 1 ≤ s) (hq : q ≤ s+1) (hzero : (c s / 3^k) % 3^q = 0) : (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^q = gstNavigationConstant (s+k) m % 3^q` |
| 5665 | theorem | `gst_navigation_block_graph_transport` | `theorem gst_navigation_block_graph_transport (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hmargin : 4 * (c s % 3^k) < 3^k) (hzero0 : (c s / 3^k) % 3^j = 0) (hzero1 : (c s / 3^k) % 3^(j+1) = 0) : gstDigit (gstNavigationConstant s (1 + 3^k*m)) (k+j) = gstDigit (gstNavigationConstant (s+k) m) j ∧ gstCarry (gstNavigationConstant s (1 + 3^k*m)) (k+j) = gstCarry (gstNavigationConstant (s+k) m) j` |
| 5686 | theorem | `gst_navigation_badPair_descends_on_zero_block` | `theorem gst_navigation_badPair_descends_on_zero_block (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hmargin : 4 * (c s % 3^k) < 3^k) (hzero0 : (c s / 3^k) % 3^j = 0) (hzero1 : (c s / 3^k) % 3^(j+1) = 0) (hparent : GSTBadPair (gstCarry (gstNavigationConstant s (1 + 3^k*m)) (k+j)) (gstDigit (gstNavigationConstant s (1 + 3^k*m)) (k+j))) : GSTBadPair (gstCarry (gstNavigationConstant (s+k) m) j) (gstDigit (gstNavigationConstant (s+k) m) j)` |
| 5703 | theorem | `gst_navigation_witness_of_transportable_child` | `theorem gst_navigation_witness_of_transportable_child (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hmargin : 4 * (c s % 3^k) < 3^k) (hzero0 : (c s / 3^k) % 3^j = 0) (hzero1 : (c s / 3^k) % 3^(j+1) = 0) (hchild : gstDigit (gstNavigationConstant (s+k) m) j = 2 ∧ (gstSpaceAt (gstNavigationConstant (s+k) m) j = .gstPlus ∨ gstSpaceAt (gstNavigationConstant (s+k) m) j = .null)) : GSTNavigationWitness (gstNavigationConstant s (1 + 3^k*m))` |
| 5723 | theorem | `gst_navigation_constant_cut_witness` | `theorem gst_navigation_constant_cut_witness (s k m r : Nat) (hs : 1 ≤ s) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) (hr : m % 3 = r) (hd : (gstDigit (c s) k + r) % 3 = 2) (hC : gstCarry (c s) k = 0 ∨ gstCarry (c s) k = 3) : GSTNavigationWitness (gstNavigationConstant s (1 + 3^k*m))` |
| 5744 | theorem | `gst_navigation_constant_cut_k2_b1` | `theorem gst_navigation_constant_cut_k2_b1 (s m : Nat) (hs : 2 ≤ s) (hm : 1 ≤ m) (hm1 : m % 3 = 1) : GSTNavigationWitness (gstNavigationConstant s (1 + 3^2*m))` |
| 5765 | theorem | `gst_navigation_constant_s1_k2_b2` | `theorem gst_navigation_constant_s1_k2_b2 (m : Nat) (hm : 1 ≤ m) (hm2 : m % 3 = 2) : GSTNavigationWitness (gstNavigationConstant 1 (1 + 3^2*m))` |
| 5775 | theorem | `gst_navigation_constant_s1_cut_b2_large` | `theorem gst_navigation_constant_s1_cut_b2_large (k m : Nat) (hk : 4 ≤ k) (hm : 1 ≤ m) (hm2 : m % 3 = 2) : GSTNavigationWitness (gstNavigationConstant 1 (1 + 3^k*m))` |
| 5798 | theorem | `gst_navigation_constant_s3_k4_b1` | `theorem gst_navigation_constant_s3_k4_b1 (m : Nat) (hm : 1 ≤ m) (hm1 : m % 3 = 1) : GSTNavigationWitness (gstNavigationConstant 3 (1 + 3^4*m))` |
| 5806 | theorem | `gst_navigation_constant_s3_k6_b2` | `theorem gst_navigation_constant_s3_k6_b2 (m : Nat) (hm : 1 ≤ m) (hm2 : m % 3 = 2) : GSTNavigationWitness (gstNavigationConstant 3 (1 + 3^6*m))` |
| 5815 | theorem | `gst_navigation_constant_mul3` | `theorem gst_navigation_constant_mul3 (s m : Nat) (hs : 1 ≤ s) : gstNavigationConstant s (3*m) = 3 * gstNavigationConstant (s+1) m` |
| 5839 | theorem | `gst_navigation_constant_mul3_witness` | `theorem gst_navigation_constant_mul3_witness (s m : Nat) (hs : 1 ≤ s) (h : GSTNavigationWitness (gstNavigationConstant (s + 1) m)) : GSTNavigationWitness (gstNavigationConstant s (3 * m))` |
| 5845 | theorem | `gstNavigationConstant_one` | `theorem gstNavigationConstant_one (s : Nat) (hs : 1 ≤ s) : gstNavigationConstant s 1 = c s` |
| 5858 | theorem | `gst_navigation_constant_one_witness` | `theorem gst_navigation_constant_one_witness (s : Nat) (hs : 4 ≤ s) : gstDigit (gstNavigationConstant s 1) 4 = 2 ∧ gstCarry (gstNavigationConstant s 1) 4 = 0` |
| 5871 | theorem | `gst_navigation_constant_one_witness_s2` | `theorem gst_navigation_constant_one_witness_s2 : GSTNavigationWitness (gstNavigationConstant 2 1)` |
| 5876 | theorem | `gst_navigation_constant_one_witness_s3` | `theorem gst_navigation_constant_one_witness_s3 : GSTNavigationWitness (gstNavigationConstant 3 1)` |
| 5880 | theorem | `gst_navigation_constant_one_witness_all` | `theorem gst_navigation_constant_one_witness_all (s : Nat) (hs : 2 ≤ s) : GSTNavigationWitness (gstNavigationConstant s 1)` |
| 5893 | def | `GSTLargePrefixClosed` | `def GSTLargePrefixClosed (s k : Nat) : Prop` |
| 5899 | theorem | `gst_navigation_constant_large_prefix_witness` | `theorem gst_navigation_constant_large_prefix_witness (s k m : Nat) (hs : 1 ≤ s) (hlarge : GSTLargePrefixClosed s k) : GSTNavigationWitness (gstNavigationConstant s (1 + 3^k*m))` |
| 5921 | def | `GSTSmallShiftNavigationLift` | `def GSTSmallShiftNavigationLift : Prop` |
| 5930 | theorem | `gst_navigation_witness_all_of_small_shift` | `theorem gst_navigation_witness_all_of_small_shift (hsmall : GSTSmallShiftNavigationLift) : ∀ s b, 1 ≤ s → 1 ≤ b → b % 3 ≠ 0 → (2 ≤ s ∨ 1 < b) → GSTNavigationWitness (gstNavigationConstant s b)` |
| 5964 | def | `GSTOriginClosed` | `def GSTOriginClosed (s k r : Nat) : Prop` |
| 5974 | def | `GSTResidualBoundary` | `def GSTResidualBoundary (s k r : Nat) : Prop` |
| 5980 | theorem | `gst_origin_not_closed_boundary` | `theorem gst_origin_not_closed_boundary (s k r : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hr : r = 1 ∨ r = 2) (hnot : ¬ GSTOriginClosed s k r) : GSTResidualBoundary s k r` |
| 5988 | theorem | `gst_navigation_constant_origin_closed_witness` | `theorem gst_navigation_constant_origin_closed_witness (s k m r : Nat) (hs : 1 ≤ s) (hm : 1 ≤ m) (_hm3 : m % 3 ≠ 0) (hr : m % 3 = r) (hclosed : GSTOriginClosed s k r) : GSTNavigationWitness (gstNavigationConstant s (1 + 3^k*m))` |
| 6004 | def | `GSTResidualNavigationLift` | `def GSTResidualNavigationLift : Prop` |
| 6013 | theorem | `gst_navigation_witness_all_of_residual` | `theorem gst_navigation_witness_all_of_residual (hresidual : GSTResidualNavigationLift) : ∀ s b, 1 ≤ s → 1 ≤ b → b % 3 ≠ 0 → (2 ≤ s ∨ 1 < b) → GSTNavigationWitness (gstNavigationConstant s b)` |
| 6048 | theorem | `gst_navigation_digit_shift` | `theorem gst_navigation_digit_shift (s b j : Nat) : gstDigit (4^(3^s * b)) (s + 1 + j) = gstDigit (gstNavigationConstant s b) j` |
| 6057 | theorem | `gstCarry_forward_exact_all` | `theorem gstCarry_forward_exact_all (R p : Nat) : gstCarry R (p + 1) = gstStepCarry (gstCarry R p) (gstDigit R p)` |
| 6067 | theorem | `gst_navigation_carry_shift` | `theorem gst_navigation_carry_shift (s b j : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0) : gstCarry (4^(3^s * b)) (s + 1 + j) = gstCarry (gstNavigationConstant s b) j` |
| 6083 | theorem | `gst_navigation_space_shift` | `theorem gst_navigation_space_shift (s b j : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0) : gstSpaceAt (4^(3^s * b)) (s + 1 + j) = gstSpaceAt (gstNavigationConstant s b) j` |
| 6092 | theorem | `gst_navigation_position_universal` | `theorem gst_navigation_position_universal (s b j : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0) : (gstDigit (4^(3^s * b)) (s + 1 + j) = 2 ∧ (gstSpaceAt (4^(3^s * b)) (s + 1 + j) = .gstPlus ∨ gstSpaceAt (4^(3^s * b)) (s + 1 + j) = .null)) ↔ (gstDigit (gstNavigationConstant s b) j = 2 ∧ (gstSpaceAt (gstNavigationConstant s b) j = .gstPlus ∨ gstSpaceAt (gstNavigationConstant s b) j = .null))` |
| 6104 | theorem | `gst_navigation_graph_lift` | `theorem gst_navigation_graph_lift (s b j : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0) (hQ : gstDigit (gstNavigationConstant s b) j = 2 ∧ (gstSpaceAt (gstNavigationConstant s b) j = .gstPlus ∨ gstSpaceAt (gstNavigationConstant s b) j = .null)) (hbound : s + 1 + j < 2 * (3^s * b)) : GSTGraphWitness (4^(3^s * b)) (2 * (3^s * b)) (s + 1 + j)` |
| 6117 | theorem | `gst_navigation_position_b2` | `theorem gst_navigation_position_b2 (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 = 2) : let k` |
| 6125 | theorem | `gst_navigation_graph_b2` | `theorem gst_navigation_graph_b2 (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 = 2) : GSTGraphWitness (4^(3^s * b)) (2 * (3^s * b)) (s + 1)` |
| 6153 | theorem | `gst_oscillation_first_witness` | `theorem gst_oscillation_first_witness (R : Nat) (N : Nat) (start : Nat) (hstart_pos : 1 ≤ start) (hstart_lt : start < N) (hd_start : R / 3^start % 3 = 2) (hcm : (4 * (R % 3^start)) / 3^start % 3 = 0) : ∃ p, 1 ≤ p ∧ p < N ∧ R / 3^p % 3 = 2 ∧ (4 * (R % 3^p)) / 3^p % 3 = 0` |
| 6166 | theorem | `gst_oscillation_from_navigation` | `theorem gst_oscillation_from_navigation (R : Nat) (N : Nat) (_h_bridge : (4 * (R % 3^N)) / 3^N = 0) (_hR_lt : R < 3^N) (_hR_mod3 : R % 3 ≠ 2) (_start : Nat) (_hstart_pos : 1 ≤ _start) (_hstart_lt : _start < N) (_hC_lt : (4 * (R % 3^_start)) / 3^_start < 4) (_h_has : hasTernaryTwo R = true) (_hd_start : R / 3^_start % 3 = 2) (hnav : ∃ p, 1 ≤ p ∧ p < N ∧ R / 3^p % 3 = 2 ∧ (4 * (R % 3^p)) / 3^p % 3 = 0) : ∃ p, 1 ≤ p ∧ p < N ∧ R / 3^p % 3 = 2 ∧ (4 * (R % 3^p)) / 3^p % 3 = 0` |
| 6346 | theorem | `all_ones_imp_c1_false` | `theorem all_ones_imp_c1_false (R : Nat) (start N : Nat) (hstart_lt : start < N) (hstart_pos : 1 <= start) (hC_start_3 : (4 * (R % 3^start)) / 3^start = 3) (hC_N_1 : (4 * (R % 3^N)) / 3^N = 1) (hones : forall j, start <= j -> j < N -> R / 3^j % 3 = 1) : False` |
| 6357 | theorem | `h_creation_cascade_lift` | `theorem h_creation_cascade_lift (k s m : Nat) (hs : 2 ≤ s) (hk : k = 3^s * (1 + 3*m)) (p : Nat) (hp1 : 1 ≤ p) (hp_le : p ≤ s - 1) (hd2 : (4^(3^(s+1)*m)) / 3^p % 3 = 2) (hcarry : (4 * ((4^(3^(s+1)*m)) % 3^p)) / 3^p % 3 = 0 ∨ ((4 * ((4^(3^(s+1)*m)) % 3^p)) / 3^p % 3 = 1 ∧ (4^(3^(s+1)*m)) / 3^(p+1) % 3 = 2)) : (4^k) / 3^p % 3 = 2 ∧ ((4 * ((4^k) % 3^p)) / 3^p % 3 = 0 ∨ ((4 * ((4^k) % 3^p)) / 3^p % 3 = 1 ∧ (4^k) / 3^(p+1) % 3 = 2))` |
| 6419 | theorem | `gst_four_power_creation_certificate_inline` | `theorem gst_four_power_creation_certificate_inline (k : Nat) (hk5 : 5 ≤ k) (hk7 : k ≠ 7) : ∃ p : Nat, 1 ≤ p ∧ (4^k) / 3^p % 3 = 2 ∧ ((4 * ((4^k) % 3^p)) / 3^p % 3 = 0 ∨ ((4 * ((4^k) % 3^p)) / 3^p % 3 = 1 ∧ (4^k) / 3^(p+1) % 3 = 2))` |
| 6700 | theorem | `mul4_lift_gst_duality` | `theorem mul4_lift_gst_duality (a : Nat) (ha : 9 ≤ a) (hR_has : hasTernaryTwo (4^(a-1)) = true) : hasTernaryTwo (4^a) = true` |
| 6716 | theorem | `erdos_ternary_2_even_universal` | `theorem erdos_ternary_2_even_universal (a : Nat) (ha : 5 <= a) : hasTernaryTwo (4^a) = true` |
| 6757 | theorem | `c_stable_digit1_is_2` | `theorem c_stable_digit1_is_2 (k : Nat) (hk : 2 ≤ k) : c_stable k / 3 % 3 = 2` |
| 6777 | def | `gstAffineMulCarry` | `def gstAffineMulCarry (A z T j : Nat) : Nat` |
| 6780 | theorem | `gst_residue_succ_exact` | `theorem gst_residue_succ_exact (T j : Nat) : T % 3^(j+1) = T % 3^j + 3^j * gstDigit T j` |
| 6795 | theorem | `gst_affine_mul_digit_exact` | `theorem gst_affine_mul_digit_exact (A z T j : Nat) : gstDigit (z + A*T) j = (gstAffineMulCarry A z T j + A * gstDigit T j) % 3` |
| 6812 | theorem | `gst_affine_mul_carry_forward` | `theorem gst_affine_mul_carry_forward (A z T j : Nat) : gstAffineMulCarry A z T (j+1) = (gstAffineMulCarry A z T j + A * gstDigit T j) / 3` |
| 6827 | def | `gstInfiniteParadoxEnergy` | `def gstInfiniteParadoxEnergy (t T j : Nat) : Nat` |
| 6830 | theorem | `gst_infinite_paradox_energy_conservation` | `theorem gst_infinite_paradox_energy_conservation (t T j : Nat) : gstInfiniteParadoxEnergy t T j = 1 + 3^(t+1) * T` |
| 6844 | structure | `GSTOmegaState` | `structure GSTOmegaState where paradoxEnergy : Nat descent : Nat childCarry : Nat childDigit : Nat affineCarry : Nat parentCarry : Nat parentDigit : Nat bridgeResidue : Nat cascadeDepth : Nat deriving Repr, DecidableEq /-- One simultaneous Ω∞ transition of every coupled graph coordinate. -/` |
| 6857 | def | `gstOmegaStep` | `def gstOmegaStep (A : Nat) (w : GSTOmegaState) : GSTOmegaState where paradoxEnergy` |
| 6870 | def | `gstOmega` | `def gstOmega (s k m j : Nat) : GSTOmegaState` |
| 6890 | theorem | `gst_omega_universal_equation` | `theorem gst_omega_universal_equation (s k m j : Nat) : gstOmega s k m (j+1) = gstOmegaStep (4^(3^s)) (gstOmega s k m j)` |
| 6917 | theorem | `gst_omega_origin_exact` | `theorem gst_omega_origin_exact (s k m j : Nat) (hs : 1 ≤ s) : (gstOmega s k m j).paradoxEnergy = 4^(3^(s+k)*m)` |
| 6925 | theorem | `gst_omega_parent_projection` | `theorem gst_omega_parent_projection (s k m j : Nat) (hs : 1 ≤ s) : gstDigit (gstNavigationConstant s (1+3^k*m)) (k+j) = (gstOmega s k m j).parentDigit ∧ gstCarry (gstNavigationConstant s (1+3^k*m)) (k+j) = (gstOmega s k m j).parentCarry` |
| 6939 | def | `GSTOmegaGatePolynomial` | `def GSTOmegaGatePolynomial (w : GSTOmegaState) : Int` |
| 6943 | theorem | `gst_omega_gate_polynomial_zero_iff` | `theorem gst_omega_gate_polynomial_zero_iff (w : GSTOmegaState) : GSTOmegaGatePolynomial w = 0 ↔ w.parentDigit = 2 ∧ (w.parentCarry = 0 ∨ w.parentCarry = 3)` |
| 6973 | theorem | `gst_omega_gate_zero_closes_parent` | `theorem gst_omega_gate_zero_closes_parent (s k m : Nat) (hs : 1 ≤ s) (hzero : ∃ j, GSTOmegaGatePolynomial (gstOmega s k m j) = 0) : GSTNavigationWitness (gstNavigationConstant s (1+3^k*m))` |
| 6997 | def | `GSTOmegaDigitTwoSet` | `def GSTOmegaDigitTwoSet (s k m : Nat) : Set Nat` |
| 7001 | def | `GSTOmegaNullSet` | `def GSTOmegaNullSet (s k m : Nat) : Set Nat` |
| 7005 | def | `GSTOmegaPlusSet` | `def GSTOmegaPlusSet (s k m : Nat) : Set Nat` |
| 7009 | def | `GSTOmegaZeroSet` | `def GSTOmegaZeroSet (s k m : Nat) : Set Nat` |
| 7013 | def | `GSTOmegaBadSet` | `def GSTOmegaBadSet (s k m : Nat) : Set Nat` |
| 7018 | theorem | `gst_omega_zeroSet_eq_subspaces` | `theorem gst_omega_zeroSet_eq_subspaces (s k m : Nat) : GSTOmegaZeroSet s k m = GSTOmegaDigitTwoSet s k m ∩ (GSTOmegaNullSet s k m ∪ GSTOmegaPlusSet s k m)` |
| 7027 | theorem | `gst_omega_badSet_eq_compl` | `theorem gst_omega_badSet_eq_compl (s k m : Nat) : GSTOmegaBadSet s k m = (GSTOmegaZeroSet s k m)ᶜ` |
| 7035 | def | `GSTOmegaInfiniteBadTrace` | `def GSTOmegaInfiniteBadTrace (s k m : Nat) : Prop` |
| 7040 | theorem | `gst_omega_noInfiniteBadTrace_iff_zeroSet_nonempty` | `theorem gst_omega_noInfiniteBadTrace_iff_zeroSet_nonempty (s k m : Nat) : ¬ GSTOmegaInfiniteBadTrace s k m ↔ (GSTOmegaZeroSet s k m).Nonempty` |
| 7058 | def | `GSTResidualOmegaTermination` | `def GSTResidualOmegaTermination : Prop` |
| 7066 | theorem | `gst_residual_navigation_lift_of_omega_termination` | `theorem gst_residual_navigation_lift_of_omega_termination (hterm : GSTResidualOmegaTermination) : GSTResidualNavigationLift` |
| 7076 | theorem | `gst_omega_descent_succ` | `theorem gst_omega_descent_succ (s k m j : Nat) : (gstOmega s k m (j+1)).descent = (gstOmega s k m j).descent / 3` |
| 7084 | theorem | `gst_omega_parentCarry_succ` | `theorem gst_omega_parentCarry_succ (s k m j : Nat) : (gstOmega s k m (j+1)).parentCarry = ((gstOmega s k m j).parentCarry + 4 * (gstOmega s k m j).parentDigit) / 3` |
| 7092 | theorem | `gst_omega_paradoxEnergy_succ` | `theorem gst_omega_paradoxEnergy_succ (s k m j : Nat) : (gstOmega s k m (j+1)).paradoxEnergy = (gstOmega s k m j).paradoxEnergy` |
| 7100 | theorem | `gst_omega_descent_strict` | `theorem gst_omega_descent_strict (s k m j : Nat) (hactive : 0 < (gstOmega s k m j).descent) : (gstOmega s k m (j+1)).descent < (gstOmega s k m j).descent` |
| 7108 | theorem | `gst_omega_zero_of_transportable_child` | `theorem gst_omega_zero_of_transportable_child (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hmargin : 4 * (c s % 3^k) < 3^k) (hzero0 : (c s / 3^k) % 3^j = 0) (hzero1 : (c s / 3^k) % 3^(j+1) = 0) (hchild : gstDigit (gstNavigationConstant (s+k) m) j = 2 ∧ (gstSpaceAt (gstNavigationConstant (s+k) m) j = .gstPlus ∨ gstSpaceAt (gstNavigationConstant (s+k) m) j = .null)) : GSTOmegaGatePolynomial (gstOmega s k m j) = 0` |
| 7138 | theorem | `gst_omega_noInfiniteBadTrace_of_transportable_child` | `theorem gst_omega_noInfiniteBadTrace_of_transportable_child (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hmargin : 4 * (c s % 3^k) < 3^k) (hzero0 : (c s / 3^k) % 3^j = 0) (hzero1 : (c s / 3^k) % 3^(j+1) = 0) (hchild : gstDigit (gstNavigationConstant (s+k) m) j = 2 ∧ (gstSpaceAt (gstNavigationConstant (s+k) m) j = .gstPlus ∨ gstSpaceAt (gstNavigationConstant (s+k) m) j = .null)) : ¬ GSTOmegaInfiniteBadTrace s k m` |
| 7161 | def | `GSTOmegaBadPrefix` | `def GSTOmegaBadPrefix (s k m L : Nat) : Prop` |
| 7166 | def | `GSTOmegaBadPrefixSet` | `def GSTOmegaBadPrefixSet (s k L : Nat) : Set Nat` |
| 7170 | theorem | `gst_omega_badPrefixSet_antitone` | `theorem gst_omega_badPrefixSet_antitone (s k L₁ L₂ : Nat) (hL : L₁ ≤ L₂) : GSTOmegaBadPrefixSet s k L₂ ⊆ GSTOmegaBadPrefixSet s k L₁` |
| 7179 | theorem | `gst_omega_noInfiniteBadTrace_iff_finite_escape` | `theorem gst_omega_noInfiniteBadTrace_iff_finite_escape (s k m : Nat) : ¬ GSTOmegaInfiniteBadTrace s k m ↔ ∃ L, m ∉ GSTOmegaBadPrefixSet s k L` |
| 7195 | def | `GSTNaturalExponentCone` | `def GSTNaturalExponentCone (t : Nat) : Set Nat` |
| 7200 | theorem | `gst_natural_exponent_mem_terminal_cone` | `theorem gst_natural_exponent_mem_terminal_cone (m : Nat) : m ∈ GSTNaturalExponentCone m` |
| 7205 | theorem | `gst_natural_exponent_descent_terminates` | `theorem gst_natural_exponent_descent_terminates (m : Nat) : m / 3^m = 0` |
| 7211 | theorem | `gst_omega_descent_terminates_at_child_value` | `theorem gst_omega_descent_terminates_at_child_value (s k m : Nat) : let T` |
| 7220 | def | `GSTOmegaChildZeroSet` | `def GSTOmegaChildZeroSet (s k m : Nat) : Set Nat` |
| 7226 | theorem | `gst_omega_childZeroSet_nonempty_of_navigation_witness` | `theorem gst_omega_childZeroSet_nonempty_of_navigation_witness (s k m : Nat) (hchild : GSTNavigationWitness (gstNavigationConstant (s+k) m)) : (GSTOmegaChildZeroSet s k m).Nonempty` |
| 7247 | theorem | `gst_residual_origin_parameter_strict` | `theorem gst_residual_origin_parameter_strict (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) : m < 1 + 3^k*m` |
| 7256 | theorem | `gst_residual_origin_descent_certificate` | `theorem gst_residual_origin_descent_certificate (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m) : gstNavigationConstant s (1 + 3^k*m) = c s + 3^k * 4^(3^s) * gstNavigationConstant (s+k) m ∧ m < 1 + 3^k*m` |
| 7271 | def | `GSTSeededAffineBadTrace` | `def GSTSeededAffineBadTrace (seed X : Nat) : Prop` |
| 7276 | theorem | `gst_omega_infiniteBadTrace_iff_seededAffine` | `theorem gst_omega_infiniteBadTrace_iff_seededAffine (s k m : Nat) : GSTOmegaInfiniteBadTrace s k m ↔ GSTSeededAffineBadTrace ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m)` |
| 7304 | theorem | `gst_omega_affine_tail_block_echo` | `theorem gst_omega_affine_tail_block_echo (s k m : Nat) (hs : 1 ≤ s) : c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m = c s / 3^k + gstNavigationConstant (s+k) m + 3^(s+1) * c s * gstNavigationConstant (s+k) m` |
| 7314 | def | `gstOmegaBlockIndex` | `def gstOmegaBlockIndex (s q r : Nat) : Nat` |
| 7317 | def | `GSTOmegaBadBlock` | `def GSTOmegaBadBlock (s k m q : Nat) : Prop` |
| 7322 | theorem | `gst_omega_infiniteBadTrace_blocks` | `theorem gst_omega_infiniteBadTrace_blocks (s k m : Nat) (hbad : GSTOmegaInfiniteBadTrace s k m) : ∀ q, GSTOmegaBadBlock s k m q` |
| 7330 | theorem | `gst_omega_seededAffine_block_echo` | `theorem gst_omega_seededAffine_block_echo (s k m : Nat) (hs : 1 ≤ s) : GSTSeededAffineBadTrace ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) ↔ GSTSeededAffineBadTrace ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + gstNavigationConstant (s+k) m + 3^(s+1) * c s * gstNavigationConstant (s+k) m)` |
| 7351 | theorem | `gst_omega_termination_s1` | `theorem gst_omega_termination_s1 (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) (hboundary : GSTResidualBoundary 1 k (m % 3)) (hchild : GSTNavigationWitness (gstNavigationConstant (1+k) m)) : ¬ GSTOmegaInfiniteBadTrace 1 k m` |
| 7382 | theorem | `gst_omega_termination_s3` | `theorem gst_omega_termination_s3 (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) (hboundary : GSTResidualBoundary 3 k (m % 3)) (hchild : GSTNavigationWitness (gstNavigationConstant (3+k) m)) : ¬ GSTOmegaInfiniteBadTrace 3 k m` |
| 7411 | theorem | `gst_omega_termination_stable` | `theorem gst_omega_termination_stable (s k m : Nat) (hs : 2 ≤ s) (hs3 : s ≠ 3) (hk : 1 ≤ k) (hm : 1 ≤ m) (hm3 : m % 3 ≠ 0) (hboundary : GSTResidualBoundary s k (m % 3)) (hchild : GSTNavigationWitness (gstNavigationConstant (s+k) m)) : ¬ GSTOmegaInfiniteBadTrace s k m` |
| 7440 | theorem | `gst_residual_omega_termination` | `theorem gst_residual_omega_termination : GSTResidualOmegaTermination` |
| 7456 | theorem | `gst_residual_navigation_lift` | `theorem gst_residual_navigation_lift : GSTResidualNavigationLift` |
| 7464 | theorem | `gst_four_pow_lt_three_pow_twice` | `theorem gst_four_pow_lt_three_pow_twice (k : Nat) (hk : 1 ≤ k) : 4^k < 3^(2*k)` |
| 7489 | theorem | `gst_digit_two_position_lt_twice` | `theorem gst_digit_two_position_lt_twice (k p : Nat) (hk : 1 ≤ k) (hd : gstDigit (4^k) p = 2) : p < 2*k` |
| 7499 | theorem | `gst_graph_witness_of_navigation` | `theorem gst_graph_witness_of_navigation (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0) (hnav : GSTNavigationWitness (gstNavigationConstant s b)) : ∃ p, GSTGraphWitness (4^(3^s*b)) (2*(3^s*b)) p` |
| 7511 | theorem | `gst_graph_witness_four_pow_div_three` | `theorem gst_graph_witness_four_pow_div_three (k : Nat) (hk : 5 ≤ k) (hk3 : k % 3 = 0) : ∃ p, GSTGraphWitness (4^k) (2*k) p` |
| 7552 | theorem | `erdos_ternary_2_even_universal` | `theorem erdos_ternary_2_even_universal (a : Nat) (ha : 5 ≤ a) : hasTernaryTwo (4^a) = true` |
| 7595 | def | `GSTPrefixOneNavigationLift` | `def GSTPrefixOneNavigationLift : Prop` |
| 7600 | def | `GSTSeedOneAffineWitness` | `def GSTSeedOneAffineWitness (X : Nat) : Prop` |
| 7604 | theorem | `gst_prefix_one_product_state` | `theorem gst_prefix_one_product_state (s n j : Nat) (hs : 1 ≤ s) : let X` |
| 7613 | theorem | `gst_prefix_one_navigation_of_seed_witness` | `theorem gst_prefix_one_navigation_of_seed_witness (s n : Nat) (hs : 1 ≤ s) (hseed : GSTSeedOneAffineWitness (c s / 3 + 4^(3^s) * gstNavigationConstant (s + 1) n)) : GSTNavigationWitness (gstNavigationConstant s (1 + 3*n))` |
| 7629 | def | `GSTPrefixOneBadReflection` | `def GSTPrefixOneBadReflection : Prop` |
| 7636 | def | `GSTPrefixOneSeedCore` | `def GSTPrefixOneSeedCore : Prop` |
| 7642 | theorem | `gst_prefix_one_seed_core_of_bad_reflection` | `theorem gst_prefix_one_seed_core_of_bad_reflection (hreflect : GSTPrefixOneBadReflection) : GSTPrefixOneSeedCore` |
| 7659 | theorem | `gst_prefix_one_navigation_lift_of_seed_core` | `theorem gst_prefix_one_navigation_lift_of_seed_core (hcore : GSTPrefixOneSeedCore) : GSTPrefixOneNavigationLift` |
| 7666 | theorem | `gst_prefix_one_navigation_lift_of_bad_reflection` | `theorem gst_prefix_one_navigation_lift_of_bad_reflection (hreflect : GSTPrefixOneBadReflection) : GSTPrefixOneNavigationLift` |
| 7672 | theorem | `gst_seeded_affine_carry_semigroup` | `theorem gst_seeded_affine_carry_semigroup (D X q j : Nat) : gstAffineMulCarry 4 D X (q + j) = gstAffineMulCarry 4 (gstAffineMulCarry 4 D X q) (X / 3^q) j` |
| 7684 | theorem | `gst_seeded_affine_digit_shift` | `theorem gst_seeded_affine_digit_shift (X q j : Nat) : gstDigit X (q + j) = gstDigit (X / 3^q) j` |
| 7690 | theorem | `gst_seeded_affine_bad_shift` | `theorem gst_seeded_affine_bad_shift (D X q : Nat) (hbad : ∀ j, GSTBadPair (gstAffineMulCarry 4 D X j) (gstDigit X j)) : ∀ j, GSTBadPair (gstAffineMulCarry 4 (gstAffineMulCarry 4 D X q) (X / 3^q) j) (gstDigit (X / 3^q) j)` |
| 7700 | theorem | `gst_affine_tail_div_decomposition` | `theorem gst_affine_tail_div_decomposition (z A T q : Nat) : (z + A*T) / 3^q = (z + A*(T % 3^q)) / 3^q + A*(T / 3^q)` |
| 7721 | theorem | `gst_null_two_regenerates` | `theorem gst_null_two_regenerates (R p : Nat) (hC : gstCarry R p = 0) (hd : gstDigit R p = 2) : gstCarry R (p+1) = 2` |
| 7728 | theorem | `gst_plus_two_propagates` | `theorem gst_plus_two_propagates (R p : Nat) (hC : gstCarry R p = 3) (hd : gstDigit R p = 2) : gstCarry R (p+1) = 3` |
| 7736 | theorem | `gst_child_carry_reindex_seeded` | `theorem gst_child_carry_reindex_seeded (T q j : Nat) : gstCarry T (q+j) = gstAffineMulCarry 4 (gstCarry T q) (T / 3^q) j` |
| 7744 | theorem | `gst_child_state_reindex_seeded` | `theorem gst_child_state_reindex_seeded (T q j : Nat) : gstDigit T (q+j) = gstDigit (T / 3^q) j ∧ gstCarry T (q+j) = gstAffineMulCarry 4 (gstCarry T q) (T / 3^q) j` |
| 7753 | theorem | `gst_parent_state_reindex_seeded` | `theorem gst_parent_state_reindex_seeded (D X q j : Nat) : gstDigit X (q+j) = gstDigit (X / 3^q) j ∧ gstAffineMulCarry 4 D X (q+j) = gstAffineMulCarry 4 (gstAffineMulCarry 4 D X q) (X / 3^q) j` |
| 7763 | theorem | `gst_child_gate_reindex_seeded` | `theorem gst_child_gate_reindex_seeded (T q : Nat) (hgate : gstDigit T q = 2 ∧ (gstCarry T q = 0 ∨ gstCarry T q = 3)) : gstDigit (T / 3^q) 0 = 2 ∧ (gstAffineMulCarry 4 (gstCarry T q) (T / 3^q) 0 = 0 ∨ gstAffineMulCarry 4 (gstCarry T q) (T / 3^q) 0 = 3)` |
| 7780 | theorem | `gst_affine_block_memory` | `theorem gst_affine_block_memory (z A c D T : Nat) (hD : 0 < D) (hA : A = 1 + D*c) : (z + A * (T % D)) / D = c * (T % D) + (z + T % D) / D` |
| 7796 | theorem | `gst_shared_information_carry_equation` | `theorem gst_shared_information_carry_equation (A z T q : Nat) : gstAffineMulCarry A (1 + 4*z) (4*T) q + A * gstCarry T q = gstAffineMulCarry 4 1 (z + A*T) q + 4 * gstAffineMulCarry A z T q` |
| 7819 | theorem | `gst_affine_carry_lt_multiplier` | `theorem gst_affine_carry_lt_multiplier (A z T q : Nat) (hA : 0 < A) (hz : z < A) : gstAffineMulCarry A z T q < A` |
| 7838 | theorem | `gst_gst_offsets_lt_multiplier` | `theorem gst_gst_offsets_lt_multiplier (D c0 : Nat) (hD : 9 ≤ D) (hc : 1 ≤ c0) : c0 / 3 < 1 + D*c0 ∧ 1 + 4*(c0 / 3) < 1 + D*c0` |
| 7855 | theorem | `gst_shared_information_null_low_quarter` | `theorem gst_shared_information_null_low_quarter (A z T q : Nat) (hA : 0 < A) (hz1 : 1 + 4*z < A) (hnull : gstCarry T q = 0) : gstAffineMulCarry 4 1 (z + A*T) q + 4 * gstAffineMulCarry A z T q < A` |
| 7868 | theorem | `gst_shared_information_plus_high_quarter` | `theorem gst_shared_information_plus_high_quarter (A z T q : Nat) (hA : 0 < A) (hz1 : 1 + 4*z < A) (hplus : gstCarry T q = 3) : 3*A ≤ gstAffineMulCarry 4 1 (z + A*T) q + 4 * gstAffineMulCarry A z T q ∧ gstAffineMulCarry 4 1 (z + A*T) q + 4 * gstAffineMulCarry A z T q < 4*A` |
| 7883 | theorem | `gstAffine_forward_exact_all` | `theorem gstAffine_forward_exact_all (D X p : Nat) : gstAffineMulCarry 4 D X (p+1) = gstStepCarry (gstAffineMulCarry 4 D X p) (gstDigit X p)` |
| 7891 | theorem | `gst_two_two_forces_happy_gate` | `theorem gst_two_two_forces_happy_gate (D X p : Nat) (hC : gstAffineMulCarry 4 D X p < 4) (hd0 : gstDigit X p = 2) (hd1 : gstDigit X (p+1) = 2) : (gstDigit X p = 2 ∧ (gstAffineMulCarry 4 D X p = 0 ∨ gstAffineMulCarry 4 D X p = 3)) ∨ (gstDigit X (p+1) = 2 ∧ (gstAffineMulCarry 4 D X (p+1) = 0 ∨ gstAffineMulCarry 4 D X (p+1) = 3))` |
| 7907 | theorem | `gst_navigation_constant_mul3_pow_witness` | `theorem gst_navigation_constant_mul3_pow_witness (s r m : Nat) (hs : 1 ≤ s) (h : GSTNavigationWitness (gstNavigationConstant (s + r) m)) : GSTNavigationWitness (gstNavigationConstant s (3^r * m))` |
| 7924 | theorem | `gst_residual_navigation_lift_of_prefix_one` | `theorem gst_residual_navigation_lift_of_prefix_one (hp1 : GSTPrefixOneNavigationLift) : GSTResidualNavigationLift` |
| 7944 | theorem | `gst_navigation_witness_all_of_prefix_one` | `theorem gst_navigation_witness_all_of_prefix_one (hp1 : GSTPrefixOneNavigationLift) : ∀ s b, 1 ≤ s → 1 ≤ b → b % 3 ≠ 0 → (2 ≤ s ∨ 1 < b) → GSTNavigationWitness (gstNavigationConstant s b)` |
| 7951 | theorem | `gst_full_power_navigation_of_constant` | `theorem gst_full_power_navigation_of_constant (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb3 : b % 3 ≠ 0) (hQ : GSTNavigationWitness (gstNavigationConstant s b)) : GSTNavigationWitness (4^(3^s * b))` |
| 7959 | theorem | `gst_navigation_witness_four_pow_div_three_of_prefix_one` | `theorem gst_navigation_witness_four_pow_div_three_of_prefix_one (hp1 : GSTPrefixOneNavigationLift) (k : Nat) (hk : 500 < k) (hk3 : k % 3 = 0) : GSTNavigationWitness (4^k)` |
| 8023 | inductive | `GSTOmegaEvent` | `inductive GSTOmegaEvent \| create \| destroy \| survive \| neither deriving Repr, DecidableEq def gstOmegaParentOutputDigit (w : GSTOmegaState) : Nat` |
| 8030 | def | `gstOmegaParentOutputDigit` | `def gstOmegaParentOutputDigit (w : GSTOmegaState) : Nat` |
| 8033 | def | `gstOmegaEventOfState` | `def gstOmegaEventOfState (w : GSTOmegaState) : GSTOmegaEvent` |
| 8041 | def | `gstOmegaEvent` | `def gstOmegaEvent (s k m j : Nat) : GSTOmegaEvent` |
| 8044 | theorem | `gst_omega_event_survive_iff_raw` | `theorem gst_omega_event_survive_iff_raw (w : GSTOmegaState) : gstOmegaEventOfState w = .survive ↔ w.parentDigit = 2 ∧ gstOmegaParentOutputDigit w = 2` |
| 8066 | def | `GSTOmegaEvent.mirror` | `def GSTOmegaEvent.mirror : GSTOmegaEvent → GSTOmegaEvent \| .create => .destroy \| .destroy => .create \| .survive => .survive \| .neither => .neither def GSTOmegaEvent.Active : GSTOmegaEvent → Prop \| .create => True \| .destroy => True \| .survive => True \| .neither => False theorem gst_omega_event_mirror_involutive :` |
| 8072 | def | `GSTOmegaEvent.Active` | `def GSTOmegaEvent.Active : GSTOmegaEvent → Prop \| .create => True \| .destroy => True \| .survive => True \| .neither => False theorem gst_omega_event_mirror_involutive : Function.Involutive GSTOmegaEvent.mirror` |
| 8078 | theorem | `gst_omega_event_mirror_involutive` | `theorem gst_omega_event_mirror_involutive : Function.Involutive GSTOmegaEvent.mirror` |
| 8083 | theorem | `gst_omega_active_mirror_fixed_iff_survive` | `theorem gst_omega_active_mirror_fixed_iff_survive (e : GSTOmegaEvent) : e.Active ∧ e.mirror = e ↔ e = .survive` |
| 8087 | theorem | `gst_omega_active_nonfixed_iff_create_or_destroy` | `theorem gst_omega_active_nonfixed_iff_create_or_destroy (e : GSTOmegaEvent) : e.Active ∧ e.mirror ≠ e ↔ e = .create ∨ e = .destroy` |
| 8091 | theorem | `gst_omega_prefix_one_parentCarry_lt_four` | `theorem gst_omega_prefix_one_parentCarry_lt_four (s n j : Nat) (hs : 1 ≤ s) : (gstOmega s 1 n j).parentCarry < 4` |
| 8102 | theorem | `gst_omega_prefix_one_survive_implies_gate` | `theorem gst_omega_prefix_one_survive_implies_gate (s n j : Nat) (hs : 1 ≤ s) (hsurvive : gstOmegaEvent s 1 n j = .survive) : (gstOmega s 1 n j).parentDigit = 2 ∧ ((gstOmega s 1 n j).parentCarry = 0 ∨ (gstOmega s 1 n j).parentCarry = 3)` |
| 8127 | theorem | `gst_omega_prefix_one_gate_implies_survive` | `theorem gst_omega_prefix_one_gate_implies_survive (s n j : Nat) (hgate : (gstOmega s 1 n j).parentDigit = 2 ∧ ((gstOmega s 1 n j).parentCarry = 0 ∨ (gstOmega s 1 n j).parentCarry = 3)) : gstOmegaEvent s 1 n j = .survive` |
| 8140 | theorem | `gst_omega_prefix_one_survive_iff_gatePolynomial_zero` | `theorem gst_omega_prefix_one_survive_iff_gatePolynomial_zero (s n j : Nat) (hs : 1 ≤ s) : gstOmegaEvent s 1 n j = .survive ↔ GSTOmegaGatePolynomial (gstOmega s 1 n j) = 0` |
| 8153 | theorem | `gst_omega_prefix_one_active_fixed_iff_gate_zero` | `theorem gst_omega_prefix_one_active_fixed_iff_gate_zero (s n j : Nat) (hs : 1 ≤ s) : (gstOmegaEvent s 1 n j).Active ∧ (gstOmegaEvent s 1 n j).mirror = gstOmegaEvent s 1 n j ↔ GSTOmegaGatePolynomial (gstOmega s 1 n j) = 0` |
| 8162 | theorem | `gst_prefix_one_bad_implies_no_survive` | `theorem gst_prefix_one_bad_implies_no_survive (s n : Nat) (hs : 1 ≤ s) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : ∀ j, gstOmegaEvent s 1 n j ≠ .survive` |
| 8176 | def | `GSTOmegaMirrorFixedAt` | `def GSTOmegaMirrorFixedAt (s n j : Nat) : Prop` |
| 8179 | def | `GSTOmegaActiveAt` | `def GSTOmegaActiveAt (s n j : Nat) : Prop` |
| 8182 | def | `GSTOmegaFreeMirrorAt` | `def GSTOmegaFreeMirrorAt (s n j : Nat) : Prop` |
| 8185 | theorem | `gst_omega_freeMirror_iff_create_or_destroy` | `theorem gst_omega_freeMirror_iff_create_or_destroy (s n j : Nat) : GSTOmegaFreeMirrorAt s n j ↔ gstOmegaEvent s 1 n j = .create ∨ gstOmegaEvent s 1 n j = .destroy` |
| 8193 | structure | `GSTPrefixOneOmegaData` | `structure GSTPrefixOneOmegaData (s n : Nat) where childGateIndex : Nat childGate : (gstOmega s 1 n childGateIndex).childDigit = 2 ∧ ((gstOmega s 1 n childGateIndex).childCarry = 0 ∨ (gstOmega s 1 n childGateIndex).childCarry = 3) energyExact : ∀ j, (gstOmega s 1 n j).paradoxEnergy = 4^(3^(s+1)*n) energyConserved : ∀ j, (gstOmega s 1 n (j+1)).paradoxEnergy = (gstOmega s 1 n j).paradoxEnergy omegaStepExact :` |
| 8214 | def | `gst_prefix_one_omegaData` | `noncomputable def gst_prefix_one_omegaData (s n : Nat) (hs : 1 ≤ s) (hchild : GSTNavigationWitness (gstNavigationConstant (s+1) n)) : GSTPrefixOneOmegaData s n` |
| 8253 | theorem | `gst_prefix_one_bad_implies_active_free` | `theorem gst_prefix_one_bad_implies_active_free (s n : Nat) (hs : 1 ≤ s) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : ∀ j, GSTOmegaActiveAt s n j → GSTOmegaFreeMirrorAt s n j` |
| 8265 | theorem | `gst_prefix_one_bad_active_is_create_or_destroy` | `theorem gst_prefix_one_bad_active_is_create_or_destroy (s n : Nat) (hs : 1 ≤ s) (hBad : GSTOmegaInfiniteBadTrace s 1 n) (j : Nat) (hActive : GSTOmegaActiveAt s n j) : gstOmegaEvent s 1 n j = .create ∨ gstOmegaEvent s 1 n j = .destroy` |
| 8274 | def | `gstParadoxOrigin` | `def gstParadoxOrigin : Nat` |
| 8276 | def | `gstParadoxFuture` | `def gstParadoxFuture (t T j : Nat) : Nat` |
| 8279 | def | `gstParadoxPast` | `def gstParadoxPast (t T j : Nat) : Nat` |
| 8282 | theorem | `gst_infinite_paradox_energy_split` | `theorem gst_infinite_paradox_energy_split (t T j : Nat) : gstInfiniteParadoxEnergy t T j = gstParadoxOrigin + gstParadoxFuture t T j + gstParadoxPast t T j` |
| 8287 | inductive | `GSTParadoxComponent` | `inductive GSTParadoxComponent \| origin \| future \| past deriving Repr, DecidableEq def GSTParadoxComponent.mirror : GSTParadoxComponent → GSTParadoxComponent \| .origin => .origin \| .future => .past \| .past => .future theorem gst_paradox_component_mirror_involutive : Function.Involutive GSTParadoxComponent.mirror` |
| 8293 | def | `GSTParadoxComponent.mirror` | `def GSTParadoxComponent.mirror : GSTParadoxComponent → GSTParadoxComponent \| .origin => .origin \| .future => .past \| .past => .future theorem gst_paradox_component_mirror_involutive : Function.Involutive GSTParadoxComponent.mirror` |
| 8298 | theorem | `gst_paradox_component_mirror_involutive` | `theorem gst_paradox_component_mirror_involutive : Function.Involutive GSTParadoxComponent.mirror` |
| 8303 | theorem | `gst_paradox_component_fixed_iff_origin` | `theorem gst_paradox_component_fixed_iff_origin (x : GSTParadoxComponent) : x.mirror = x ↔ x = .origin` |
| 8307 | def | `gstParadoxComponentValue` | `def gstParadoxComponentValue (t T j : Nat) : GSTParadoxComponent → Nat \| .origin => gstParadoxOrigin \| .future => gstParadoxFuture t T j \| .past => gstParadoxPast t T j theorem gst_paradox_energy_as_components (t T j : Nat) : gstInfiniteParadoxEnergy t T j = gstParadoxComponentValue t T j .origin + gstParadoxComponentValue t T j .future + gstParadoxComponentValue t T j .past` |
| 8312 | theorem | `gst_paradox_energy_as_components` | `theorem gst_paradox_energy_as_components (t T j : Nat) : gstInfiniteParadoxEnergy t T j = gstParadoxComponentValue t T j .origin + gstParadoxComponentValue t T j .future + gstParadoxComponentValue t T j .past` |
| 8319 | def | `gstParadoxTransfer` | `def gstParadoxTransfer (t T j : Nat) : Nat` |
| 8322 | theorem | `gst_paradox_future_transfer` | `theorem gst_paradox_future_transfer (t T j : Nat) : gstParadoxFuture t T j = gstParadoxFuture t T (j+1) + gstParadoxTransfer t T j` |
| 8348 | theorem | `gst_paradox_past_transfer` | `theorem gst_paradox_past_transfer (t T j : Nat) : gstParadoxPast t T (j+1) = gstParadoxPast t T j + gstParadoxTransfer t T j` |
| 8359 | theorem | `gst_paradox_transfer_exact` | `theorem gst_paradox_transfer_exact (t T j : Nat) : gstParadoxFuture t T j = gstParadoxFuture t T (j+1) + gstParadoxTransfer t T j ∧ gstParadoxPast t T (j+1) = gstParadoxPast t T j + gstParadoxTransfer t T j` |
| 8367 | theorem | `gst_paradox_transfer_pos_of_digit_two` | `theorem gst_paradox_transfer_pos_of_digit_two (t T j : Nat) (hd : gstDigit T j = 2) : 0 < gstParadoxTransfer t T j` |
| 8375 | theorem | `gst_prefix_one_child_transfer_pos` | `theorem gst_prefix_one_child_transfer_pos (s n : Nat) (data : GSTPrefixOneOmegaData s n) : 0 < gstParadoxTransfer (s+1) (gstNavigationConstant (s+1) n) data.childGateIndex` |
| 8385 | def | `gstPrefixOneTail` | `def gstPrefixOneTail (s n : Nat) : Nat` |
| 8390 | theorem | `gst_prefix_one_parent_output_is_seeded_mirror_digit` | `theorem gst_prefix_one_parent_output_is_seeded_mirror_digit (s n j : Nat) (hs : 1 ≤ s) : gstOmegaParentOutputDigit (gstOmega s 1 n j) = gstDigit (1 + 4 * gstPrefixOneTail s n) j` |
| 8403 | theorem | `gst_prefix_one_survive_iff_shared_seeded_two` | `theorem gst_prefix_one_survive_iff_shared_seeded_two (s n j : Nat) (hs : 1 ≤ s) : gstOmegaEvent s 1 n j = .survive ↔ gstDigit (gstPrefixOneTail s n) j = 2 ∧ gstDigit (1 + 4 * gstPrefixOneTail s n) j = 2` |
| 8425 | theorem | `gst_nat_lt_three_pow_succ` | `theorem gst_nat_lt_three_pow_succ (T : Nat) : T < 3^(T+1)` |
| 8435 | theorem | `gstDigit_eq_zero_above_nat_ceiling` | `theorem gstDigit_eq_zero_above_nat_ceiling (T j : Nat) (hj : T + 1 ≤ j) : gstDigit T j = 0` |
| 8447 | theorem | `gst_prefix_one_no_child_gate_above_ceiling` | `theorem gst_prefix_one_no_child_gate_above_ceiling (s n j : Nat) (hj : gstNavigationConstant (s+1) n + 1 ≤ j) : ¬ ((gstOmega s 1 n j).childDigit = 2 ∧ ((gstOmega s 1 n j).childCarry = 0 ∨ (gstOmega s 1 n j).childCarry = 3))` |
| 8461 | theorem | `gst_prefix_one_child_gate_below_ceiling` | `theorem gst_prefix_one_child_gate_below_ceiling (s n j : Nat) (hgate : (gstOmega s 1 n j).childDigit = 2 ∧ ((gstOmega s 1 n j).childCarry = 0 ∨ (gstOmega s 1 n j).childCarry = 3)) : j < gstNavigationConstant (s+1) n + 1` |
| 8484 | def | `GSTCompleteBadTrace` | `def GSTCompleteBadTrace (R : Nat) : Prop` |
| 8488 | theorem | `gst_no_navigation_of_complete_bad` | `theorem gst_no_navigation_of_complete_bad (R : Nat) (hbad : GSTCompleteBadTrace R) : ¬ GSTNavigationWitness R` |
| 8495 | theorem | `gst_complete_bad_of_no_navigation` | `theorem gst_complete_bad_of_no_navigation (R : Nat) (hno : ¬ GSTNavigationWitness R) : GSTCompleteBadTrace R` |
| 8504 | theorem | `gst_origin_digit0_bad_descends` | `theorem gst_origin_digit0_bad_descends (s m : Nat) (hs : 1 ≤ s) (hbad : GSTCompleteBadTrace (gstNavigationConstant s (3*m))) : GSTCompleteBadTrace (gstNavigationConstant (s+1) m)` |
| 8519 | theorem | `gst_origin_digit2_bad_impossible` | `theorem gst_origin_digit2_bad_impossible (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb2 : b % 3 = 2) (hbad : GSTCompleteBadTrace (gstNavigationConstant s b)) : False` |
| 8531 | theorem | `gst_origin_one_bad_impossible` | `theorem gst_origin_one_bad_impossible (s : Nat) (hs : 2 ≤ s) (hbad : GSTCompleteBadTrace (gstNavigationConstant s 1)) : False` |
| 8541 | theorem | `gst_origin_digit0_parameter_decreases` | `theorem gst_origin_digit0_parameter_decreases (m : Nat) (hm : 1 ≤ m) : m < 3*m` |
| 8548 | theorem | `gst_prefix_one_omega_bad_of_no_parent_navigation_inline` | `theorem gst_prefix_one_omega_bad_of_no_parent_navigation_inline (s n : Nat) (hs : 1 ≤ s) (hno : ¬ GSTNavigationWitness (gstNavigationConstant s (1+3*n))) : GSTOmegaInfiniteBadTrace s 1 n` |
| 8586 | theorem | `gst_prefix_one_no_parent_navigation_of_omega_bad_atomic` | `theorem gst_prefix_one_no_parent_navigation_of_omega_bad_atomic (s n : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : ¬ GSTNavigationWitness (gstNavigationConstant s (1+3*n))` |
| 8650 | theorem | `gstNavigationWitness_of_mul_three_atomic` | `theorem gstNavigationWitness_of_mul_three_atomic (R : Nat) (h : GSTNavigationWitness (3*R)) : GSTNavigationWitness R` |
| 8674 | theorem | `gstNavigationWitness_of_mul_three_pow_atomic` | `theorem gstNavigationWitness_of_mul_three_pow_atomic (r R : Nat) (h : GSTNavigationWitness (3^r * R)) : GSTNavigationWitness R` |
| 8688 | theorem | `gst_navigation_constant_mul3_pow_atomic` | `theorem gst_navigation_constant_mul3_pow_atomic (s r m : Nat) (hs : 1 ≤ s) : gstNavigationConstant s (3^r * m) = 3^r * gstNavigationConstant (s+r) m` |
| 8716 | theorem | `origin_navigation_algebraS` | `theorem origin_navigation_algebraS (D A c0 Q Qnext K : Nat) (hD : 0 < D) (hA : A = 1 + D*c0) (hQ : 1 + D*Q = A * (1 + D*K*Qnext)) : Q = c0 + K*A*Qnext` |
| 8733 | theorem | `origin_digit_recurrenceS` | `theorem origin_digit_recurrenceS (Q : Nat → Nat → Nat) (t u d A D : Nat) (hD : 0 < D) (hAd : A^d = 1 + D * Q t d) (hcur : 1 + D * Q t (3*u+d) = A^d * (1 + D * 3 * Q (t+1) u)) : Q t (3*u+d) = Q t d + 3 * A^d * Q (t+1) u` |
| 8745 | theorem | `affine_origin_stepS` | `theorem affine_origin_stepS (Q : Nat → Nat → Nat) (t u d z m A : Nat) (hrec : Q t (3*u+d) = Q t d + 3 * A^d * Q (t+1) u) : let E` |
| 8767 | theorem | `affine_natural_origin_stepS` | `theorem affine_natural_origin_stepS (Q : Nat → Nat → Nat) (t n z m A : Nat) (hrec : Q t (3*(n/3) + n%3) = Q t (n%3) + 3 * A^(n%3) * Q (t+1) (n/3)) : let E` |
| 8790 | theorem | `natural_origin_div3_strictS` | `theorem natural_origin_div3_strictS (n : Nat) (hn : 0 < n) : n / 3 < n` |
| 8804 | theorem | `gst_phase_one_exactS` | `theorem gst_phase_one_exactS (A D c z T n : Nat) (hA : A = 1 + D*c) (hc : c = 1 + 3*z) (h0 : A^(3*n) = 1 + 3*D*T) : A^(3*n + 1) = 1 + D + 3*D*(z + A*T)` |
| 8815 | theorem | `gst_phase_two_exactS` | `theorem gst_phase_two_exactS (A D N c z H1 n : Nat) (hDN : D = 3*N) (hA : A = 1 + D*c) (hc : c = 1 + 3*z) (h1 : A^(3*n + 1) = 1 + D + 3*D*H1) : A^(3*n + 2) = 1 + 2*D + 3*D*(z + N*c + A*H1)` |
| 8828 | theorem | `gst_phase_wrap_exactS` | `theorem gst_phase_wrap_exactS (A D c H2 W n : Nat) (hA : A = 1 + D*c) (hW : c + 2*A = 3*W) (h2 : A^(3*n + 2) = 1 + 2*D + 3*D*H2) : A^(3*(n+1)) = 1 + 3*D*(W + A*H2)` |
| 8848 | theorem | `gst_phase_low_prefix_bandsS` | `theorem gst_phase_low_prefix_bandsS (D : Nat) (hD : 9 ≤ D) : 4 < 3*D ∧ (3*D ≤ 4*(1+D) ∧ 4*(1+D) < 6*D) ∧ (6*D ≤ 4*(1+2*D) ∧ 4*(1+2*D) < 9*D)` |
| 8861 | def | `GSTCanonicalOriginEnergyS` | `def GSTCanonicalOriginEnergyS (Q : Nat → Nat → Nat) : Prop` |
| 8867 | theorem | `gst_pure_power_origin_splitS` | `theorem gst_pure_power_origin_splitS (t n : Nat) : 4^(3^t*n) = 4^(3^t*(n%3)) * 4^(3^(t+1)*(n/3))` |
| 8885 | theorem | `gst_canonical_origin_energy_regeneratesS` | `theorem gst_canonical_origin_energy_regeneratesS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n : Nat) (ht : 1 ≤ t) : 1 + 3^(t+1) * Q t n = 4^(3^t*(n%3)) * (1 + 3^(t+2) * Q (t+1) (n/3))` |
| 8897 | theorem | `gst_canonical_origin_energy_zeroS` | `theorem gst_canonical_origin_energy_zeroS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t : Nat) (ht : 1 ≤ t) : 1 + 3^(t+1) * Q t 0 = 1` |
| 8907 | theorem | `gst_canonical_origin_strict_descentS` | `theorem gst_canonical_origin_strict_descentS (n : Nat) (hn : 0 < n) : n/3 < n` |
| 8919 | theorem | `gst_canonical_prefix_recurrenceS` | `theorem gst_canonical_prefix_recurrenceS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t a q m : Nat) (ht : 1 ≤ t) : Q t (a + 3^q*m) = Q t a + 3^q * 4^(3^t*a) * Q (t+q) m` |
| 8955 | theorem | `gst_canonical_prefix_mod_divS` | `theorem gst_canonical_prefix_mod_divS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n q : Nat) (ht : 1 ≤ t) : Q t n = Q t (n % 3^q) + 3^q * 4^(3^t * (n % 3^q)) * Q (t+q) (n / 3^q)` |
| 8973 | theorem | `gst_canonical_prefix_residueS` | `theorem gst_canonical_prefix_residueS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n q : Nat) (ht : 1 ≤ t) : Q t n % 3^q = Q t (n % 3^q) % 3^q` |
| 8991 | def | `gstCarryS` | `def gstCarryS (R p : Nat) : Nat` |
| 8993 | def | `gstDigitS` | `def gstDigitS (R p : Nat) : Nat` |
| 8995 | def | `gstStepCarryS` | `def gstStepCarryS (C d : Nat) : Nat` |
| 8997 | def | `gstAffineMulCarryS` | `def gstAffineMulCarryS (A z T p : Nat) : Nat` |
| 9001 | theorem | `gstCarryS_forward_exact_all` | `theorem gstCarryS_forward_exact_all (R p : Nat) : gstCarryS R (p+1) = gstStepCarryS (gstCarryS R p) (gstDigitS R p)` |
| 9014 | theorem | `gst_null_two_regeneratesS` | `theorem gst_null_two_regeneratesS (R p : Nat) (hC : gstCarryS R p = 0) (hd : gstDigitS R p = 2) : gstCarryS R (p+1) = 2` |
| 9021 | theorem | `gst_plus_two_propagatesS` | `theorem gst_plus_two_propagatesS (R p : Nat) (hC : gstCarryS R p = 3) (hd : gstDigitS R p = 2) : gstCarryS R (p+1) = 3` |
| 9028 | theorem | `gst_seeded_affine_carry_semigroupS` | `theorem gst_seeded_affine_carry_semigroupS (D X q j : Nat) : gstAffineMulCarryS 4 D X (q+j) = gstAffineMulCarryS 4 (gstAffineMulCarryS 4 D X q) (X / 3^q) j` |
| 9042 | theorem | `gst_seeded_affine_digit_shiftS` | `theorem gst_seeded_affine_digit_shiftS (X q j : Nat) : gstDigitS X (q+j) = gstDigitS (X / 3^q) j` |
| 9049 | theorem | `gst_child_carry_reindex_seededS` | `theorem gst_child_carry_reindex_seededS (T q j : Nat) : gstCarryS T (q+j) = gstAffineMulCarryS 4 (gstCarryS T q) (T / 3^q) j` |
| 9057 | theorem | `gst_child_state_reindex_seededS` | `theorem gst_child_state_reindex_seededS (T q j : Nat) : gstDigitS T (q+j) = gstDigitS (T / 3^q) j ∧ gstCarryS T (q+j) = gstAffineMulCarryS 4 (gstCarryS T q) (T / 3^q) j` |
| 9066 | theorem | `gst_parent_state_reindex_seededS` | `theorem gst_parent_state_reindex_seededS (D X q j : Nat) : gstDigitS X (q+j) = gstDigitS (X / 3^q) j ∧ gstAffineMulCarryS 4 D X (q+j) = gstAffineMulCarryS 4 (gstAffineMulCarryS 4 D X q) (X / 3^q) j` |
| 9075 | theorem | `gst_child_gate_reindex_seededS` | `theorem gst_child_gate_reindex_seededS (T q : Nat) (hgate : gstDigitS T q = 2 ∧ (gstCarryS T q = 0 ∨ gstCarryS T q = 3)) : gstDigitS (T / 3^q) 0 = 2 ∧ (gstAffineMulCarryS 4 (gstCarryS T q) (T / 3^q) 0 = 0 ∨ gstAffineMulCarryS 4 (gstCarryS T q) (T / 3^q) 0 = 3)` |
| 9093 | theorem | `gst_affine_block_memoryS` | `theorem gst_affine_block_memoryS (z A c D T : Nat) (hD : 0 < D) (hA : A = 1 + D*c) : (z + A * (T % D)) / D = c * (T % D) + (z + T % D) / D` |
| 9107 | theorem | `gst_affine_tail_div_decompositionS` | `theorem gst_affine_tail_div_decompositionS (z A T q : Nat) : (z + A*T) / 3^q = gstAffineMulCarryS A z T q + A*(T / 3^q)` |
| 9126 | theorem | `gst_shared_information_carry_equationS` | `theorem gst_shared_information_carry_equationS (A z T q : Nat) : gstAffineMulCarryS A (1 + 4*z) (4*T) q + A * gstCarryS T q = gstAffineMulCarryS 4 1 (z + A*T) q + 4 * gstAffineMulCarryS A z T q` |
| 9148 | theorem | `gst_affine_carry_lt_multiplierS` | `theorem gst_affine_carry_lt_multiplierS (A z T q : Nat) (hA : 0 < A) (hz : z < A) : gstAffineMulCarryS A z T q < A` |
| 9167 | theorem | `gst_gst_offsets_lt_multiplierS` | `theorem gst_gst_offsets_lt_multiplierS (D c : Nat) (hD : 9 ≤ D) (hc : 1 ≤ c) : c / 3 < 1 + D*c ∧ 1 + 4*(c / 3) < 1 + D*c` |
| 9184 | theorem | `gst_shared_information_null_low_quarterS` | `theorem gst_shared_information_null_low_quarterS (A z T q : Nat) (hA : 0 < A) (hz1 : 1 + 4*z < A) (hnull : gstCarryS T q = 0) : gstAffineMulCarryS 4 1 (z + A*T) q + 4 * gstAffineMulCarryS A z T q < A` |
| 9197 | theorem | `gst_shared_information_plus_high_quarterS` | `theorem gst_shared_information_plus_high_quarterS (A z T q : Nat) (hA : 0 < A) (hz1 : 1 + 4*z < A) (hplus : gstCarryS T q = 3) : 3*A ≤ gstAffineMulCarryS 4 1 (z + A*T) q + 4 * gstAffineMulCarryS A z T q ∧ gstAffineMulCarryS 4 1 (z + A*T) q + 4 * gstAffineMulCarryS A z T q < 4*A` |
| 9212 | theorem | `gstAffineS_forward_exact_all` | `theorem gstAffineS_forward_exact_all (D X p : Nat) : gstAffineMulCarryS 4 D X (p+1) = gstStepCarryS (gstAffineMulCarryS 4 D X p) (gstDigitS X p)` |
| 9220 | theorem | `gst_two_two_forces_happy_gateS` | `theorem gst_two_two_forces_happy_gateS (D X p : Nat) (hC : gstAffineMulCarryS 4 D X p < 4) (hd0 : gstDigitS X p = 2) (hd1 : gstDigitS X (p+1) = 2) : (gstDigitS X p = 2 ∧ (gstAffineMulCarryS 4 D X p = 0 ∨ gstAffineMulCarryS 4 D X p = 3)) ∨ (gstDigitS X (p+1) = 2 ∧ (gstAffineMulCarryS 4 D X (p+1) = 0 ∨ gstAffineMulCarryS 4 D X (p+1) = 3))` |
| 9243 | theorem | `gstDigitS_eq_prefix_residue_divS` | `theorem gstDigitS_eq_prefix_residue_divS (R j : Nat) : gstDigitS R j = (R % 3^(j+1)) / 3^j` |
| 9256 | theorem | `gst_state_eq_of_prefix_residueS` | `theorem gst_state_eq_of_prefix_residueS (R S j : Nat) (hres : R % 3^(j+1) = S % 3^(j+1)) : gstDigitS R j = gstDigitS S j ∧ gstCarryS R j = gstCarryS S j` |
| 9277 | theorem | `gst_canonical_state_from_origin_prefixS` | `theorem gst_canonical_state_from_origin_prefixS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n j : Nat) (ht : 1 ≤ t) : let a` |
| 9290 | theorem | `gst_canonical_gate_from_origin_prefixS` | `theorem gst_canonical_gate_from_origin_prefixS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n j : Nat) (ht : 1 ≤ t) (hgate : gstDigitS (Q t n) j = 2 ∧ (gstCarryS (Q t n) j = 0 ∨ gstCarryS (Q t n) j = 3)) : let a` |
| 9318 | def | `GSTBadPairS` | `def GSTBadPairS (C d : Nat) : Prop` |
| 9322 | theorem | `gst_bad_trace_forbids_22S` | `theorem gst_bad_trace_forbids_22S (D X : Nat) (hD : D < 4) (hbad : ∀ j, GSTBadPairS (gstAffineMulCarryS 4 D X j) (gstDigitS X j)) : ∀ j, ¬ (gstDigitS X j = 2 ∧ gstDigitS X (j+1) = 2)` |
| 9336 | theorem | `gst_word_12102_synchronizesS` | `theorem gst_word_12102_synchronizesS (C : Nat) (hC : C < 4) : (C = 0 ∨ C = 3) ∨ let C1` |
| 9381 | def | `gstHandwrittenUChargeS` | `def gstHandwrittenUChargeS (C : Nat) : Nat` |
| 9385 | theorem | `gst_handwritten_u_charge_tableS` | `theorem gst_handwritten_u_charge_tableS : gstHandwrittenUChargeS 0 = 5 ∧ gstHandwrittenUChargeS 1 = 15 ∧ gstHandwrittenUChargeS 2 = 15 ∧ gstHandwrittenUChargeS 3 = 21` |
| 9401 | theorem | `gst_bad_pair_iff_u_potential_nondecreaseS` | `theorem gst_bad_pair_iff_u_potential_nondecreaseS (C d : Nat) (hC : C < 4) (hd : d < 3) : GSTBadPairS C d ↔ 24*d + gstHandwrittenUChargeS C ≤ 3 * gstHandwrittenUChargeS (gstStepCarryS C d)` |
| 9414 | def | `gstHandwrittenUJumpS` | `def gstHandwrittenUJumpS (C d : Nat) : Int` |
| 9419 | theorem | `gst_handwritten_u_jump_tableS` | `theorem gst_handwritten_u_jump_tableS : gstHandwrittenUJumpS 0 0 = 10 ∧ gstHandwrittenUJumpS 0 1 = 16 ∧ gstHandwrittenUJumpS 0 2 = -8 ∧ gstHandwrittenUJumpS 1 0 = 0 ∧ gstHandwrittenUJumpS 1 1 = 6 ∧ gstHandwrittenUJumpS 1 2 = 0 ∧ gstHandwrittenUJumpS 2 0 = 0 ∧ gstHandwrittenUJumpS 2 1 = 6 ∧ gstHandwrittenUJumpS 2 2 = 0 ∧ gstHandwrittenUJumpS 3 0 = 24 ∧ gstHandwrittenUJumpS 3 1 = 0 ∧ gstHandwrittenUJumpS 3 2 = -6` |
| 9435 | theorem | `gst_handwritten_u_jump_negative_iff_happyS` | `theorem gst_handwritten_u_jump_negative_iff_happyS (C d : Nat) (hC : C < 4) (hd : d < 3) : gstHandwrittenUJumpS C d < 0 ↔ d = 2 ∧ (C = 0 ∨ C = 3)` |
| 9447 | theorem | `gst_prefix_residue_succ_exactS` | `theorem gst_prefix_residue_succ_exactS (X K : Nat) : X % 3^(K+1) = X % 3^K + 3^K * gstDigitS X K` |
| 9458 | theorem | `gst_bad_prefix_u_potential_boundS` | `theorem gst_bad_prefix_u_potential_boundS (D X K : Nat) (hD : D < 4) (hbad : ∀ j, j < K → GSTBadPairS (gstAffineMulCarryS 4 D X j) (gstDigitS X j)) : 24*(X % 3^K) + gstHandwrittenUChargeS D ≤ 3^K * gstHandwrittenUChargeS (gstAffineMulCarryS 4 D X K)` |
| 9506 | theorem | `gst_complete_bad_u_potential_terminal_boundS` | `theorem gst_complete_bad_u_potential_terminal_boundS (D X K : Nat) (hD : D < 4) (hbad : ∀ j, GSTBadPairS (gstAffineMulCarryS 4 D X j) (gstDigitS X j)) (hempty : D + 4*X < 3^K) : 24*X + gstHandwrittenUChargeS D ≤ 5*3^K` |
| 9525 | theorem | `gst_seed_one_complete_bad_u_boundS` | `theorem gst_seed_one_complete_bad_u_boundS (X K : Nat) (hbad : ∀ j, GSTBadPairS (gstAffineMulCarryS 4 1 X j) (gstDigitS X j)) (hempty : 1 + 4*X < 3^K) : 24*X + 15 ≤ 5*3^K` |
| 9555 | def | `gstPrefixOneUPotentialTailS` | `def gstPrefixOneUPotentialTailS (s n : Nat) : Nat` |
| 9561 | theorem | `gst_prefix_one_omega_bad_to_u_seeded_badS` | `theorem gst_prefix_one_omega_bad_to_u_seeded_badS (s n : Nat) (hs : 1 ≤ s) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : ∀ j, GSTBadPairS (gstAffineMulCarryS 4 1 (gstPrefixOneUPotentialTailS s n) j) (gstDigitS (gstPrefixOneUPotentialTailS s n) j)` |
| 9579 | theorem | `gst_prefix_one_omega_bad_u_potential_boundS` | `theorem gst_prefix_one_omega_bad_u_potential_boundS (s n K : Nat) (hs : 1 ≤ s) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : 24 * (gstPrefixOneUPotentialTailS s n % 3^K) + 15 ≤ 3^K * gstHandwrittenUChargeS (gstAffineMulCarryS 4 1 (gstPrefixOneUPotentialTailS s n) K)` |
| 9593 | theorem | `gst_prefix_one_omega_bad_u_terminal_boundS` | `theorem gst_prefix_one_omega_bad_u_terminal_boundS (s n K : Nat) (hs : 1 ≤ s) (hBad : GSTOmegaInfiniteBadTrace s 1 n) (hempty : 1 + 4 * gstPrefixOneUPotentialTailS s n < 3^K) : 24 * gstPrefixOneUPotentialTailS s n + 15 ≤ 5 * 3^K` |
| 9617 | theorem | `gst_canonical_origin_zeroS` | `theorem gst_canonical_origin_zeroS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t : Nat) (ht : 1 ≤ t) : Q t 0 = 0` |
| 9628 | theorem | `gst_canonical_origin_addS` | `theorem gst_canonical_origin_addS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t a b : Nat) (ht : 1 ≤ t) : Q t (a+b) = Q t a + 4^(3^t*a) * Q t b` |
| 9660 | theorem | `gst_canonical_origin_multiple_dvdS` | `theorem gst_canonical_origin_multiple_dvdS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t m q : Nat) (ht : 1 ≤ t) : Q t m ∣ Q t (q*m)` |
| 9680 | theorem | `gst_canonical_origin_modulusS` | `theorem gst_canonical_origin_modulusS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t b m : Nat) (ht : 1 ≤ t) : Q t b % Q t m = Q t (b % m) % Q t m` |
| 9699 | theorem | `gst_canonical_Q_one_two_eq_455S` | `theorem gst_canonical_Q_one_two_eq_455S (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) : Q 1 2 = 455` |
| 9709 | theorem | `gst_canonical_origin_parity_mod455S` | `theorem gst_canonical_origin_parity_mod455S (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (b : Nat) : Q 1 b % 455 = Q 1 (b % 2) % 455` |
| 9729 | theorem | `gst_information_low_coordinatesS` | `theorem gst_information_low_coordinatesS (S p Z : Nat) (hp : p < 4) (hS : S = p + 4*Z) : S % 4 = p ∧ S / 4 = Z` |
| 9742 | theorem | `gst_information_high_coordinatesS` | `theorem gst_information_high_coordinatesS (S W A C : Nat) (hA : 0 < A) (hW : W < A) (hS : S = W + A*C) : S % A = W ∧ S / A = C` |
| 9755 | def | `gstInformationCarryAtS` | `def gstInformationCarryAtS (S i : Nat) : Nat` |
| 9760 | theorem | `gst_information_bottom_top_coordinatesS` | `theorem gst_information_bottom_top_coordinatesS (S p Z W A C N : Nat) (hA : A = 4^N) (hp : p < 4) (hC : C < 4) (hW : W < A) (hLow : S = p + 4*Z) (hHigh : S = W + A*C) : gstInformationCarryAtS S 0 = p ∧ gstInformationCarryAtS S N = C` |
| 9782 | theorem | `gst_information_word_boundS` | `theorem gst_information_word_boundS (S W A C : Nat) (hW : W < A) (hC : C < 4) (hHigh : S = W + A*C) : S < 4*A` |
| 9801 | theorem | `gst_information_gate_endpointS` | `theorem gst_information_gate_endpointS (S W A C N : Nat) (hA : A = 4^N) (hC : C = 0 ∨ C = 3) (hW : W < A) (hHigh : S = W + A*C) : gstInformationCarryAtS S N = 0 ∨ gstInformationCarryAtS S N = 3` |
| 9823 | theorem | `four_pow_succ_lt_three_pow_doubleS` | `theorem four_pow_succ_lt_three_pow_doubleS (N : Nat) (hN : 3 ≤ N) : 4^(N+1) < 3^(2*N)` |
| 9849 | theorem | `gst_information_bridge_boundS` | `theorem gst_information_bridge_boundS (S A N : Nat) (hN : 3 ≤ N) (hA : A = 4^N) (hS : S < 4*A) : S < 3^(2*N)` |
| 9864 | theorem | `gst_information_bridge_nullS` | `theorem gst_information_bridge_nullS (S A N : Nat) (hN : 3 ≤ N) (hA : A = 4^N) (hS : S < 4*A) : S / 3^(2*N) = 0` |
| 9879 | theorem | `gst_shared_information_state_exactS` | `theorem gst_shared_information_state_exactS (A z T q : Nat) : gstAffineMulCarryS (4*A) (1 + 4*z) T q = gstAffineMulCarryS 4 1 (z + A*T) q + 4 * gstAffineMulCarryS A z T q` |
| 9915 | theorem | `gst_shared_information_state_forwardS` | `theorem gst_shared_information_state_forwardS (A z T q : Nat) : gstAffineMulCarryS (4*A) (1 + 4*z) T (q+1) = (gstAffineMulCarryS (4*A) (1 + 4*z) T q + (4*A) * gstDigitS T q) / 3` |
| 9938 | theorem | `gst_shared_information_bottom_coordinatesS` | `theorem gst_shared_information_bottom_coordinatesS (A z T q : Nat) (hD : gstAffineMulCarryS 4 1 (z + A*T) q < 4) : let S` |
| 9951 | theorem | `gst_shared_information_top_coordinateS` | `theorem gst_shared_information_top_coordinateS (A z T q N : Nat) (_hA : A = 4^N) (hApos : 0 < A) (hz1 : 1 + 4*z < A) : let S` |
| 9974 | theorem | `gst_parent_digit_from_informationS` | `theorem gst_parent_digit_from_informationS (A z T q : Nat) (hA3 : A % 3 = 1) : gstDigitS (z + A*T) q = (gstAffineMulCarryS A z T q + gstDigitS T q) % 3` |
| 9999 | def | `GSTSeededBadTraceS` | `def GSTSeededBadTraceS (seed R : Nat) : Prop` |
| 10004 | theorem | `gst_relative_affine_tail_divS` | `theorem gst_relative_affine_tail_divS (A Z Y : Nat) : (Z + A*Y) / 3 = (Z + A*(Y%3)) / 3 + A*(Y/3)` |
| 10013 | theorem | `gst_relative_affine_emitted_digitS` | `theorem gst_relative_affine_emitted_digitS (A Z Y : Nat) : (Z + A*Y) % 3 = (Z + A*(Y%3)) % 3` |
| 10021 | theorem | `gst_canonical_information_regeneratesS` | `theorem gst_canonical_information_regeneratesS (Q : Nat → Nat → Nat) (t n childOffset childMul originA A Z : Nat) (hrec : Q t (3*(n/3) + n%3) = Q t (n%3) + 3 * originA^(n%3) * Q (t+1) (n/3)) : let E` |
| 10064 | theorem | `gst_seeded_bad_trace_regenerates_tailS` | `theorem gst_seeded_bad_trace_regenerates_tailS (D X : Nat) (hbad : GSTSeededBadTraceS D X) : GSTSeededBadTraceS (gstAffineMulCarryS 4 D X 1) (X/3)` |
| 10076 | theorem | `gst_child_seed_after_regenerationS` | `theorem gst_child_seed_after_regenerationS (C Y : Nat) : gstAffineMulCarryS 4 C Y 1 = gstStepCarryS C (Y%3)` |
| 10083 | theorem | `gst_parent_seed_after_regenerationS` | `theorem gst_parent_seed_after_regenerationS (D X : Nat) : gstAffineMulCarryS 4 D X 1 = gstStepCarryS D (X%3)` |
| 10091 | theorem | `gst_null_gate_regenerates_seedS` | `theorem gst_null_gate_regenerates_seedS (Y : Nat) (hd : Y % 3 = 2) : gstAffineMulCarryS 4 0 Y 1 = 2` |
| 10098 | theorem | `gst_plus_gate_regenerates_seedS` | `theorem gst_plus_gate_regenerates_seedS (Y : Nat) (hd : Y % 3 = 2) : gstAffineMulCarryS 4 3 Y 1 = 3` |
| 10113 | def | `GSTHardPrefixOneTailS` | `def GSTHardPrefixOneTailS (Q : Nat → Nat → Nat) (z : Nat → Nat) (t n : Nat) : Nat` |
| 10117 | def | `GSTCanonicalBlockS` | `def GSTCanonicalBlockS (t : Nat) : Nat` |
| 10121 | theorem | `gst_hard_tail_parent_navigationS` | `theorem gst_hard_tail_parent_navigationS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (z : Nat → Nat) (hunit : ∀ t, 1 ≤ t → Q t 1 = 1 + 3*z t) (t n : Nat) (ht : 1 ≤ t) : Q t (1+3*n) = 1 + 3 * GSTHardPrefixOneTailS Q z t n` |
| 10136 | theorem | `gst_hard_tail_origin_one_recursionS` | `theorem gst_hard_tail_origin_one_recursionS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (z : Nat → Nat) (hunit : ∀ t, 1 ≤ t → Q t 1 = 1 + 3*z t) (t u : Nat) (ht : 1 ≤ t) : GSTHardPrefixOneTailS Q z t (3*u + 1) = z t + GSTCanonicalBlockS t + 3 * GSTCanonicalBlockS t * GSTHardPrefixOneTailS Q z (t+1) u` |
| 10154 | theorem | `gst_canonical_origin_two_repunitS` | `theorem gst_canonical_origin_two_repunitS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t : Nat) (ht : 1 ≤ t) : Q t 2 = Q t 1 + 4^(3^t) * Q t 1` |
| 10164 | theorem | `gst_hard_tail_origin_two_recursionS` | `theorem gst_hard_tail_origin_two_recursionS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (z : Nat → Nat) (hunit : ∀ t, 1 ≤ t → Q t 1 = 1 + 3*z t) (t u : Nat) (ht : 1 ≤ t) : GSTHardPrefixOneTailS Q z t (3*u + 2) = z t + GSTCanonicalBlockS t * Q (t+1) 1 + GSTCanonicalBlockS t * GSTCanonicalBlockS (t+1) + 3 * GSTCanonicalBlockS t * GSTCanonicalBlockS (t+1) * GSTHardPrefixOneTailS Q z (t+1) u` |
| 10185 | theorem | `gst_hard_tail_origin_one_mod3S` | `theorem gst_hard_tail_origin_one_mod3S (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (z : Nat → Nat) (hunit : ∀ t, 1 ≤ t → Q t 1 = 1 + 3*z t) (hz3 : ∀ t, 1 ≤ t → z t % 3 = 2) (t u : Nat) (ht : 1 ≤ t) : GSTHardPrefixOneTailS Q z t (3*u+1) % 3 = 0` |
| 10199 | theorem | `gst_hard_tail_origin_two_mod3S` | `theorem gst_hard_tail_origin_two_mod3S (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (z : Nat → Nat) (hunit : ∀ t, 1 ≤ t → Q t 1 = 1 + 3*z t) (hz3 : ∀ t, 1 ≤ t → z t % 3 = 2) (t u : Nat) (ht : 1 ≤ t) : GSTHardPrefixOneTailS Q z t (3*u+2) % 3 = 1` |
| 10217 | theorem | `gst_hard_tail_origin_one_div3S` | `theorem gst_hard_tail_origin_one_div3S (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (z : Nat → Nat) (hunit : ∀ t, 1 ≤ t → Q t 1 = 1 + 3*z t) (t u : Nat) (ht : 1 ≤ t) : GSTHardPrefixOneTailS Q z t (3*u+1) / 3 = (z t + GSTCanonicalBlockS t) / 3 + GSTCanonicalBlockS t * GSTHardPrefixOneTailS Q z (t+1) u` |
| 10236 | theorem | `gst_hard_tail_origin_two_div3S` | `theorem gst_hard_tail_origin_two_div3S (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (z : Nat → Nat) (hunit : ∀ t, 1 ≤ t → Q t 1 = 1 + 3*z t) (t u : Nat) (ht : 1 ≤ t) : GSTHardPrefixOneTailS Q z t (3*u+2) / 3 = (z t + GSTCanonicalBlockS t * Q (t+1) 1 + GSTCanonicalBlockS t * GSTCanonicalBlockS (t+1)) / 3 + GSTCanonicalBlockS t * GSTCanonicalBlockS (t+1) * GSTHardPrefixOneTailS Q z (t+1) u` |
| 10261 | theorem | `gst_bad_hard_tail_origin_one_regeneratesS` | `theorem gst_bad_hard_tail_origin_one_regeneratesS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (z : Nat → Nat) (hunit : ∀ t, 1 ≤ t → Q t 1 = 1 + 3*z t) (hz3 : ∀ t, 1 ≤ t → z t % 3 = 2) (t u : Nat) (ht : 1 ≤ t) (hbad : GSTSeededBadTraceS 1 (GSTHardPrefixOneTailS Q z t (3*u+1))) : GSTSeededBadTraceS 0 ((z t + GSTCanonicalBlockS t) / 3 + GSTCanonicalBlockS t * GSTHardPrefixOneTailS Q z (t+1) u)` |
| 10283 | theorem | `gst_bad_hard_tail_origin_two_regeneratesS` | `theorem gst_bad_hard_tail_origin_two_regeneratesS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (z : Nat → Nat) (hunit : ∀ t, 1 ≤ t → Q t 1 = 1 + 3*z t) (hz3 : ∀ t, 1 ≤ t → z t % 3 = 2) (t u : Nat) (ht : 1 ≤ t) (hbad : GSTSeededBadTraceS 1 (GSTHardPrefixOneTailS Q z t (3*u+2))) : GSTSeededBadTraceS 1 ((z t + GSTCanonicalBlockS t * Q (t+1) 1 + GSTCanonicalBlockS t * GSTCanonicalBlockS (t+1)) / 3 + GSTCanonicalBlockS t * GSTCanonicalBlockS (t+1) * GSTHardPrefixOneTailS Q z (t+1) u)` |
| 10308 | theorem | `gst_seed_one_fixed_of_parent_divisorS` | `theorem gst_seed_one_fixed_of_parent_divisorS (M H : Nat) (hdiv : M ∣ 1 + 3*H) : (1 + 4*H) % M = H % M` |
| 10318 | theorem | `gst_hard_tail_odd_origin_binary_fixedS` | `theorem gst_hard_tail_odd_origin_binary_fixedS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (z : Nat → Nat) (hunit : ∀ t, 1 ≤ t → Q t 1 = 1 + 3*z t) (t n : Nat) (ht : 1 ≤ t) (hnodd : n % 2 = 1) : (1 + 4*GSTHardPrefixOneTailS Q z t n) % Q t 2 = GSTHardPrefixOneTailS Q z t n % Q t 2` |
| 10354 | theorem | `gst_navigation_constant_origin_energyS` | `theorem gst_navigation_constant_origin_energyS : GSTCanonicalOriginEnergyS gstNavigationConstant` |
| 10360 | def | `gstCanonicalPrefixOffsetS` | `def gstCanonicalPrefixOffsetS (t : Nat) : Nat` |
| 10363 | theorem | `gst_navigation_constant_unit_prefixS` | `theorem gst_navigation_constant_unit_prefixS (t : Nat) (ht : 1 ≤ t) : gstNavigationConstant t 1 = 1 + 3 * gstCanonicalPrefixOffsetS t` |
| 10373 | theorem | `gst_canonical_prefix_offset_mod3S` | `theorem gst_canonical_prefix_offset_mod3S (t : Nat) (ht : 1 ≤ t) : gstCanonicalPrefixOffsetS t % 3 = 2` |
| 10387 | theorem | `gst_prefix_one_u_tail_eq_hard_tailS` | `theorem gst_prefix_one_u_tail_eq_hard_tailS (s n : Nat) : gstPrefixOneUPotentialTailS s n = GSTHardPrefixOneTailS gstNavigationConstant gstCanonicalPrefixOffsetS s n` |
| 10395 | theorem | `gst_residual_null_child_recurrenceS` | `theorem gst_residual_null_child_recurrenceS (s n : Nat) (hs : 1 ≤ s) (hn1 : n % 3 = 1) : let u` |
| 10419 | theorem | `gst_residual_null_branch_reductionS` | `theorem gst_residual_null_branch_reductionS (s n : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n) (hn1 : n % 3 = 1) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : let u` |
| 10484 | theorem | `gst_canonical_block_mod81_oneS` | `theorem gst_canonical_block_mod81_oneS (s : Nat) (hs : 4 ≤ s) : 4^(3^s) % 81 = 1` |
| 10496 | theorem | `gst_navigation_constant_four_mod243_stableS` | `theorem gst_navigation_constant_four_mod243_stableS (s : Nat) (hs : 4 ≤ s) : gstNavigationConstant s 4 % 243 = 226` |
| 10530 | def | `gstResidualNullTerminalS` | `def gstResidualNullTerminalS (s : Nat) : Nat` |
| 10534 | theorem | `gst_residual_null_terminal_mod27S` | `theorem gst_residual_null_terminal_mod27S (s : Nat) (hs : 4 ≤ s) : gstResidualNullTerminalS s % 27 = 25` |
| 10555 | theorem | `gst_residual_null_terminal_happyS` | `theorem gst_residual_null_terminal_happyS (s : Nat) (hs : 4 ≤ s) : gstDigitS (gstResidualNullTerminalS s) 2 = 2 ∧ (gstAffineMulCarryS 4 0 (gstResidualNullTerminalS s) 2 = 0 ∨ gstAffineMulCarryS 4 0 (gstResidualNullTerminalS s) 2 = 3)` |
| 10582 | theorem | `gst_residual_null_terminal_happy_s1S` | `theorem gst_residual_null_terminal_happy_s1S : gstDigitS (gstResidualNullTerminalS 1) 6 = 2 ∧ (gstAffineMulCarryS 4 0 (gstResidualNullTerminalS 1) 6 = 0 ∨ gstAffineMulCarryS 4 0 (gstResidualNullTerminalS 1) 6 = 3)` |
| 10588 | theorem | `gst_residual_null_terminal_happy_s2S` | `theorem gst_residual_null_terminal_happy_s2S : gstDigitS (gstResidualNullTerminalS 2) 7 = 2 ∧ (gstAffineMulCarryS 4 0 (gstResidualNullTerminalS 2) 7 = 0 ∨ gstAffineMulCarryS 4 0 (gstResidualNullTerminalS 2) 7 = 3)` |
| 10594 | theorem | `gst_residual_null_terminal_happy_s3S` | `theorem gst_residual_null_terminal_happy_s3S : gstDigitS (gstResidualNullTerminalS 3) 5 = 2 ∧ (gstAffineMulCarryS 4 0 (gstResidualNullTerminalS 3) 5 = 0 ∨ gstAffineMulCarryS 4 0 (gstResidualNullTerminalS 3) 5 = 3)` |
| 10601 | theorem | `gst_residual_null_terminal_happy_allS` | `theorem gst_residual_null_terminal_happy_allS (s : Nat) (hs : 1 ≤ s) : ∃ p, gstDigitS (gstResidualNullTerminalS s) p = 2 ∧ (gstAffineMulCarryS 4 0 (gstResidualNullTerminalS s) p = 0 ∨ gstAffineMulCarryS 4 0 (gstResidualNullTerminalS s) p = 3)` |
| 10619 | theorem | `gst_residual_null_origin_one_terminal_eqS` | `theorem gst_residual_null_origin_one_terminal_eqS (s : Nat) (hs : 1 ≤ s) : (gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) / 3 + GSTCanonicalBlockS s * GSTHardPrefixOneTailS gstNavigationConstant gstCanonicalPrefixOffsetS (s+1) 0 = gstResidualNullTerminalS s` |
| 10653 | theorem | `gst_residual_null_origin_one_bad_impossible_allS` | `theorem gst_residual_null_origin_one_bad_impossible_allS (s : Nat) (hs : 1 ≤ s) (hBad : GSTOmegaInfiniteBadTrace s 1 1) : False` |
| 10668 | theorem | `gst_residual_null_bad_forces_deeper_originS` | `theorem gst_residual_null_bad_forces_deeper_originS (s n : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n) (hn1 : n % 3 = 1) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : 1 ≤ n / 3` |
| 10694 | theorem | `gst_canonical_block_unit_mod9S` | `theorem gst_canonical_block_unit_mod9S (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t : Nat) (ht : 2 ≤ t) : 4^(3^t) % 9 = 1` |
| 10710 | theorem | `gst_canonical_block_unit_mod3S` | `theorem gst_canonical_block_unit_mod3S (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t : Nat) (ht : 1 ≤ t) : 4^(3^t) % 3 = 1` |
| 10726 | theorem | `gst_canonical_Q4_mod9S` | `theorem gst_canonical_Q4_mod9S (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t : Nat) (ht : 2 ≤ t) (hQ1_9 : Q t 1 % 9 = 7) (hQnext1_3 : Q (t+1) 1 % 3 = 1) : Q t 4 % 9 = 1` |
| 10755 | theorem | `gst_canonical_Q13_mod27S` | `theorem gst_canonical_Q13_mod27S (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (s : Nat) (hs : 2 ≤ s) (hQ1_27 : Q s 1 % 27 = 16) (hQnext1_9 : Q (s+1) 1 % 9 = 7) (hQnext2_3 : Q (s+2) 1 % 3 = 1) : Q s 13 % 27 = 19` |
| 10788 | class | `b` | `class b == 13 (mod 27). -/ theorem gst_canonical_mod27_13_residueS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (s b : Nat) (hs : 2 ≤ s) (hb13 : b % 27 = 13) (hQ1_27 : Q s 1 % 27 = 16) (hQnext1_9 : Q (s+1) 1 % 9 = 7) (hQnext2_3 : Q (s+2) 1 % 3 = 1) : Q s b % 27 = 19` |
| 10789 | theorem | `gst_canonical_mod27_13_residueS` | `theorem gst_canonical_mod27_13_residueS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (s b : Nat) (hs : 2 ≤ s) (hb13 : b % 27 = 13) (hQ1_27 : Q s 1 % 27 = 16) (hQnext1_9 : Q (s+1) 1 % 9 = 7) (hQnext2_3 : Q (s+2) 1 % 3 = 1) : Q s b % 27 = 19` |
| 10805 | theorem | `gst_residue19_is_null_gate2S` | `theorem gst_residue19_is_null_gate2S (R : Nat) (hR : R % 27 = 19) : gstDigitS R 2 = 2 ∧ gstCarryS R 2 = 0` |
| 10838 | theorem | `gst_navigation_constant_four_mod27S` | `theorem gst_navigation_constant_four_mod27S (s : Nat) (hs : 2 ≤ s) : gstNavigationConstant s 4 % 27 = 10` |
| 10855 | theorem | `gst_navigation_prefix_four_next_one_mod27S` | `theorem gst_navigation_prefix_four_next_one_mod27S (s u : Nat) (hs : 2 ≤ s) (hu : 1 ≤ u) (hu1 : u % 3 = 1) : gstNavigationConstant s (4 + 9*u) % 27 = 19` |
| 10897 | theorem | `gst_residual_null_second_trit_one_impossibleS` | `theorem gst_residual_null_second_trit_one_impossibleS (s n : Nat) (hs : 2 ≤ s) (hn : 1 ≤ n) (hn1 : n % 3 = 1) (hu1 : (n/3) % 3 = 1) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : False` |
| 10941 | theorem | `gst_residual_null_second_trit_zero_or_twoS` | `theorem gst_residual_null_second_trit_zero_or_twoS (s n : Nat) (hs : 2 ≤ s) (hn : 1 ≤ n) (hn1 : n % 3 = 1) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : (n/3) % 3 = 0 ∨ (n/3) % 3 = 2` |
| 10979 | theorem | `gst_canonical_origin_cut_carryS` | `theorem gst_canonical_origin_cut_carryS (s a k m : Nat) (hs : 1 ≤ s) : gstCarryS (gstNavigationConstant s (a + 3^k*m)) k = gstCarryS (gstNavigationConstant s a) k` |
| 11009 | theorem | `gst_canonical_origin_cut_multiplier_mod3S` | `theorem gst_canonical_origin_cut_multiplier_mod3S (s a : Nat) : 4^(3^s*a) % 3 = 1` |
| 11017 | theorem | `gst_navigation_constant_mod3_allS` | `theorem gst_navigation_constant_mod3_allS (s m : Nat) (hs : 1 ≤ s) : gstNavigationConstant s m % 3 = m % 3` |
| 11037 | theorem | `gst_canonical_origin_cut_digitS` | `theorem gst_canonical_origin_cut_digitS (s a k m : Nat) (hs : 1 ≤ s) : gstDigitS (gstNavigationConstant s (a + 3^k*m)) k = (gstDigitS (gstNavigationConstant s a) k + m % 3) % 3` |
| 11065 | theorem | `gst_canonical_origin_cut_witnessS` | `theorem gst_canonical_origin_cut_witnessS (s a k m : Nat) (hs : 1 ≤ s) (hcarry : gstCarryS (gstNavigationConstant s a) k = 0 ∨ gstCarryS (gstNavigationConstant s a) k = 3) (hdigit : (gstDigitS (gstNavigationConstant s a) k + m % 3) % 3 = 2) : GSTNavigationWitness (gstNavigationConstant s (a + 3^k*m))` |
| 11096 | theorem | `gst_canonical_bad_forbids_cut_shiftS` | `theorem gst_canonical_bad_forbids_cut_shiftS (s a k m : Nat) (hs : 1 ≤ s) (hno : ¬ GSTNavigationWitness (gstNavigationConstant s (a + 3^k*m))) (hcarry : gstCarryS (gstNavigationConstant s a) k = 0 ∨ gstCarryS (gstNavigationConstant s a) k = 3) : (gstDigitS (gstNavigationConstant s a) k + m % 3) % 3 ≠ 2` |
| 11127 | theorem | `gst_prefix_one_pure_power_axisS` | `theorem gst_prefix_one_pure_power_axisS (A D c z T E : Nat) (hA : A = 1 + D*c) (hc : c = 1 + 3*z) (hE : E = 1 + 3*D*T) : 3*D*(z + A*T) + (1+D) = A*E` |
| 11138 | theorem | `gst_prefix_one_pure_power_axis_powS` | `theorem gst_prefix_one_pure_power_axis_powS (A D c z T E N K : Nat) (hA : A = 1 + D*c) (hc : c = 1 + 3*z) (hE : E = 1 + 3*D*T) (hApow : A = 4^N) (hEpow : E = 4^K) : 3*D*(z + A*T) + (1+D) = 4^(N+K)` |
| 11152 | theorem | `gst_prefix_one_pure_two_axisS` | `theorem gst_prefix_one_pure_two_axisS (A D c z T E N K : Nat) (hA : A = 1 + D*c) (hc : c = 1 + 3*z) (hE : E = 1 + 3*D*T) (hApow : A = 2^(2*N)) (hEpow : E = 2^(2*K)) : 3*D*(z + A*T) + (1+D) = 2^(2*(N+K))` |
| 11171 | theorem | `gst_canonical_prefix_one_recurrenceS` | `theorem gst_canonical_prefix_one_recurrenceS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n : Nat) (ht : 1 ≤ t) : Q t (1 + 3*n) = Q t 1 + 3 * 4^(3^t) * Q (t+1) n` |
| 11183 | theorem | `gst_canonical_prefix_one_energy_squareS` | `theorem gst_canonical_prefix_one_energy_squareS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n : Nat) (ht : 1 ≤ t) : 1 + 3^(t+1) * Q t (1 + 3*n) = 4^(3^t) * (1 + 3^(t+2) * Q (t+1) n)` |
| 11204 | theorem | `gst_prefixed_tail_digitS` | `theorem gst_prefixed_tail_digitS (L X r q : Nat) (hL : L < 3^r) : gstDigitS (L + 3^r * X) (r+q) = gstDigitS X q` |
| 11217 | theorem | `gst_prefixed_tail_carryS` | `theorem gst_prefixed_tail_carryS (L X r q : Nat) (hL : L < 3^r) : gstCarryS (L + 3^r * X) (r+q) = gstAffineMulCarryS 4 ((4*L) / 3^r) X q` |
| 11236 | theorem | `gst_child_energy_stateS` | `theorem gst_child_energy_stateS (s T q : Nat) (hs : 1 ≤ s) : let E` |
| 11257 | theorem | `gst_parent_forced_prefix_seedS` | `theorem gst_parent_forced_prefix_seedS (s : Nat) (hs : 1 ≤ s) : (4 * (1 + 3^(s+1))) / 3^(s+2) = 1` |
| 11281 | theorem | `gst_parent_energy_stateS` | `theorem gst_parent_energy_stateS (s X q : Nat) (hs : 1 ≤ s) : let P` |
| 11315 | theorem | `gst_child_gate_embeds_phase_zero_energyS` | `theorem gst_child_gate_embeds_phase_zero_energyS (s T q : Nat) (hs : 1 ≤ s) (hgate : gstDigitS T q = 2 ∧ (gstCarryS T q = 0 ∨ gstCarryS T q = 3)) : let E0` |
| 11339 | theorem | `gst_phase_two_energy_boundary_gateS` | `theorem gst_phase_two_energy_boundary_gateS (s H : Nat) (hs : 1 ≤ s) : let E2` |
| 11380 | theorem | `gst_three_phase_energy_orbitS` | `theorem gst_three_phase_energy_orbitS (A D c z T H2 n : Nat) (hA : A = 1 + D*c) (hc : c = 1 + 3*z) (h0 : A^(3*n) = 1 + 3*D*T) (h2 : A^(3*n + 2) = 1 + 2*D + 3*D*H2) : let H1` |
| 11403 | def | `gstOmegaPressureEnergyS` | `def gstOmegaPressureEnergyS (t T : Nat) : Nat` |
| 11406 | def | `gstOmegaPressureTransferS` | `def gstOmegaPressureTransferS (t T j : Nat) : Nat` |
| 11410 | theorem | `gst_omega_pressure_energy_splitS` | `theorem gst_omega_pressure_energy_splitS (t T j : Nat) : gstOmegaPressureEnergyS t T = 1 + 3^(t+1+j) * (T / 3^j) + 3^(t+1) * (T % 3^j)` |
| 11433 | theorem | `gst_omega_pressure_transfer_le_energyS` | `theorem gst_omega_pressure_transfer_le_energyS (t T j : Nat) : gstOmegaPressureTransferS t T j ≤ gstOmegaPressureEnergyS t T` |
| 11449 | theorem | `gst_three_pow_succ_gt_pressureS` | `theorem gst_three_pow_succ_gt_pressureS (m : Nat) : m < 3^(m+1)` |
| 11461 | theorem | `gst_omega_pressure_two_above_energyS` | `theorem gst_omega_pressure_two_above_energyS (t T j : Nat) (hj : gstOmegaPressureEnergyS t T ≤ j) (hd : gstDigitS T j = 2) : gstOmegaPressureEnergyS t T < gstOmegaPressureTransferS t T j` |
| 11481 | theorem | `gst_omega_pressure_no_unbounded_twoS` | `theorem gst_omega_pressure_no_unbounded_twoS (t T : Nat) (hunbounded : ∀ M, ∃ j, M ≤ j ∧ gstDigitS T j = 2) : False` |
| 11506 | def | `gstOmegaNaturalTransferS` | `def gstOmegaNaturalTransferS (t T i : Nat) : Nat` |
| 11509 | theorem | `gst_omega_natural_transfer_prefixS` | `theorem gst_omega_natural_transfer_prefixS (t T K : Nat) : (Finset.range K).sum (fun i => gstOmegaNaturalTransferS t T i) = 3^(t+1) * (T % 3^K)` |
| 11526 | theorem | `gst_omega_natural_transfer_totalS` | `theorem gst_omega_natural_transfer_totalS (t T : Nat) : (Finset.range (T+1)).sum (fun i => gstOmegaNaturalTransferS t T i) = 3^(t+1) * T` |
| 11534 | theorem | `gst_omega_natural_transfer_is_energyS` | `theorem gst_omega_natural_transfer_is_energyS (t T : Nat) : 1 + (Finset.range (T+1)).sum (fun i => gstOmegaNaturalTransferS t T i) = gstOmegaPressureEnergyS t T` |
| 11541 | theorem | `gst_handwritten_navigation_omega_budgetS` | `theorem gst_handwritten_navigation_omega_budgetS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n : Nat) (ht : 1 ≤ t) : 1 + (Finset.range (Q t n + 1)).sum (fun i => gstOmegaNaturalTransferS t (Q t n) i) = 4^(3^t * n)` |
| 11552 | theorem | `gst_handwritten_prefix_one_omega_budgetS` | `theorem gst_handwritten_prefix_one_omega_budgetS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (s n : Nat) (hs : 1 ≤ s) : 1 + (Finset.range (Q (s+1) n + 1)).sum (fun i => gstOmegaNaturalTransferS (s+1) (Q (s+1) n) i) = 4^(3^(s+1) * n)` |
| 11562 | theorem | `gst_omega_natural_transfer_pos_of_big2S` | `theorem gst_omega_natural_transfer_pos_of_big2S (t T i : Nat) (hd : gstDigitS T i = 2) : 0 < gstOmegaNaturalTransferS t T i` |
| 11570 | theorem | `gst_omega_natural_transfer_zero_above_ceilingS` | `theorem gst_omega_natural_transfer_zero_above_ceilingS (t T i : Nat) (hi : T+1 ≤ i) : gstOmegaNaturalTransferS t T i = 0` |
| 11581 | theorem | `gst_handwritten_child_gate_packet_and_energyS` | `theorem gst_handwritten_child_gate_packet_and_energyS (s T i : Nat) (hs : 1 ≤ s) (hgate : gstDigitS T i = 2 ∧ (gstCarryS T i = 0 ∨ gstCarryS T i = 3)) : 0 < gstOmegaNaturalTransferS (s+1) T i ∧ (let U` |
| 11596 | def | `gstOmegaNaturalFutureS` | `def gstOmegaNaturalFutureS (t T i : Nat) : Nat` |
| 11599 | def | `gstOmegaNaturalPastS` | `def gstOmegaNaturalPastS (t T i : Nat) : Nat` |
| 11602 | theorem | `gst_omega_natural_energy_splitS` | `theorem gst_omega_natural_energy_splitS (t T i : Nat) : gstOmegaPressureEnergyS t T = 1 + gstOmegaNaturalFutureS t T i + gstOmegaNaturalPastS t T i` |
| 11609 | theorem | `gst_omega_natural_future_transferS` | `theorem gst_omega_natural_future_transferS (t T i : Nat) : gstOmegaNaturalFutureS t T i = gstOmegaNaturalFutureS t T (i+1) + gstOmegaNaturalTransferS t T i` |
| 11630 | theorem | `gst_omega_natural_past_transferS` | `theorem gst_omega_natural_past_transferS (t T i : Nat) : gstOmegaNaturalPastS t T (i+1) = gstOmegaNaturalPastS t T i + gstOmegaNaturalTransferS t T i` |
| 11645 | theorem | `gst_omega_natural_simultaneous_transferS` | `theorem gst_omega_natural_simultaneous_transferS (t T i : Nat) : gstOmegaNaturalFutureS t T i = gstOmegaNaturalFutureS t T (i+1) + gstOmegaNaturalTransferS t T i ∧ gstOmegaNaturalPastS t T (i+1) = gstOmegaNaturalPastS t T i + gstOmegaNaturalTransferS t T i` |
| 11656 | def | `gstOriginNaturalTritS` | `def gstOriginNaturalTritS (n t : Nat) : Nat` |
| 11658 | theorem | `gst_origin_phase_prefixS` | `theorem gst_origin_phase_prefixS (s n K : Nat) : (Finset.range K).sum (fun t => 3^(s+t) * gstOriginNaturalTritS n t) = 3^s * (n % 3^K)` |
| 11675 | theorem | `gst_origin_phase_totalS` | `theorem gst_origin_phase_totalS (s n : Nat) : (Finset.range (n+1)).sum (fun t => 3^(s+t) * gstOriginNaturalTritS n t) = 3^s * n` |
| 11683 | theorem | `gst_origin_phase_reconstructs_energyS` | `theorem gst_origin_phase_reconstructs_energyS (s n : Nat) : 4^((Finset.range (n+1)).sum (fun t => 3^(s+t) * gstOriginNaturalTritS n t)) = 4^(3^s * n)` |
| 11697 | def | `gstOriginRemainingUS` | `def gstOriginRemainingUS (t n : Nat) : Nat` |
| 11699 | def | `gstOriginConsumedPhaseS` | `def gstOriginConsumedPhaseS (t n : Nat) : Nat` |
| 11702 | def | `gstOriginMultiplierStepS` | `def gstOriginMultiplierStepS (M t n : Nat) : Nat` |
| 11706 | theorem | `gst_origin_simultaneous_mul_divS` | `theorem gst_origin_simultaneous_mul_divS (M t n : Nat) : M * gstOriginRemainingUS t n = gstOriginMultiplierStepS M t n * gstOriginRemainingUS (t+1) (n/3)` |
| 11716 | def | `gstOriginConsumedPrefixUS` | `def gstOriginConsumedPrefixUS (t n K : Nat) : Nat` |
| 11721 | theorem | `gst_origin_prefix_remaining_U_conservationS` | `theorem gst_origin_prefix_remaining_U_conservationS (t n K : Nat) : gstOriginConsumedPrefixUS t n K * gstOriginRemainingUS (t+K) (n / 3^K) = gstOriginRemainingUS t n` |
| 11743 | theorem | `gst_origin_total_U_absorbedS` | `theorem gst_origin_total_U_absorbedS (t n : Nat) : gstOriginConsumedPrefixUS t n (n+1) = gstOriginRemainingUS t n` |
| 11769 | theorem | `gst_canonical_natural_origin_recurrenceS` | `theorem gst_canonical_natural_origin_recurrenceS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n : Nat) (ht : 1 ≤ t) : Q t n = Q t (n % 3) + 3 * (4^(3^t))^(n % 3) * Q (t+1) (n/3)` |
| 11789 | theorem | `gst_omega_past_is_origin_prefixS` | `theorem gst_omega_past_is_origin_prefixS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n K : Nat) (ht : 1 ≤ t) : gstOmegaNaturalPastS t (Q t n) K = 3^(t+1) * (Q t (n % 3^K) % 3^K)` |
| 11800 | theorem | `gst_omega_past_origin_power_fingerprintS` | `theorem gst_omega_past_origin_power_fingerprintS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n K : Nat) (ht : 1 ≤ t) : 4^(3^t * (n % 3^K)) % 3^(t+1+K) = 1 + gstOmegaNaturalPastS t (Q t n) K` |
| 11856 | theorem | `gst_canonical_information_U_commuting_stepS` | `theorem gst_canonical_information_U_commuting_stepS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n childOffset childMul A Z : Nat) (ht : 1 ≤ t) : let originA` |
| 11893 | theorem | `gst_handwritten_two_axis_same_energyS` | `theorem gst_handwritten_two_axis_same_energyS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n : Nat) (ht : 1 ≤ t) : 4^((Finset.range (n+1)).sum (fun r => 3^(t+r) * gstOriginNaturalTritS n r)) = 1 + (Finset.range (Q t n + 1)).sum (fun i => gstOmegaNaturalTransferS t (Q t n) i)` |
| 11917 | theorem | `gst_retained_offset_u_state_stepS` | `theorem gst_retained_offset_u_state_stepS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (t n offset mul seed : Nat) (ht : 1 ≤ t) (hbad : GSTSeededBadTraceS seed (offset + mul * Q t n)) : let originA` |
| 11988 | theorem | `gst_retained_offset_origin_strictS` | `theorem gst_retained_offset_origin_strictS (n : Nat) (hn : 1 ≤ n) : n/3 < n` |
| 11994 | theorem | `gst_residual_null_retained_state_shapeS` | `theorem gst_residual_null_retained_state_shapeS (s u : Nat) : (gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) / 3 + GSTCanonicalBlockS s * GSTHardPrefixOneTailS gstNavigationConstant gstCanonicalPrefixOffsetS (s+1) u = ((gstCanonicalPrefixOffsetS s + GSTCanonicalBlockS s) / 3 + GSTCanonicalBlockS s * gstCanonicalPrefixOffsetS (s+1)) + (GSTCanonicalBlockS s * GSTCanonicalBlockS (s+1)) * gstNavigationConstant (s+2) u` |
| 12031 | inductive | `GSTSpaceV2S` | `inductive GSTSpaceV2S \| null \| altMinus \| gstPlus deriving Repr, DecidableEq def gstSpaceV2S (C : Nat) : GSTSpaceV2S` |
| 12037 | def | `gstSpaceV2S` | `def gstSpaceV2S (C : Nat) : GSTSpaceV2S` |
| 12041 | structure | `GSTSevenAxisVertexV2S` | `structure GSTSevenAxisVertexV2S where x : Nat xNext : Nat carry : Nat space : GSTSpaceV2S digit : Nat boundary : Nat descent : Nat nextDescent : Nat deriving Repr /-- Canonical construction of one V2 vertex. The additional V2 invariants are projections/overlays on this vertex; they are not replacement dimensions. -/` |
| 12054 | def | `gstSevenAxisVertexV2S` | `def gstSevenAxisVertexV2S (R N p : Nat) : GSTSevenAxisVertexV2S where x` |
| 12066 | structure | `GSTGraphV2OverlayS` | `structure GSTGraphV2OverlayS where sharedCarrier : Nat affineQuotient : Nat highRemainder : Nat phase : Nat paradoxEnergy : Nat deriving Repr /-- The two residue classes of the shared carrier which realise a parent Happy Gate for the current child digit r. -/ def GSTParentHappyResidue12S (S r : Nat) : Prop` |
| 12076 | def | `GSTParentHappyResidue12S` | `def GSTParentHappyResidue12S (S r : Nat) : Prop` |
| 12084 | theorem | `gst_parent_happy_iff_shared_residue12S` | `theorem gst_parent_happy_iff_shared_residue12S (S D Z r : Nat) (hD : D < 4) (hr : r < 3) (hS : S = D + 4*Z) : (((Z + r) % 3 = 2) ∧ (D = 0 ∨ D = 3)) ↔ GSTParentHappyResidue12S S r` |
| 12104 | theorem | `gst_parent_bad_iff_avoids_shared_residue12S` | `theorem gst_parent_bad_iff_avoids_shared_residue12S (S D Z r : Nat) (hD : D < 4) (hr : r < 3) (hS : S = D + 4*Z) : GSTBadPairS D ((Z+r) % 3) ↔ ¬ GSTParentHappyResidue12S S r` |
| 12115 | theorem | `gst_parent_bad_at_child_two_residue12S` | `theorem gst_parent_bad_at_child_two_residue12S (S D Z : Nat) (hD : D < 4) (hS : S = D + 4*Z) (hbad : GSTBadPairS D ((Z+2) % 3)) : S % 12 ≠ 0 ∧ S % 12 ≠ 3` |
| 12132 | theorem | `gst_phase_micro_output01S` | `theorem gst_phase_micro_output01S (A z H0 H1 : Nat) (hH1 : H1 = z + A*H0) : 1 + 4*H1 = (1 + 4*z) + A*(4*H0)` |
| 12140 | theorem | `gst_phase_micro_output12S` | `theorem gst_phase_micro_output12S (A N c z H1 H2 : Nat) (hA : A = 1 + 3*N*c) (hc : c = 1 + 3*z) (hH2 : H2 = z + N*c + A*H1) : 2 + 4*H2 = (1 + 4*z + N*c) + A*(1 + 4*H1)` |
| 12150 | theorem | `gst_phase_micro_output20S` | `theorem gst_phase_micro_output20S (A N c z H2 H0next : Nat) (hA : A = 1 + 3*N*c) (hc : c = 1 + 3*z) (hH0 : H0next = z + 1 + 2*N*c + A*H2) : 4*H0next = (2 + 4*z + 2*N*c) + A*(2 + 4*H2)` |
| 12160 | theorem | `gst_phase_micro_output_energyS` | `theorem gst_phase_micro_output_energyS (E D p H : Nat) (hE : E = 1 + p*D + 3*D*H) : 4*E = 4 + p*D + 3*D*(p + 4*H)` |
| 12168 | theorem | `gst_seeded_output_digit_exactS` | `theorem gst_seeded_output_digit_exactS (seed H q : Nat) : gstDigitS (seed + 4*H) q = (gstAffineMulCarryS 4 seed H q + gstDigitS H q) % 3` |
| 12176 | theorem | `gst_seeded_happy_iff_common_twoS` | `theorem gst_seeded_happy_iff_common_twoS (seed H q : Nat) (hseed : seed < 4) : (gstDigitS H q = 2 ∧ (gstAffineMulCarryS 4 seed H q = 0 ∨ gstAffineMulCarryS 4 seed H q = 3)) ↔ (gstDigitS H q = 2 ∧ gstDigitS (seed + 4*H) q = 2)` |
| 12199 | theorem | `gst_seeded_bad_iff_no_common_twoS` | `theorem gst_seeded_bad_iff_no_common_twoS (seed H : Nat) (hseed : seed < 4) : GSTSeededBadTraceS seed H ↔ ∀ q, ¬ (gstDigitS H q = 2 ∧ gstDigitS (seed + 4*H) q = 2)` |
| 12216 | def | `gstLocalRotateS` | `def gstLocalRotateS (x : Nat × Nat) : Nat × Nat` |
| 12222 | theorem | `gst_local_rotate_fiveS` | `theorem gst_local_rotate_fiveS (C d : Nat) (hC : C < 4) (hd : d < 3) : gstLocalRotateS (gstLocalRotateS (gstLocalRotateS (gstLocalRotateS (gstLocalRotateS (C,d))))) = (C,d)` |
| 12247 | def | `gstPrefixedModulusS` | `def gstPrefixedModulusS (B q : Nat) : Nat` |
| 12250 | theorem | `gst_prefixed_residue_exactS` | `theorem gst_prefixed_residue_exactS (P B H E q : Nat) (hB : 1 ≤ B) (hP : P < B) (hE : E = P + B*H) : E % gstPrefixedModulusS B q = P + B*(H % 3^q)` |
| 12278 | theorem | `gst_prefixed_residue_stepS` | `theorem gst_prefixed_residue_stepS (P B H q : Nat) : P + B*(H % 3^(q+1)) = (P + B*(H % 3^q)) + gstPrefixedModulusS B q * gstDigitS H q` |
| 12288 | theorem | `gst_prefixed_digit_two_iff_residue_jumpS` | `theorem gst_prefixed_digit_two_iff_residue_jumpS (P B H E q : Nat) (hB : 1 ≤ B) (hP : P < B) (hE : E = P + B*H) : gstDigitS H q = 2 ↔ E % gstPrefixedModulusS B (q+1) = E % gstPrefixedModulusS B q + 2 * gstPrefixedModulusS B q` |
| 12321 | theorem | `gst_prefixed_common_two_iff_double_residue_jumpS` | `theorem gst_prefixed_common_two_iff_double_residue_jumpS (P0 P1 B H0 H1 E0 E1 q : Nat) (hB : 1 ≤ B) (hP0 : P0 < B) (hP1 : P1 < B) (hE0 : E0 = P0 + B*H0) (hE1 : E1 = P1 + B*H1) : (gstDigitS H0 q = 2 ∧ gstDigitS H1 q = 2) ↔ (E0 % gstPrefixedModulusS B (q+1) = E0 % gstPrefixedModulusS B q + 2*gstPrefixedModulusS B q ∧ E1 % gstPrefixedModulusS B (q+1) = E1 % gstPrefixedModulusS B q + 2*gstPrefixedModulusS B q)` |
| 12336 | def | `GSTDoubleJumpS` | `def GSTDoubleJumpS (B E q : Nat) : Prop` |
| 12344 | theorem | `gst_phase0_common_two_iff_double_jumpS` | `theorem gst_phase0_common_two_iff_double_jumpS (D T E q : Nat) (hD : 3 ≤ D) (hE : E = 1 + 3*D*T) : (gstDigitS T q = 2 ∧ gstDigitS (4*T) q = 2) ↔ GSTDoubleJumpS (3*D) E q` |
| 12359 | theorem | `gst_phase1_common_two_iff_double_jumpS` | `theorem gst_phase1_common_two_iff_double_jumpS (D H E q : Nat) (hD : 3 ≤ D) (hE : E = 1 + D + 3*D*H) : (gstDigitS H q = 2 ∧ gstDigitS (1+4*H) q = 2) ↔ GSTDoubleJumpS (3*D) E q` |
| 12387 | theorem | `gst_pow4_mod3_oneS` | `theorem gst_pow4_mod3_oneS (m : Nat) : 4^m % 3 = 1` |
| 12393 | theorem | `gst_pow4_exponent_lift_one_digitS` | `theorem gst_pow4_exponent_lift_one_digitS (p m c : Nat) (hA : 4^(3^p) = 1 + 3^(p+1)*c) (hc : c % 3 = 1) : gstDigitS (4^(m + 3^p)) (p+1) = (gstDigitS (4^m) (p+1) + 1) % 3` |
| 12415 | theorem | `gst_pow4_exponent_lift_two_digitS` | `theorem gst_pow4_exponent_lift_two_digitS (p m c : Nat) (hA : 4^(3^p) = 1 + 3^(p+1)*c) (hc : c % 3 = 1) : gstDigitS (4^(m + 2*3^p)) (p+1) = (gstDigitS (4^m) (p+1) + 2) % 3` |
| 12432 | theorem | `gst_pow4_exponent_trit_lift_digitS` | `theorem gst_pow4_exponent_trit_lift_digitS (p m c a : Nat) (ha : a < 3) (hA : 4^(3^p) = 1 + 3^(p+1)*c) (hc : c % 3 = 1) : gstDigitS (4^(m + a*3^p)) (p+1) = (gstDigitS (4^m) (p+1) + a) % 3` |
| 12464 | def | `gstStripQuotientS` | `def gstStripQuotientS (r M j : Nat) : Nat` |
| 12467 | def | `gstStripCarryS` | `def gstStripCarryS (r M j : Nat) : Nat` |
| 12471 | theorem | `gst_strip_quotient_succS` | `theorem gst_strip_quotient_succS (r M j : Nat) (hM : 0 < M) : gstStripQuotientS r M (j+1) = 4 * gstStripQuotientS r M j + gstStripCarryS r M j` |
| 12496 | theorem | `gst_strip_carry_lt_fourS` | `theorem gst_strip_carry_lt_fourS (r M j : Nat) (hM : 0 < M) : gstStripCarryS r M j < 4` |
| 12507 | theorem | `gst_strip_quotient_succ_mod4S` | `theorem gst_strip_quotient_succ_mod4S (r M j : Nat) (hM : 0 < M) : gstStripQuotientS r M (j+1) % 4 = gstStripCarryS r M j` |
| 12515 | theorem | `gst_strip_quotient_succ_div4S` | `theorem gst_strip_quotient_succ_div4S (r M j : Nat) (hM : 0 < M) : gstStripQuotientS r M (j+1) / 4 = gstStripQuotientS r M j` |
| 12529 | theorem | `gst_strip_quotient_shift_divS` | `theorem gst_strip_quotient_shift_divS (r M i k : Nat) (hM : 0 < M) : gstStripQuotientS r M (i+k) / 4^k = gstStripQuotientS r M i` |
| 12547 | theorem | `gst_strip_carry_is_information_digitS` | `theorem gst_strip_carry_is_information_digitS (r M i k : Nat) (hM : 0 < M) : gstStripQuotientS r M (i+k+1) / 4^k % 4 = gstStripCarryS r M i` |
| 12564 | theorem | `gst_shared_information_is_carry_wordS` | `theorem gst_shared_information_is_carry_wordS (N D c z T q : Nat) (hD : 3 ≤ D) (hA : 4^N = 1 + D*c) (hc : c = 1 + 3*z) : gstStripQuotientS (1 + 3*D*(T % 3^q)) (3*D*3^q) (N+1) = gstAffineMulCarryS 4 1 (z + 4^N*T) q + 4 * gstAffineMulCarryS (4^N) z T q` |
| 12669 | def | `GSTNo22S` | `def GSTNo22S (X : Nat) : Prop` |
| 12673 | theorem | `gst_no22_of_seeded_badS` | `theorem gst_no22_of_seeded_badS (D X : Nat) (hD : D < 4) (hbad : ∀ j, GSTBadPairS (gstAffineMulCarryS 4 D X j) (gstDigitS X j)) : GSTNo22S X` |
| 12682 | theorem | `gst_no22_div_three_powS` | `theorem gst_no22_div_three_powS (X q : Nat) (hno : GSTNo22S X) : GSTNo22S (X / 3^q)` |
| 12695 | theorem | `gst_no22_low_pair_le_sevenS` | `theorem gst_no22_low_pair_le_sevenS (X : Nat) (hno : GSTNo22S X) : X % 9 ≤ 7` |
| 12734 | theorem | `gst_no22_nine_power_boundS` | `theorem gst_no22_nine_power_boundS (X m : Nat) (hX : X < 9^m) (hno : GSTNo22S X) : 8 * X ≤ 7 * (9^m - 1)` |
| 12766 | theorem | `gst_seeded_bad_nine_power_boundS` | `theorem gst_seeded_bad_nine_power_boundS (D X m : Nat) (hD : D < 4) (hbad : ∀ j, GSTBadPairS (gstAffineMulCarryS 4 D X j) (gstDigitS X j)) (hX : X < 9^m) : 8 * X ≤ 7 * (9^m - 1)` |
| 12788 | def | `GSTHighBadTraceS` | `def GSTHighBadTraceS (R cut : Nat) : Prop` |
| 12793 | theorem | `gst_child_bad_iff_energy_high_badS` | `theorem gst_child_bad_iff_energy_high_badS (s T : Nat) (hs : 1 ≤ s) : GSTSeededBadTraceS 0 T ↔ GSTHighBadTraceS (1 + 3^(s+2) * T) (s+2)` |
| 12812 | theorem | `gst_parent_bad_iff_energy_high_badS` | `theorem gst_parent_bad_iff_energy_high_badS (s X : Nat) (hs : 1 ≤ s) : GSTSeededBadTraceS 1 X ↔ GSTHighBadTraceS ((1 + 3^(s+1)) + 3^(s+2) * X) (s+2)` |
| 12833 | theorem | `gst_information_descent_iff_high_tail_transferS` | `theorem gst_information_descent_iff_high_tail_transferS (s T X : Nat) (hs : 1 ≤ s) : (GSTSeededBadTraceS 1 X → GSTSeededBadTraceS 0 T) ↔ (GSTHighBadTraceS ((1 + 3^(s+1)) + 3^(s+2) * X) (s+2) → GSTHighBadTraceS (1 + 3^(s+2) * T) (s+2))` |
| 12855 | theorem | `gst_pure_power_strip_input_residueS` | `theorem gst_pure_power_strip_input_residueS (D T E K q : Nat) (hD : 1 ≤ D) (hE : E = 1 + 3*D*T) (hPow : E = 4^K) : 4^K % (3*D*3^q) = 1 + 3*D*(T % 3^q)` |
| 12896 | def | `gstWideCarryS` | `def gstWideCarryS (B R p : Nat) : Nat` |
| 12899 | def | `gstWideDigitS` | `def gstWideDigitS (R p : Nat) : Nat` |
| 12903 | theorem | `gst_wide_carry_forward_exactS` | `theorem gst_wide_carry_forward_exactS (B R p : Nat) : gstWideCarryS B R (p+1) = (gstWideCarryS B R p + B * gstWideDigitS R p) / 3` |
| 12919 | theorem | `gst_wide_quotient_decompositionS` | `theorem gst_wide_quotient_decompositionS (B R p : Nat) : (B*R) / 3^p = gstWideCarryS B R p + B * (R / 3^p)` |
| 12939 | theorem | `gst_wide_output_digit_exactS` | `theorem gst_wide_output_digit_exactS (B R p : Nat) : gstWideDigitS (B*R) p = (gstWideCarryS B R p + B * gstWideDigitS R p) % 3` |
| 12962 | theorem | `gst_strip_conservation_exactS` | `theorem gst_strip_conservation_exactS (B R p : Nat) : B * gstWideDigitS R p + gstWideCarryS B R p = gstWideDigitS (B*R) p + 3 * gstWideCarryS B R (p+1)` |
| 12978 | theorem | `gst_power_four_strip_conservationS` | `theorem gst_power_four_strip_conservationS (N R p : Nat) : 4^(N+1) * gstWideDigitS R p + gstWideCarryS (4^(N+1)) R p = gstWideDigitS (4^(N+1) * R) p + 3 * gstWideCarryS (4^(N+1)) R (p+1)` |
| 12988 | theorem | `gst_wide_carry_is_carry_wordS` | `theorem gst_wide_carry_is_carry_wordS (N R p : Nat) : gstWideCarryS (4^(N+1)) R p = (4^(N+1) * (R % 3^p)) / 3^p` |
| 13005 | def | `gstCellMassV2S` | `def gstCellMassV2S (C d : Nat) : Nat` |
| 13007 | def | `gstCellOutputV2S` | `def gstCellOutputV2S (C d : Nat) : Nat` |
| 13009 | def | `gstCellNextCarryV2S` | `def gstCellNextCarryV2S (C d : Nat) : Nat` |
| 13012 | theorem | `gst_cell_mass_conservationV2S` | `theorem gst_cell_mass_conservationV2S (C d : Nat) : gstCellMassV2S C d = gstCellOutputV2S C d + 3 * gstCellNextCarryV2S C d` |
| 13020 | theorem | `gst_cell_survive_iff_massV2S` | `theorem gst_cell_survive_iff_massV2S (C d : Nat) (hC : C < 4) (hd : d < 3) : (d = 2 ∧ gstCellOutputV2S C d = 2) ↔ (gstCellMassV2S C d = 8 ∨ gstCellMassV2S C d = 11)` |
| 13031 | theorem | `gst_cell_create_iff_massV2S` | `theorem gst_cell_create_iff_massV2S (C d : Nat) (hC : C < 4) (hd : d < 3) : (d ≠ 2 ∧ gstCellOutputV2S C d = 2) ↔ (gstCellMassV2S C d = 2 ∨ gstCellMassV2S C d = 5)` |
| 13042 | theorem | `gst_cell_destroy_iff_massV2S` | `theorem gst_cell_destroy_iff_massV2S (C d : Nat) (hC : C < 4) (hd : d < 3) : (d = 2 ∧ gstCellOutputV2S C d ≠ 2) ↔ (gstCellMassV2S C d = 9 ∨ gstCellMassV2S C d = 10)` |
| 13054 | theorem | `gst_parent_cell_mass_from_sharedV2S` | `theorem gst_parent_cell_mass_from_sharedV2S (S D Z r : Nat) (hD : D < 4) (hr : r < 3) (hS : S = D + 4*Z) : gstCellMassV2S D ((Z+r)%3) = (S + 4*r) % 12` |
| 13077 | theorem | `gst_parent_survive_iff_shared_mass_sectorV2S` | `theorem gst_parent_survive_iff_shared_mass_sectorV2S (S D Z r : Nat) (hD : D < 4) (hr : r < 3) (hS : S = D + 4*Z) : (((Z+r)%3 = 2) ∧ (gstCellOutputV2S D ((Z+r)%3) = 2)) ↔ ((S + 4*r) % 12 = 8 ∨ (S + 4*r) % 12 = 11)` |
| 13097 | theorem | `gst_local_rotate_mass_mod11V2S` | `theorem gst_local_rotate_mass_mod11V2S (C d : Nat) (hC : C < 4) (hd : d < 3) : let y` |
| 13110 | def | `GSTBig2MassSpeciesV2S` | `def GSTBig2MassSpeciesV2S (M : Nat) : Prop` |
| 13114 | theorem | `gst_child_happy_has_big2_mass_speciesV2S` | `theorem gst_child_happy_has_big2_mass_speciesV2S (C : Nat) (hC : C = 0 ∨ C = 3) : GSTBig2MassSpeciesV2S (gstCellMassV2S C 2)` |
| 13121 | theorem | `gst_big2_species_rotate_closedV2S` | `theorem gst_big2_species_rotate_closedV2S (C d : Nat) (hC : C < 4) (hd : d < 3) (hbig : GSTBig2MassSpeciesV2S (gstCellMassV2S C d)) : let y` |
| 13135 | theorem | `gst_big2_species_hits_survive_within_fourV2S` | `theorem gst_big2_species_hits_survive_within_fourV2S (C d : Nat) (hC : C < 4) (hd : d < 3) (hbig : GSTBig2MassSpeciesV2S (gstCellMassV2S C d)) : let x0` |
| 13168 | theorem | `gst_affine_block_step_exactV2S` | `theorem gst_affine_block_step_exactV2S (B z T q k : Nat) : gstAffineMulCarryS B z T (q+k) = (gstAffineMulCarryS B z T q + B * ((T / 3^q) % 3^k)) / 3^k` |
| 13198 | theorem | `gst_shared_information_block_echoV2S` | `theorem gst_shared_information_block_echoV2S (A c D z T q k : Nat) (hD : D = 3^k) (hA : A = 1 + D*c) : let S` |
| 13243 | def | `gstResidueTowerModulusS` | `def gstResidueTowerModulusS (D q : Nat) : Nat` |
| 13246 | theorem | `gst_residue_tower_stepS` | `theorem gst_residue_tower_stepS (D T q : Nat) : 1 + 3*D*(T % 3^(q+1)) = (1 + 3*D*(T % 3^q)) + gstResidueTowerModulusS D q * gstDigitS T q` |
| 13257 | theorem | `gst_pure_power_residue_tower_exactS` | `theorem gst_pure_power_residue_tower_exactS (D T E K q : Nat) (hD : 1 ≤ D) (hE : E = 1 + 3*D*T) (hPow : E = 4^K) : 4^K % gstResidueTowerModulusS D q = 1 + 3*D*(T % 3^q)` |
| 13269 | theorem | `gst_residue_tower_modulus_canonicalS` | `theorem gst_residue_tower_modulus_canonicalS (s q : Nat) : gstResidueTowerModulusS (3^(s+1)) q = 3^(s+2+q)` |
| 13282 | theorem | `gst_residue_strip_carry_is_exact_power_carryS` | `theorem gst_residue_strip_carry_is_exact_power_carryS (s K q i : Nat) : gstStripCarryS (4^K % gstResidueTowerModulusS (3^(s+1)) q) (gstResidueTowerModulusS (3^(s+1)) q) i = gstCarryS (4^(K+i)) (s+2+q)` |
| 13304 | theorem | `gst_residue_strip_quotient_is_exact_power_wide_carryS` | `theorem gst_residue_strip_quotient_is_exact_power_wide_carryS (s K q width : Nat) : gstStripQuotientS (4^K % gstResidueTowerModulusS (3^(s+1)) q) (gstResidueTowerModulusS (3^(s+1)) q) width = (4^width * (4^K % 3^(s+2+q))) / 3^(s+2+q)` |
| 13315 | theorem | `gst_shared_state_is_pure_power_residue_stripS` | `theorem gst_shared_state_is_pure_power_residue_stripS (N D c z T E K q : Nat) (hD3 : 3 ≤ D) (hD1 : 1 ≤ D) (hA : 4^N = 1 + D*c) (hc : c = 1 + 3*z) (hE : E = 1 + 3*D*T) (hPow : E = 4^K) : gstStripQuotientS (4^K % gstResidueTowerModulusS D q) (gstResidueTowerModulusS D q) (N+1) = gstAffineMulCarryS 4 1 (z + 4^N*T) q +` |
| 13336 | theorem | `gst_shared_state_is_exact_power_rectangleS` | `theorem gst_shared_state_is_exact_power_rectangleS (s N c z T E K q : Nat) (hs : 1 ≤ s) (hA : 4^N = 1 + 3^(s+1)*c) (hc : c = 1 + 3*z) (hE : E = 1 + 3*3^(s+1)*T) (hPow : E = 4^K) : gstWideCarryS (4^(N+1)) (4^K) (s+2+q) = gstAffineMulCarryS 4 1 (z + 4^N*T) q + 4 * gstAffineMulCarryS (4^N) z T q` |
| 13367 | theorem | `gst_exact_power_rectangle_is_shared_carrierS` | `theorem gst_exact_power_rectangle_is_shared_carrierS (s N c z T E K q : Nat) (hs : 1 ≤ s) (hA : 4^N = 1 + 3^(s+1)*c) (hc : c = 1 + 3*z) (hE : E = 1 + 3*3^(s+1)*T) (hPow : E = 4^K) : gstWideCarryS (4^(N+1)) (4^K) (s+2+q) = gstAffineMulCarryS (4*(4^N)) (1 + 4*z) T q` |
| 13384 | theorem | `gst_exact_power_block_channel_echoS` | `theorem gst_exact_power_block_channel_echoS (s N c z T E K q : Nat) (hs : 1 ≤ s) (hA : 4^N = 1 + 3^(s+1)*c) (hc : c = 1 + 3*z) (hE : E = 1 + 3*3^(s+1)*T) (hPow : E = 4^K) : let U` |
| 13419 | theorem | `gst_exact_power_rectangle_conservationS` | `theorem gst_exact_power_rectangle_conservationS (s N K q : Nat) : 4^(N+1) * gstDigitS (4^K) (s+2+q) + gstWideCarryS (4^(N+1)) (4^K) (s+2+q) = gstDigitS (4^(K+N+1)) (s+2+q) + 3 * gstWideCarryS (4^(N+1)) (4^K) ((s+2+q)+1)` |
| 13435 | theorem | `gst_pure_power_parent_bad_forbids_residue_sectorS` | `theorem gst_pure_power_parent_bad_forbids_residue_sectorS (N D c z T E K q : Nat) (hD3 : 3 ≤ D) (hD1 : 1 ≤ D) (hA : 4^N = 1 + D*c) (hc : c = 1 + 3*z) (hE : E = 1 + 3*D*T) (hPow : E = 4^K) (hbad : GSTBadPairS (gstAffineMulCarryS 4 1 (z + 4^N*T) q) ((gstAffineMulCarryS (4^N) z T q + gstDigitS T q) % 3)) : let S` |
| 13500 | theorem | `gst_seeded_shared_information_equationS` | `theorem gst_seeded_shared_information_equationS (A B C C' z T q : Nat) (hcommute : B + A*(C + 4*T) = C' + 4*(z + A*T)) : gstAffineMulCarryS A B (C + 4*T) q + A * gstAffineMulCarryS 4 C T q = gstAffineMulCarryS 4 C' (z + A*T) q + 4 * gstAffineMulCarryS A z T q` |
| 13519 | theorem | `gst_phase01_shared_informationS` | `theorem gst_phase01_shared_informationS (A z T q : Nat) : gstAffineMulCarryS A (1 + 4*z) (4*T) q + A * gstAffineMulCarryS 4 0 T q = gstAffineMulCarryS 4 1 (z + A*T) q + 4 * gstAffineMulCarryS A z T q` |
| 13535 | theorem | `gst_phase12_shared_informationS` | `theorem gst_phase12_shared_informationS (N c z T q : Nat) (hc : c = 1 + 3*z) : let A` |
| 13557 | theorem | `gst_phase20_shared_informationS` | `theorem gst_phase20_shared_informationS (N c z T q : Nat) (hc : c = 1 + 3*z) : let A` |
| 13579 | theorem | `gst_phase_cycle_offsets_insideS` | `theorem gst_phase_cycle_offsets_insideS (N c z : Nat) (hN : 3 ≤ N) (hc : c = 1 + 3*z) : let A` |
| 13611 | theorem | `gst_seeded_bad_trace_suffixS` | `theorem gst_seeded_bad_trace_suffixS (D X q : Nat) (hbad : GSTSeededBadTraceS D X) : GSTSeededBadTraceS (gstAffineMulCarryS 4 D X q) (X / 3^q)` |
| 13623 | theorem | `gst_seeded_gate_localizesS` | `theorem gst_seeded_gate_localizesS (C Y q : Nat) (hgate : gstDigitS Y q = 2 ∧ (gstAffineMulCarryS 4 C Y q = 0 ∨ gstAffineMulCarryS 4 C Y q = 3)) : gstDigitS (Y / 3^q) 0 = 2 ∧ (gstAffineMulCarryS 4 (gstAffineMulCarryS 4 C Y q) (Y / 3^q) 0 = 0 ∨ gstAffineMulCarryS 4 (gstAffineMulCarryS 4 C Y q) (Y / 3^q) 0 = 3)` |
| 13648 | theorem | `gst_relative_affine_suffixS` | `theorem gst_relative_affine_suffixS (A Z Y q : Nat) : (Z + A*Y) / 3^q = gstAffineMulCarryS A Z Y q + A*(Y / 3^q)` |
| 13656 | theorem | `gst_shared_gate_localizationS` | `theorem gst_shared_gate_localizationS (A Z Y D C q : Nat) (hgate : gstDigitS Y q = 2 ∧ (gstAffineMulCarryS 4 C Y q = 0 ∨ gstAffineMulCarryS 4 C Y q = 3)) (hbad : GSTSeededBadTraceS D (Z + A*Y)) : let Yq` |
| 13686 | theorem | `gst_shared_information_horizontal_coordinateS` | `theorem gst_shared_information_horizontal_coordinateS (N D c z T q i : Nat) (hi : i ≤ N) (hD : 3 ≤ D) (hA : 4^N = 1 + D*c) (hc : c = 1 + 3*z) : let r` |
| 13719 | theorem | `gst_shared_information_left_endpointS` | `theorem gst_shared_information_left_endpointS (N D c z T q : Nat) (hD : 9 ≤ D) (hA : 4^N = 1 + D*c) (hc : c = 1 + 3*z) : gstStripCarryS (1 + 3*D*(T % 3^q)) (3*D*3^q) 0 = gstCarryS T q` |
| 13760 | theorem | `gst_shared_information_right_endpointS` | `theorem gst_shared_information_right_endpointS (N D c z T q : Nat) (hD : 3 ≤ D) (hA : 4^N = 1 + D*c) (hc : c = 1 + 3*z) : gstStripCarryS (1 + 3*D*(T % 3^q)) (3*D*3^q) N = gstAffineMulCarryS 4 1 (z + 4^N*T) q` |
| 13800 | def | `gstOutputDigitS` | `def gstOutputDigitS (C d : Nat) : Nat` |
| 13809 | theorem | `gst_shared_word_regenerates_exactS` | `theorem gst_shared_word_regenerates_exactS (A D Z r : Nat) : (D + 4*Z + 4*A*r) / 3 = gstStepCarryS D ((Z + A*r) % 3) + 4 * ((Z + A*r) / 3)` |
| 13835 | theorem | `gst_relative_parent_bad_regeneratesS` | `theorem gst_relative_parent_bad_regeneratesS (A D Z Y : Nat) (hbad : GSTSeededBadTraceS D (Z + A*Y)) : let r` |
| 13861 | theorem | `gst_localized_gate_forcing_stepS` | `theorem gst_localized_gate_forcing_stepS (A D Z C Y : Nat) (hgate : Y % 3 = 2 ∧ (C = 0 ∨ C = 3)) (hbad : GSTSeededBadTraceS D (Z + A*Y)) : let e` |
| 13896 | theorem | `gst_shared_high_regenerates_exactS` | `theorem gst_shared_high_regenerates_exactS (A W C r : Nat) : (W + A*C + 4*A*r) / 3 = (W + A*gstOutputDigitS C r) / 3 + A * gstStepCarryS C r` |
| 13921 | theorem | `gst_shared_high_remainder_ltS` | `theorem gst_shared_high_remainder_ltS (A W C r : Nat) (hA : 0 < A) (hW : W < A) : (W + A*gstOutputDigitS C r) / 3 < A` |
| 13944 | theorem | `gst_shared_two_endpoint_regeneratesS` | `theorem gst_shared_two_endpoint_regeneratesS (A D Z W C r : Nat) (hEq : D + 4*Z = W + A*C) : let e` |
| 13967 | theorem | `gst_coupled_bad_information_regeneratesS` | `theorem gst_coupled_bad_information_regeneratesS (A D Z W C Y : Nat) (hA : 0 < A) (hW : W < A) (hEq : D + 4*Z = W + A*C) (hbad : GSTSeededBadTraceS D (Z + A*Y)) : let r` |
| 13994 | theorem | `gst_child_gate_high_realisationS` | `theorem gst_child_gate_high_realisationS (C : Nat) (hC : C = 0 ∨ C = 3) : gstOutputDigitS C 2 = 2 ∧ (gstStepCarryS C 2 = 2 ∨ gstStepCarryS C 2 = 3)` |
| 14016 | def | `ternaryOriginDigitS` | `def ternaryOriginDigitS (n k : Nat) : Nat` |
| 14021 | def | `InfiniteTernarySupportS` | `def InfiniteTernarySupportS (n : Nat) : Prop` |
| 14026 | theorem | `three_pow_succ_gt_selfS` | `theorem three_pow_succ_gt_selfS (n : Nat) : n < 3^(n+1)` |
| 14037 | theorem | `ternary_origin_eventually_zeroS` | `theorem ternary_origin_eventually_zeroS (n k : Nat) (hk : n+1 ≤ k) : ternaryOriginDigitS n k = 0` |
| 14048 | theorem | `natural_not_infinite_ternary_supportS` | `theorem natural_not_infinite_ternary_supportS (n : Nat) : ¬ InfiniteTernarySupportS n` |
| 14056 | theorem | `finite_origin_contradictionS` | `theorem finite_origin_contradictionS (n : Nat) (hforce : ∀ K, ∃ k, K ≤ k ∧ ternaryOriginDigitS n k ≠ 0) : False` |
| 14068 | def | `GSTSeededHappyS` | `def GSTSeededHappyS (D X j : Nat) : Prop` |
| 14074 | theorem | `gst_exists_last_seeded_gate_belowS` | `theorem gst_exists_last_seeded_gate_belowS (D X N : Nat) (hex : ∃ j, j < N ∧ GSTSeededHappyS D X j) : ∃ q, q < N ∧ GSTSeededHappyS D X q ∧ ∀ r, q < r → r < N → ¬ GSTSeededHappyS D X r` |
| 14105 | theorem | `gst_digit_zero_above_self_ceilingS` | `theorem gst_digit_zero_above_self_ceilingS (X j : Nat) (hj : X + 1 ≤ j) : gstDigitS X j = 0` |
| 14117 | theorem | `gst_no_seeded_gate_above_self_ceilingS` | `theorem gst_no_seeded_gate_above_self_ceilingS (D X j : Nat) (hj : X + 1 ≤ j) : ¬ GSTSeededHappyS D X j` |
| 14127 | theorem | `gst_exists_global_last_seeded_gateS` | `theorem gst_exists_global_last_seeded_gateS (D X : Nat) (hex : ∃ j, GSTSeededHappyS D X j) : ∃ q, GSTSeededHappyS D X q ∧ ∀ r, q < r → ¬ GSTSeededHappyS D X r` |
| 14149 | theorem | `gst_suffix_after_last_gate_is_badS` | `theorem gst_suffix_after_last_gate_is_badS (D X q : Nat) (hq : GSTSeededHappyS D X q) (hlast : ∀ r, q < r → ¬ GSTSeededHappyS D X r) : let Dq` |
| 14191 | theorem | `gst_canonical_two_boundary_trapS` | `theorem gst_canonical_two_boundary_trapS (A z T : Nat) (hA : 0 < A) (hz1 : 1 + 4*z < A) (hparent : GSTSeededBadTraceS 1 (z + A*T)) (hchild : ∃ j, GSTSeededHappyS 0 T j) : ∃ q, let D` |
| 14266 | def | `gstBinaryBridgeOutputS` | `def gstBinaryBridgeOutputS (a d : Nat) : Nat` |
| 14270 | def | `gstBinaryBridgeNextCarryS` | `def gstBinaryBridgeNextCarryS (a d : Nat) : Nat` |
| 14274 | def | `gstBinaryBridgeMassS` | `def gstBinaryBridgeMassS (a d : Nat) : Nat` |
| 14278 | def | `gstBinaryBridgeEventS` | `def gstBinaryBridgeEventS (a d : Nat) : Nat` |
| 14282 | theorem | `gst_binary_bridge_exactS` | `theorem gst_binary_bridge_exactS (a d : Nat) : gstBinaryBridgeMassS a d = gstBinaryBridgeOutputS a d + 3 * gstBinaryBridgeNextCarryS a d` |
| 14297 | theorem | `gst_binary_bridge_event_seven_balanceS` | `theorem gst_binary_bridge_event_seven_balanceS (a d : Nat) : gstBinaryBridgeEventS a d + 9 * gstBinaryBridgeNextCarryS a d = 7*d + 3*a` |
| 14309 | theorem | `gst_binary_bridge_event_six_valuesS` | `theorem gst_binary_bridge_event_six_valuesS (a d : Nat) (ha : a < 2) (hd : d < 3) : gstBinaryBridgeEventS a d = 0 ∨ gstBinaryBridgeEventS a d = 1 ∨ gstBinaryBridgeEventS a d = 3 ∨ gstBinaryBridgeEventS a d = 5 ∨ gstBinaryBridgeEventS a d = 7 ∨ gstBinaryBridgeEventS a d = 8` |
| 14326 | theorem | `gst_binary_bridge_event_ne_sixS` | `theorem gst_binary_bridge_event_ne_sixS (a d : Nat) (ha : a < 2) (hd : d < 3) : gstBinaryBridgeEventS a d ≠ 6` |
| 14333 | theorem | `gst_binary_bridge_create_iff_event7S` | `theorem gst_binary_bridge_create_iff_event7S (a d : Nat) (ha : a < 2) (hd : d < 3) : (d ≠ 2 ∧ gstBinaryBridgeOutputS a d = 2) ↔ gstBinaryBridgeEventS a d = 7` |
| 14345 | theorem | `gst_binary_bridge_destroy_iff_event5S` | `theorem gst_binary_bridge_destroy_iff_event5S (a d : Nat) (ha : a < 2) (hd : d < 3) : (d = 2 ∧ gstBinaryBridgeOutputS a d ≠ 2) ↔ gstBinaryBridgeEventS a d = 5` |
| 14357 | theorem | `gst_binary_bridge_survive_iff_event8S` | `theorem gst_binary_bridge_survive_iff_event8S (a d : Nat) (ha : a < 2) (hd : d < 3) : (d = 2 ∧ gstBinaryBridgeOutputS a d = 2) ↔ gstBinaryBridgeEventS a d = 8` |
| 14369 | theorem | `gst_binary_bridge_phase1_hidden_pairS` | `theorem gst_binary_bridge_phase1_hidden_pairS : gstBinaryBridgeEventS 0 1 = 7 ∧ gstBinaryBridgeEventS 0 2 = 5` |
| 14375 | theorem | `gst_binary_bridge_null_survive_pairS` | `theorem gst_binary_bridge_null_survive_pairS : gstBinaryBridgeEventS 0 2 = 5 ∧ gstBinaryBridgeEventS 0 1 = 7` |
| 14381 | theorem | `gst_binary_bridge_plus_survive_pairS` | `theorem gst_binary_bridge_plus_survive_pairS : gstBinaryBridgeEventS 1 2 = 8 ∧ gstBinaryBridgeEventS 1 2 = 8` |
| 14388 | def | `gstBinaryBlockOutputS` | `def gstBinaryBlockOutputS (B C d : Nat) : Nat` |
| 14391 | def | `gstBinaryBlockNextCarryS` | `def gstBinaryBlockNextCarryS (B C d : Nat) : Nat` |
| 14394 | def | `gstBinaryBlockEventS` | `def gstBinaryBlockEventS (B C d : Nat) : Nat` |
| 14399 | theorem | `gst_binary_block_event_balanceS` | `theorem gst_binary_block_event_balanceS (B C d : Nat) : gstBinaryBlockEventS B C d + 9 * gstBinaryBlockNextCarryS B C d = (1 + 3*B)*d + 3*C` |
| 14415 | theorem | `gst_self_lt_three_powS` | `theorem gst_self_lt_three_powS : ∀ N : Nat, 1 ≤ N → N < 3^N \| 0, hN => by omega \| N+1, hN => by by_cases h0 : N = 0 · subst N decide · have ih : N < 3^N` |
| 14428 | theorem | `gst_navigation_self_horizon_zeroS` | `theorem gst_navigation_self_horizon_zeroS (N : Nat) (hN : 1 ≤ N) : N / 3^N = 0` |
| 14435 | theorem | `gst_navigation_self_digit_zeroS` | `theorem gst_navigation_self_digit_zeroS (N : Nat) (hN : 1 ≤ N) : gstDigitS N N = 0` |
| 14444 | theorem | `gst_omega_transfer_at_navigation_horizon_zeroS` | `theorem gst_omega_transfer_at_navigation_horizon_zeroS (t N : Nat) (hN : 1 ≤ N) : gstOmegaPressureTransferS t N N = 0` |
| 14464 | def | `gstSixUniversePrefixS` | `def gstSixUniversePrefixS (i : Nat) : Nat` |
| 14468 | theorem | `gst_six_universe_prefix_succS` | `theorem gst_six_universe_prefix_succS (i : Nat) : gstSixUniversePrefixS (i+1) = gstSixUniversePrefixS i + 6^(i+1)` |
| 14476 | theorem | `gst_six_universe_prefix_closedS` | `theorem gst_six_universe_prefix_closedS (i : Nat) : 5 * gstSixUniversePrefixS i = 6^(i+1) - 1` |
| 14488 | theorem | `gst_six_universe_prefix_oneS` | `theorem gst_six_universe_prefix_oneS : gstSixUniversePrefixS 1 = 7` |
| 14493 | theorem | `gst_six_square_boundary_factorS` | `theorem gst_six_square_boundary_factorS : 6^2 - 1 = 5 * 7` |
| 14498 | theorem | `gst_event_factor_thirteen_from_six_sevenS` | `theorem gst_event_factor_thirteen_from_six_sevenS : 13 = 6 + gstSixUniversePrefixS 1` |
| 14504 | theorem | `gst_handwritten_kernel_normalizes_at_thirteenS` | `theorem gst_handwritten_kernel_normalizes_at_thirteenS : 7 / (13 - 6) = 1` |
| 14509 | theorem | `gst_first_binary_quotient_factorizationS` | `theorem gst_first_binary_quotient_factorizationS : 455 = 5 * 7 * 13` |
| 14534 | def | `gstMicroRotate6S` | `def gstMicroRotate6S (m : Nat) : Nat` |
| 14536 | def | `gstHandwrittenKernelDenomS` | `def gstHandwrittenKernelDenomS (m : Nat) : Nat` |
| 14539 | theorem | `gst_micro_rotate6_tableS` | `theorem gst_micro_rotate6_tableS : gstMicroRotate6S 0 = 0 ∧ gstMicroRotate6S 1 = 2 ∧ gstMicroRotate6S 2 = 4 ∧ gstMicroRotate6S 4 = 3 ∧ gstMicroRotate6S 3 = 1 ∧ gstMicroRotate6S 5 = 5` |
| 14549 | theorem | `gst_micro_rotate6_fixed_iffS` | `theorem gst_micro_rotate6_fixed_iffS (m : Nat) (hm : m < 6) : gstMicroRotate6S m = m ↔ m = 0 ∨ m = 5` |
| 14557 | theorem | `gst_micro_rotate6_nonzero_fixedS` | `theorem gst_micro_rotate6_nonzero_fixedS (m : Nat) (hm : m < 6) (hm0 : m ≠ 0) (hfix : gstMicroRotate6S m = m) : m = 5` |
| 14566 | theorem | `gst_micro_rotate6_four_cycleS` | `theorem gst_micro_rotate6_four_cycleS : gstMicroRotate6S (gstMicroRotate6S (gstMicroRotate6S (gstMicroRotate6S 1))) = 1` |
| 14572 | theorem | `gst_handwritten_kernel_active_denomsS` | `theorem gst_handwritten_kernel_active_denomsS : gstHandwrittenKernelDenomS 2 = 4 ∧ gstHandwrittenKernelDenomS 4 = 2 ∧ gstHandwrittenKernelDenomS 5 = 1` |
| 14579 | theorem | `gst_handwritten_kernel_create_destroy_doubleS` | `theorem gst_handwritten_kernel_create_destroy_doubleS : gstHandwrittenKernelDenomS 2 = 2 * gstHandwrittenKernelDenomS 4` |
| 14585 | theorem | `gst_handwritten_kernel_destroy_create_halfS` | `theorem gst_handwritten_kernel_destroy_create_halfS : 2 * gstHandwrittenKernelDenomS 4 = gstHandwrittenKernelDenomS 2` |
| 14591 | theorem | `gst_handwritten_kernel_survive_fixedS` | `theorem gst_handwritten_kernel_survive_fixedS : gstMicroRotate6S 5 = 5 ∧ gstHandwrittenKernelDenomS 5 = 1` |
| 14600 | theorem | `gst_handwritten_kernel_cycle_telescopesS` | `theorem gst_handwritten_kernel_cycle_telescopesS : gstHandwrittenKernelDenomS 1 * gstHandwrittenKernelDenomS 2 * gstHandwrittenKernelDenomS 4 * gstHandwrittenKernelDenomS 3 = gstHandwrittenKernelDenomS 2 * gstHandwrittenKernelDenomS 4 * gstHandwrittenKernelDenomS 3 * gstHandwrittenKernelDenomS 1` |
| 14612 | def | `gstMicroHighBitS` | `def gstMicroHighBitS (C : Nat) : Nat` |
| 14613 | def | `gstMicroLowBitS` | `def gstMicroLowBitS (C : Nat) : Nat` |
| 14616 | def | `gstFirstMicroMassS` | `def gstFirstMicroMassS (C d : Nat) : Nat` |
| 14619 | def | `gstFirstMicroOutputS` | `def gstFirstMicroOutputS (C d : Nat) : Nat` |
| 14622 | def | `gstSecondMicroMassS` | `def gstSecondMicroMassS (C d : Nat) : Nat` |
| 14626 | theorem | `gst_micro_big2_orientation_tableS` | `theorem gst_micro_big2_orientation_tableS : (gstFirstMicroMassS 0 1, gstSecondMicroMassS 0 1) = (2,4) ∧ (gstFirstMicroMassS 0 2, gstSecondMicroMassS 0 2) = (4,2) ∧ (gstFirstMicroMassS 3 2, gstSecondMicroMassS 3 2) = (5,5)` |
| 14634 | theorem | `gst_phase_one_micro_kernel_factor_twoS` | `theorem gst_phase_one_micro_kernel_factor_twoS : gstHandwrittenKernelDenomS (gstFirstMicroMassS 0 1) = 2 * gstHandwrittenKernelDenomS (gstSecondMicroMassS 0 1)` |
| 14640 | theorem | `gst_phase_two_micro_kernel_factor_halfS` | `theorem gst_phase_two_micro_kernel_factor_halfS : 2 * gstHandwrittenKernelDenomS (gstFirstMicroMassS 0 2) = gstHandwrittenKernelDenomS (gstSecondMicroMassS 0 2)` |
| 14646 | theorem | `gst_plus_survive_micro_kernel_fixedS` | `theorem gst_plus_survive_micro_kernel_fixedS : gstFirstMicroMassS 3 2 = 5 ∧ gstSecondMicroMassS 3 2 = 5` |
| 14665 | def | `gstPhysicalMicroPairS` | `def gstPhysicalMicroPairS (R p : Nat) : Nat × Nat` |
| 14671 | theorem | `gst_carryS_lt_four_allS` | `theorem gst_carryS_lt_four_allS (R p : Nat) : gstCarryS R p < 4` |
| 14678 | theorem | `gst_digitS_lt_three_allS` | `theorem gst_digitS_lt_three_allS (R p : Nat) : gstDigitS R p < 3` |
| 14689 | theorem | `gst_micro_pair_happy_iffS` | `theorem gst_micro_pair_happy_iffS (C d : Nat) (hC : C < 4) (hd : d < 3) : (d = 2 ∧ (C = 0 ∨ C = 3)) ↔ ((gstFirstMicroMassS C d = 4 ∧ gstSecondMicroMassS C d = 2) ∨ (gstFirstMicroMassS C d = 5 ∧ gstSecondMicroMassS C d = 5))` |
| 14703 | theorem | `gst_physical_micro_pair_happy_iffS` | `theorem gst_physical_micro_pair_happy_iffS (R p : Nat) : (gstDigitS R p = 2 ∧ (gstCarryS R p = 0 ∨ gstCarryS R p = 3)) ↔ (gstPhysicalMicroPairS R p = (4,2) ∨ gstPhysicalMicroPairS R p = (5,5))` |
| 14717 | theorem | `gst_physical_bad_forbids_happy_micro_pairsS` | `theorem gst_physical_bad_forbids_happy_micro_pairsS (R p : Nat) (hbad : GSTBadPairS (gstCarryS R p) (gstDigitS R p)) : gstPhysicalMicroPairS R p ≠ (4,2) ∧ gstPhysicalMicroPairS R p ≠ (5,5)` |
| 14764 | theorem | `gst_big1_clear_nonzero_bridge_forces_surviveS` | `theorem gst_big1_clear_nonzero_bridge_forces_surviveS (a d : Nat) (ha : a < 2) (hd : d < 3) (hd0 : d ≠ 0) (hd1 : d ≠ 1) (hout1 : gstBinaryBridgeOutputS a d ≠ 1) : a = 1 ∧ d = 2 ∧ gstBinaryBridgeOutputS a d = 2 ∧ gstBinaryBridgeMassS a d = 5 ∧ gstBinaryBridgeEventS a d = 8` |
| 14780 | def | `GSTBig1ClearBridgePathS` | `def GSTBig1ClearBridgePathS (a d : Nat → Nat) (K : Nat) : Prop` |
| 14789 | theorem | `gst_big1_clear_path_nonzero_forces_all_big2S` | `theorem gst_big1_clear_path_nonzero_forces_all_big2S (a d : Nat → Nat) (K : Nat) (hpath : GSTBig1ClearBridgePathS a d K) (h0 : d 0 ≠ 0) : ∀ j, j ≤ K → d j = 2` |
| 14816 | theorem | `gst_big1_clear_path_edges_are_surviveS` | `theorem gst_big1_clear_path_edges_are_surviveS (a d : Nat → Nat) (K : Nat) (hpath : GSTBig1ClearBridgePathS a d K) (h0 : d 0 ≠ 0) : ∀ j, j < K → a j = 1 ∧ d j = 2 ∧ gstBinaryBridgeOutputS (a j) (d j) = 2 ∧ gstBinaryBridgeMassS (a j) (d j) = 5 ∧ gstBinaryBridgeEventS (a j) (d j) = 8` |
| 14838 | def | `gstBig1ProjectedPathCodeS` | `def gstBig1ProjectedPathCodeS (a d : Nat → Nat) (K : Nat) : Nat` |
| 14845 | theorem | `gst_big1_projected_path_code_eq_six_pow_sub_oneS` | `theorem gst_big1_projected_path_code_eq_six_pow_sub_oneS (a d : Nat → Nat) (K : Nat) (hpath : GSTBig1ClearBridgePathS a d K) (h0 : d 0 ≠ 0) : gstBig1ProjectedPathCodeS a d K = 6^K - 1` |
| 14875 | def | `gstSecondMicroOutputS` | `def gstSecondMicroOutputS (C d : Nat) : Nat` |
| 14881 | theorem | `gst_two_layer_big2_information_path_tableS` | `theorem gst_two_layer_big2_information_path_tableS : gstFirstMicroOutputS 0 1 = 2 ∧ gstSecondMicroOutputS 0 1 = 1 ∧ gstFirstMicroOutputS 0 2 = 1 ∧ gstSecondMicroOutputS 0 2 = 2 ∧ gstFirstMicroOutputS 3 2 = 2 ∧ gstSecondMicroOutputS 3 2 = 2` |
| 14890 | theorem | `gst_big1_projector_two_layer_forces_plus_surviveS` | `theorem gst_big1_projector_two_layer_forces_plus_surviveS (C d : Nat) (hC : C < 4) (hd : d < 3) (hd0 : d ≠ 0) (hd1 : d ≠ 1) (hmid1 : gstFirstMicroOutputS C d ≠ 1) (hout1 : gstSecondMicroOutputS C d ≠ 1) : C = 3 ∧ d = 2 ∧ gstFirstMicroOutputS C d = 2 ∧ gstSecondMicroOutputS C d = 2 ∧ gstFirstMicroMassS C d = 5 ∧ gstSecondMicroMassS C d = 5` |
| 14911 | theorem | `gst_big1_projector_two_layer_is_physical_gst_plus_gateS` | `theorem gst_big1_projector_two_layer_is_physical_gst_plus_gateS (C d : Nat) (hC : C < 4) (hd : d < 3) (hd0 : d ≠ 0) (hd1 : d ≠ 1) (hmid1 : gstFirstMicroOutputS C d ≠ 1) (hout1 : gstSecondMicroOutputS C d ≠ 1) : (d = 2 ∧ (C = 0 ∨ C = 3)) ∧ (gstFirstMicroMassS C d = 5 ∧ gstSecondMicroMassS C d = 5)` |
| 14925 | theorem | `gst_big1_projector_two_layer_chord_35S` | `theorem gst_big1_projector_two_layer_chord_35S (C d : Nat) (hC : C < 4) (hd : d < 3) (hd0 : d ≠ 0) (hd1 : d ≠ 1) (hmid1 : gstFirstMicroOutputS C d ≠ 1) (hout1 : gstSecondMicroOutputS C d ≠ 1) : gstFirstMicroMassS C d + 6 * gstSecondMicroMassS C d = 35` |
| 14938 | theorem | `gst_aligned_36_max_mass_is_same_chord_35S` | `theorem gst_aligned_36_max_mass_is_same_chord_35S : 3 + 4*8 = 35 ∧ 8 = 2 + 3*2 ∧ 35 = 6^2 - 1` |
| 14944 | def | `gstWorldProjectionCoefficientS` | `def gstWorldProjectionCoefficientS (K : Nat) : Nat` |
| 14946 | theorem | `gst_big1_projected_path_equals_world_projection_coefficientS` | `theorem gst_big1_projected_path_equals_world_projection_coefficientS (a d : Nat → Nat) (K : Nat) (hpath : GSTBig1ClearBridgePathS a d K) (h0 : d 0 ≠ 0) : gstBig1ProjectedPathCodeS a d K = gstWorldProjectionCoefficientS (6^K)` |
| 14990 | def | `GSTPhysicalTwoDigitBig1ClearS` | `def GSTPhysicalTwoDigitBig1ClearS (R p : Nat) : Prop` |
| 14998 | theorem | `gst_second_micro_output_eq_x4_outputS` | `theorem gst_second_micro_output_eq_x4_outputS (C d : Nat) (hC : C < 4) (hd : d < 3) : gstSecondMicroOutputS C d = gstOutputDigitS C d` |
| 15017 | theorem | `gst_physical_two_digit_chord_forces_gst_plusS` | `theorem gst_physical_two_digit_chord_forces_gst_plusS (R p : Nat) (hd2 : gstDigitS R p = 2) (hI : GSTPhysicalTwoDigitBig1ClearS R p) : gstCarryS R p = 3 ∧ gstPhysicalMicroPairS R p = (5, 5) ∧ gstOutputDigitS (gstCarryS R p) (gstDigitS R p) = 2 ∧ gstFirstMicroMassS (gstCarryS R p) (gstDigitS R p) + 6 * gstSecondMicroMassS (gstCarryS R p) (gstDigitS R p) = 35` |
| 15042 | theorem | `gst_physical_two_digit_chord_event_88S` | `theorem gst_physical_two_digit_chord_event_88S (R p : Nat) (hd2 : gstDigitS R p = 2) (hI : GSTPhysicalTwoDigitBig1ClearS R p) : gstBinaryBridgeEventS (gstMicroHighBitS (gstCarryS R p)) (gstDigitS R p) = 8 ∧ gstBinaryBridgeEventS (gstMicroLowBitS (gstCarryS R p)) (gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p)) = 8` |
| 15057 | theorem | `gst_physical_two_digit_chord_35S` | `theorem gst_physical_two_digit_chord_35S (R p : Nat) (hd2 : gstDigitS R p = 2) (hI : GSTPhysicalTwoDigitBig1ClearS R p) : gstFirstMicroMassS (gstCarryS R p) (gstDigitS R p) + 6 * gstSecondMicroMassS (gstCarryS R p) (gstDigitS R p) = 6^2 - 1` |
| 15074 | theorem | `gst_happy_big2_two_digit_clear_iff_plusS` | `theorem gst_happy_big2_two_digit_clear_iff_plusS (R p : Nat) (hd2 : gstDigitS R p = 2) (hhappy : gstCarryS R p = 0 ∨ gstCarryS R p = 3) : GSTPhysicalTwoDigitBig1ClearS R p ↔ gstCarryS R p = 3` |
| 15090 | theorem | `gst_happy_big2_two_digit_not_clear_is_nullS` | `theorem gst_happy_big2_two_digit_not_clear_is_nullS (R p : Nat) (hd2 : gstDigitS R p = 2) (hhappy : gstCarryS R p = 0 ∨ gstCarryS R p = 3) (hnot : ¬ GSTPhysicalTwoDigitBig1ClearS R p) : gstCarryS R p = 0 ∧ gstPhysicalMicroPairS R p = (4, 2) ∧ gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p) = 1 ∧ gstBinaryBridgeEventS (gstMicroHighBitS (gstCarryS R p)) (gstDigitS R p) = 5 ∧ gstBinaryBridgeEventS (gstMicroLowBitS (gstCarryS R p)) (gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p)) = 7 ∧` |
| 15122 | theorem | `gst_happy_big2_right_chord_dichotomyS` | `theorem gst_happy_big2_right_chord_dichotomyS (R p : Nat) (hd2 : gstDigitS R p = 2) (hhappy : gstCarryS R p = 0 ∨ gstCarryS R p = 3) : (GSTPhysicalTwoDigitBig1ClearS R p ∧ gstCarryS R p = 3 ∧ gstPhysicalMicroPairS R p = (5, 5) ∧ gstBinaryBridgeEventS (gstMicroHighBitS (gstCarryS R p)) (gstDigitS R p) = 8 ∧ gstBinaryBridgeEventS (gstMicroLowBitS (gstCarryS R p)) (gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p)) = 8 ∧ gstFirstMicroMassS (gstCarryS R p) (gstDigitS R p) +` |
| 15183 | theorem | `gst_seed_zero_affine_carry_eq_physicalS` | `theorem gst_seed_zero_affine_carry_eq_physicalS (T p : Nat) : gstAffineMulCarryS 4 0 T p = gstCarryS T p` |
| 15189 | theorem | `gst_seed_zero_happy_is_physical_big2S` | `theorem gst_seed_zero_happy_is_physical_big2S (T p : Nat) (hgate : GSTSeededHappyS 0 T p) : gstDigitS T p = 2 ∧ (gstCarryS T p = 0 ∨ gstCarryS T p = 3)` |
| 15197 | theorem | `gst_happy_big2_next_carry_two_or_threeS` | `theorem gst_happy_big2_next_carry_two_or_threeS (T p : Nat) (hgate : GSTSeededHappyS 0 T p) : gstCarryS T (p+1) = 2 ∨ gstCarryS T (p+1) = 3` |
| 15223 | theorem | `gst_last_child_gate_right_chordS` | `theorem gst_last_child_gate_right_chordS (T q : Nat) (hgate : GSTSeededHappyS 0 T q) : (GSTPhysicalTwoDigitBig1ClearS T q ∧ gstCarryS T q = 3 ∧ gstCarryS T (q+1) = 3 ∧ gstPhysicalMicroPairS T q = (5, 5) ∧ gstBinaryBridgeEventS (gstMicroHighBitS (gstCarryS T q)) (gstDigitS T q) = 8 ∧ gstBinaryBridgeEventS (gstMicroLowBitS (gstCarryS T q)) (gstFirstMicroOutputS (gstCarryS T q) (gstDigitS T q)) = 8 ∧ gstFirstMicroMassS (gstCarryS T q) (gstDigitS T q) +` |
| 15274 | theorem | `gst_last_child_gate_next_seed_iff_clearS` | `theorem gst_last_child_gate_next_seed_iff_clearS (T q : Nat) (hgate : GSTSeededHappyS 0 T q) : (gstCarryS T (q+1) = 3 ↔ GSTPhysicalTwoDigitBig1ClearS T q) ∧ (gstCarryS T (q+1) = 2 ↔ ¬ GSTPhysicalTwoDigitBig1ClearS T q)` |
| 15323 | def | `GSTCanonicalPhysicalCrossingS` | `def GSTCanonicalPhysicalCrossingS (D T H E0 E1 : Nat) : Prop` |
| 15330 | def | `GSTCanonicalTwoBoundaryTrapS` | `def GSTCanonicalTwoBoundaryTrapS (A z T : Nat) : Prop` |
| 15345 | theorem | `gst_canonical_phase0_energy_shape_surgeryS` | `theorem gst_canonical_phase0_energy_shape_surgeryS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (s n : Nat) (hs : 1 ≤ s) : 4^(3^(s+1)*n) = 1 + 3 * 3^(s+1) * Q (s+1) n` |
| 15359 | theorem | `gst_canonical_phase1_energy_shape_surgeryS` | `theorem gst_canonical_phase1_energy_shape_surgeryS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (s n c z : Nat) (hs : 1 ≤ s) (hA : 4^(3^s) = 1 + 3^(s+1)*c) (hc : c = 1 + 3*z) : 4^(3^s) * 4^(3^(s+1)*n) = 1 + 3^(s+1) + 3 * 3^(s+1) * (z + 4^(3^s) * Q (s+1) n)` |
| 15378 | theorem | `gst_canonical_crossing_failure_traps_surgeryS` | `theorem gst_canonical_crossing_failure_traps_surgeryS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (s n c z : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n) (hA : 4^(3^s) = 1 + 3^(s+1)*c) (hc : c = 1 + 3*z) (hphase0 : ∃ q, GSTDoubleJumpS (3*3^(s+1)) (4^(3^(s+1)*n)) q) (hphase1 : ∀ q, ¬ GSTDoubleJumpS (3*3^(s+1))` |
| 15459 | axiom | `for` | `axiom for the GST wave. -/ def GSTCanonicalPhysicalTrapS (Q : Nat → Nat → Nat) (s n c z : Nat) : Prop` |
| 15460 | def | `GSTCanonicalPhysicalTrapS` | `def GSTCanonicalPhysicalTrapS (Q : Nat → Nat → Nat) (s n c z : Nat) : Prop` |
| 15484 | theorem | `gst_canonical_trap_is_physical_surgeryS` | `theorem gst_canonical_trap_is_physical_surgeryS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (s n c z : Nat) (hs : 1 ≤ s) (hA : 4^(3^s) = 1 + 3^(s+1)*c) (hc : c = 1 + 3*z) (htrap : GSTCanonicalTwoBoundaryTrapS (4^(3^s)) z (Q (s+1) n)) : GSTCanonicalPhysicalTrapS Q s n c z` |
| 15565 | def | `GSTCanonicalLocalRightChordS` | `def GSTCanonicalLocalRightChordS (T q : Nat) : Prop` |
| 15592 | def | `GSTCanonicalCrossingFailureCertificateS` | `def GSTCanonicalCrossingFailureCertificateS (Q : Nat → Nat → Nat) (s n c z : Nat) : Prop` |
| 15605 | theorem | `gst_canonical_crossing_failure_certificate_surgeryS` | `theorem gst_canonical_crossing_failure_certificate_surgeryS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (s n c z : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n) (hA : 4^(3^s) = 1 + 3^(s+1)*c) (hc : c = 1 + 3*z) (hphase0 : ∃ q, GSTDoubleJumpS (3*3^(s+1)) (4^(3^(s+1)*n)) q) (hphase1 : ∀ q, ¬ GSTDoubleJumpS (3*3^(s+1))` |
| 15696 | theorem | `gst_prefixed_one_digit_shiftS` | `theorem gst_prefixed_one_digit_shiftS (z j : Nat) : gstDigitS (1 + 3*z) (j+1) = gstDigitS z j` |
| 15705 | theorem | `gst_prefixed_one_carry_shiftS` | `theorem gst_prefixed_one_carry_shiftS (z j : Nat) : gstCarryS (1 + 3*z) (j+1) = gstAffineMulCarryS 4 1 z j` |
| 15715 | theorem | `gst_prefixed_one_happy_iff_seed_oneS` | `theorem gst_prefixed_one_happy_iff_seed_oneS (z j : Nat) : (gstDigitS (1 + 3*z) (j+1) = 2 ∧ (gstCarryS (1 + 3*z) (j+1) = 0 ∨ gstCarryS (1 + 3*z) (j+1) = 3)) ↔ (gstDigitS z j = 2 ∧ (gstAffineMulCarryS 4 1 z j = 0 ∨ gstAffineMulCarryS 4 1 z j = 3))` |
| 15727 | theorem | `gst_prefixed_one_not_happy_zeroS` | `theorem gst_prefixed_one_not_happy_zeroS (z : Nat) : ¬ (gstDigitS (1 + 3*z) 0 = 2 ∧ (gstCarryS (1 + 3*z) 0 = 0 ∨ gstCarryS (1 + 3*z) 0 = 3))` |
| 15741 | theorem | `gst_terminal_seed_one_gate_of_prefixed_oneS` | `theorem gst_terminal_seed_one_gate_of_prefixed_oneS (z p : Nat) (hgate : gstDigitS (1 + 3*z) p = 2 ∧ (gstCarryS (1 + 3*z) p = 0 ∨ gstCarryS (1 + 3*z) p = 3)) : ∃ j, gstDigitS z j = 2 ∧ (gstAffineMulCarryS 4 1 z j = 0 ∨ gstAffineMulCarryS 4 1 z j = 3)` |
| 15792 | theorem | `gst_prefix_one_residual_origin_trit_exactS` | `theorem gst_prefix_one_residual_origin_trit_exactS (n q : Nat) : ((1 + 3*n) / 3^(q+1)) % 3 = gstDigitS n q` |
| 15801 | theorem | `gst_prefix_one_bad_forbids_origin_trit_shift_at_cutS` | `theorem gst_prefix_one_bad_forbids_origin_trit_shift_at_cutS (s n q : Nat) (hs : 1 ≤ s) (hbad : GSTSeededBadTraceS 1 (GSTHardPrefixOneTailS gstNavigationConstant gstCanonicalPrefixOffsetS s n)) (hcarry : gstCarryS (gstNavigationConstant s ((1 + 3*n) % 3^(q+1))) (q+1) = 0 ∨ gstCarryS (gstNavigationConstant s ((1 + 3*n) % 3^(q+1))) (q+1) = 3) : (gstDigitS (gstNavigationConstant s ((1 + 3*n) % 3^(q+1))) (q+1) + gstDigitS n q) % 3 ≠ 2` |
| 15901 | theorem | `gst_prefix_one_bad_good_big2_prefix_forces_origin_nonzeroS` | `theorem gst_prefix_one_bad_good_big2_prefix_forces_origin_nonzeroS (s n q : Nat) (hs : 1 ≤ s) (hbad : GSTSeededBadTraceS 1 (GSTHardPrefixOneTailS gstNavigationConstant gstCanonicalPrefixOffsetS s n)) (hcarry : gstCarryS (gstNavigationConstant s ((1 + 3*n) % 3^(q+1))) (q+1) = 0 ∨ gstCarryS (gstNavigationConstant s ((1 + 3*n) % 3^(q+1))) (q+1) = 3) (hprefixBig2 : gstDigitS (gstNavigationConstant s ((1 + 3*n) % 3^(q+1))) (q+1) = 2) :` |
| 15941 | def | `GSTCanonicalResidualInfiniteSupportBridgeS` | `def GSTCanonicalResidualInfiniteSupportBridgeS : Prop` |
| 15952 | theorem | `gst_residual_prefix_one_no_bad_of_infinite_support_bridgeS` | `theorem gst_residual_prefix_one_no_bad_of_infinite_support_bridgeS (hbridge : GSTCanonicalResidualInfiniteSupportBridgeS) (s n : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n) (hn3 : n % 3 ≠ 0) (hchild : GSTNavigationWitness (gstNavigationConstant (s+1) n)) : ¬ GSTOmegaInfiniteBadTrace s 1 n` |
| 15965 | theorem | `gst_residual_prefix_one_u_bad_contradiction_of_bridgeS` | `theorem gst_residual_prefix_one_u_bad_contradiction_of_bridgeS (hbridge : GSTCanonicalResidualInfiniteSupportBridgeS) (s n : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n) (hn3 : n % 3 ≠ 0) (hchild : GSTNavigationWitness (gstNavigationConstant (s+1) n)) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : False` |
| 16005 | def | `GSTScopedTwoDigitBig1ClearS` | `def GSTScopedTwoDigitBig1ClearS (C d : Nat) : Prop` |
| 16012 | theorem | `gst_scoped_two_digit_happy_gate_right_chordS` | `theorem gst_scoped_two_digit_happy_gate_right_chordS (C d : Nat) (hC : C < 4) (hd : d < 3) (hhappy : d = 2 ∧ (C = 0 ∨ C = 3)) (hclear : GSTScopedTwoDigitBig1ClearS C d) : C = 3 ∧ d = 2 ∧ gstFirstMicroOutputS C d = 2 ∧ gstSecondMicroOutputS C d = 2 ∧ gstFirstMicroMassS C d = 5 ∧ gstSecondMicroMassS C d = 5 ∧ gstFirstMicroMassS C d + 6 * gstSecondMicroMassS C d = 35 ∧ gstHandwrittenUJumpS C d = -6` |
| 16037 | theorem | `gst_scoped_right_chord_is_36_state_35S` | `theorem gst_scoped_right_chord_is_36_state_35S (C d : Nat) (hC : C < 4) (hd : d < 3) (hhappy : d = 2 ∧ (C = 0 ∨ C = 3)) (hclear : GSTScopedTwoDigitBig1ClearS C d) : C + 4 * (2 + 3*2) = 35 ∧ 2 + 3*2 = 8 ∧ 35 = 6^2 - 1` |
| 16053 | theorem | `gst_scoped_child_gate_forces_plus_and_postseed_threeS` | `theorem gst_scoped_child_gate_forces_plus_and_postseed_threeS (T q : Nat) (hgate : GSTSeededHappyS 0 T q) (hclear : GSTScopedTwoDigitBig1ClearS (gstAffineMulCarryS 4 0 T q) (gstDigitS T q)) : gstAffineMulCarryS 4 0 T q = 3 ∧ gstAffineMulCarryS 4 0 T (q+1) = 3 ∧ gstFirstMicroMassS (gstAffineMulCarryS 4 0 T q) (gstDigitS T q) + 6 * gstSecondMicroMassS (gstAffineMulCarryS 4 0 T q) (gstDigitS T q) = 35` |
| 16079 | theorem | `gst_scoped_child_gate_right_chord_high_quarterS` | `theorem gst_scoped_child_gate_right_chord_high_quarterS (A z T q : Nat) (hA : 0 < A) (hz1 : 1 + 4*z < A) (hgate : GSTSeededHappyS 0 T q) (hclear : GSTScopedTwoDigitBig1ClearS (gstAffineMulCarryS 4 0 T q) (gstDigitS T q)) : let S` |
| 16108 | theorem | `gst_scoped_last_gate_two_boundary_plus_trapS` | `theorem gst_scoped_last_gate_two_boundary_plus_trapS (A z T q : Nat) (hA : 0 < A) (hz1 : 1 + 4*z < A) (hparent : GSTSeededBadTraceS 1 (z + A*T)) (hq : GSTSeededHappyS 0 T q) (hlast : ∀ r, q < r → ¬ GSTSeededHappyS 0 T r) (hclear : GSTScopedTwoDigitBig1ClearS (gstAffineMulCarryS 4 0 T q) (gstDigitS T q)) : let D` |
| 16192 | def | `GSTLocalTwoDigitRightChordS` | `def GSTLocalTwoDigitRightChordS (T q : Nat) : Prop` |
| 16219 | theorem | `gst_local_two_digit_right_chord_of_gateS` | `theorem gst_local_two_digit_right_chord_of_gateS (T q : Nat) (hgate : GSTSeededHappyS 0 T q) : GSTLocalTwoDigitRightChordS T q` |
| 16228 | def | `GSTCanonicalRightChordTrapS` | `def GSTCanonicalRightChordTrapS (A z T : Nat) : Prop` |
| 16247 | axiom | `is` | `axiom is inserted. -/ theorem gst_canonical_right_chord_trapS (A z T : Nat) (hA : 0 < A) (hz1 : 1 + 4*z < A) (hparent : GSTSeededBadTraceS 1 (z + A*T)) (hchild : ∃ j, GSTSeededHappyS 0 T j) : GSTCanonicalRightChordTrapS A z T` |
| 16248 | theorem | `gst_canonical_right_chord_trapS` | `theorem gst_canonical_right_chord_trapS (A z T : Nat) (hA : 0 < A) (hz1 : 1 + 4*z < A) (hparent : GSTSeededBadTraceS 1 (z + A*T)) (hchild : ∃ j, GSTSeededHappyS 0 T j) : GSTCanonicalRightChordTrapS A z T` |
| 16320 | theorem | `gst_canonical_right_chord_trap_forgetS` | `theorem gst_canonical_right_chord_trap_forgetS (A z T : Nat) (htrap : GSTCanonicalRightChordTrapS A z T) : GSTCanonicalTwoBoundaryTrapS A z T` |
| 16331 | theorem | `gst_canonical_right_chord_trap_is_physicalS` | `theorem gst_canonical_right_chord_trap_is_physicalS (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (s n c z : Nat) (hs : 1 ≤ s) (hA : 4^(3^s) = 1 + 3^(s+1)*c) (hc : c = 1 + 3*z) (htrap : GSTCanonicalRightChordTrapS (4^(3^s)) z (Q (s+1) n)) : GSTCanonicalPhysicalTrapS Q s n c z` |
| 16347 | theorem | `gst_canonical_right_chord_seed_classificationS` | `theorem gst_canonical_right_chord_seed_classificationS (A z T : Nat) (htrap : GSTCanonicalRightChordTrapS A z T) : ∃ q, let C` |
| 16388 | def | `gstMicroTwoIndicatorS` | `def gstMicroTwoIndicatorS (d : Nat) : Int` |
| 16390 | def | `gstMicroEventOutputS` | `def gstMicroEventOutputS (a d : Nat) : Nat` |
| 16392 | def | `gstMicroEventCarryS` | `def gstMicroEventCarryS (a d : Nat) : Nat` |
| 16394 | def | `gstMicroEventSymbolS` | `def gstMicroEventSymbolS (a d : Nat) : Nat` |
| 16398 | def | `gstMicroBig2ActiveS` | `def gstMicroBig2ActiveS (a d : Nat) : Prop` |
| 16402 | def | `gstMicroBig2FluxS` | `def gstMicroBig2FluxS (a d : Nat) : Int` |
| 16408 | def | `gstMicroKernelTwiceS` | `def gstMicroKernelTwiceS (a d : Nat) : Int` |
| 16415 | theorem | `gst_micro_event_symbol_tableS` | `theorem gst_micro_event_symbol_tableS : gstMicroEventSymbolS 0 0 = 0 ∧ gstMicroEventSymbolS 0 1 = 7 ∧ gstMicroEventSymbolS 0 2 = 5 ∧ gstMicroEventSymbolS 1 0 = 3 ∧ gstMicroEventSymbolS 1 1 = 1 ∧ gstMicroEventSymbolS 1 2 = 8` |
| 16425 | theorem | `gst_micro_event_symbol_ne_sixS` | `theorem gst_micro_event_symbol_ne_sixS (a d : Nat) (ha : a < 2) (hd : d < 3) : gstMicroEventSymbolS a d ≠ 6` |
| 16435 | theorem | `gst_micro_kernel_twice_active_tableS` | `theorem gst_micro_kernel_twice_active_tableS : gstMicroKernelTwiceS 0 1 = 14 ∧ gstMicroKernelTwiceS 0 2 = -14 ∧ gstMicroKernelTwiceS 1 2 = 7` |
| 16445 | theorem | `gst_micro_kernel_resolvent_exactS` | `theorem gst_micro_kernel_resolvent_exactS (a d : Nat) (ha : a < 2) (hd : d < 3) (hactive : gstMicroBig2ActiveS a d) : ((gstMicroEventSymbolS a d : Int) - 6) * gstMicroKernelTwiceS a d = 14` |
| 16461 | theorem | `gst_micro_big2_flux_exactS` | `theorem gst_micro_big2_flux_exactS (a d : Nat) : gstMicroBig2FluxS a d = 7 * (gstMicroTwoIndicatorS (gstMicroEventOutputS a d) - gstMicroTwoIndicatorS d)` |
| 16471 | theorem | `gst_micro_big2_flux_telescopesS` | `theorem gst_micro_big2_flux_telescopesS (b : Nat → Int) (L : Nat) : Finset.sum (Finset.range L) (fun r => 7 * (b (r+1) - b r)) = 7 * (b L - b 0)` |
| 16482 | theorem | `gst_micro_kernel_twice_decomposeS` | `theorem gst_micro_kernel_twice_decomposeS (a d : Nat) : gstMicroKernelTwiceS a d = 2 * gstMicroBig2FluxS a d + 7 * gstMicroTwoIndicatorS d * gstMicroTwoIndicatorS (gstMicroEventOutputS a d)` |
| 16505 | def | `gstBinaryEventWordValueS` | `def gstBinaryEventWordValueS (R Y : Nat) : Nat` |
| 16508 | theorem | `gst_binary_seeded_event_valueS` | `theorem gst_binary_seeded_event_valueS (a R : Nat) : gstBinaryEventWordValueS R (a + 2*R) = 7*R + 3*a` |
| 16516 | theorem | `gst_binary_two_layer_event_chargeS` | `theorem gst_binary_two_layer_event_chargeS (a b R : Nat) : let Y` |
| 16528 | def | `gstBinarySpaceChargeS` | `def gstBinarySpaceChargeS (D : Nat) : Nat` |
| 16531 | theorem | `gst_binary_space_charge_four_valuesS` | `theorem gst_binary_space_charge_four_valuesS (D : Nat) (hD : D < 4) : (D = 0 ∧ gstBinarySpaceChargeS D = 0) ∨ (D = 1 ∧ gstBinarySpaceChargeS D = 3) ∨ (D = 2 ∧ gstBinarySpaceChargeS D = 1) ∨ (D = 3 ∧ gstBinarySpaceChargeS D = 4)` |
| 16542 | theorem | `gst_binary_space_charge_ne_twoS` | `theorem gst_binary_space_charge_ne_twoS (D : Nat) (hD : D < 4) : gstBinarySpaceChargeS D ≠ 2` |
| 16550 | theorem | `gst_binary_good_space_charge_endpointsS` | `theorem gst_binary_good_space_charge_endpointsS (D : Nat) (hD : D < 4) : (D = 0 ∨ D = 3) ↔ (gstBinarySpaceChargeS D = 0 ∨ gstBinarySpaceChargeS D = 4)` |
| 16560 | theorem | `gst_seeded_x4_event_chargeS` | `theorem gst_seeded_x4_event_chargeS (D R : Nat) : let a` |
| 16572 | theorem | `gst_seeded_x4_binary_layers_exactS` | `theorem gst_seeded_x4_binary_layers_exactS (D R : Nat) : D % 2 + 2 * (D / 2 + 2*R) = D + 4*R` |
| 16581 | theorem | `gst_binary_midpoint_ltS` | `private theorem gst_binary_midpoint_ltS (A b e Wmid W : Nat) (hb : b < 2) (he : e < 2) (hW : W < A) (hWsplit : b + 2*Wmid = W + A*e) : Wmid < A` |
| 16601 | theorem | `gst_shared_x4_binary_factorS` | `theorem gst_shared_x4_binary_factorS (A D Z W C : Nat) (_hA : 0 < A) (hD : D < 4) (hC : C < 4) (hW : W < A) (hshared : D + 4*Z = W + A*C) : ∃ a b c e Wmid, D = 2*a + b ∧ C = 2*c + e ∧ a < 2 ∧ b < 2 ∧ c < 2 ∧ e < 2 ∧ Wmid < A ∧ a + 2*Z = Wmid + A*c ∧` |
| 16681 | theorem | `gst_last_gate_high_binary_bitS` | `private theorem gst_last_gate_high_binary_bitS (C c e : Nat) (hC : C = 2 ∨ C = 3) (hCe : C = 2*c + e) (hc : c < 2) (he : e < 2) : c = 1` |
| 16692 | theorem | `gst_shared_x4_binary_factor_last_gate_high_bitS` | `theorem gst_shared_x4_binary_factor_last_gate_high_bitS (A D Z W C : Nat) (hA : 0 < A) (hD : D < 4) (hC : C = 2 ∨ C = 3) (hW : W < A) (hshared : D + 4*Z = W + A*C) : ∃ a b e Wmid, D = 2*a + b ∧ C = 2 + e ∧ a < 2 ∧ b < 2 ∧ e < 2 ∧ Wmid < A ∧ a + 2*Z = Wmid + A ∧ b + 2*Wmid = W + A*e` |
| 16719 | theorem | `gst_bigN_seed3_endpoint_forces_non_one_inline` | `theorem gst_bigN_seed3_endpoint_forces_non_one_inline (R start N : Nat) (hstart_lt : start < N) (hstart_pos : 1 ≤ start) (hC_start_3 : gstCarry R start = 3) (hC_N_1 : gstCarry R N = 1) : ∃ j, start ≤ j ∧ j < N ∧ gstDigit R j ≠ 1` |
| 16736 | theorem | `gst_prefix_one_bigN_future_zero_inline` | `theorem gst_prefix_one_bigN_future_zero_inline (s n : Nat) (hs : 1 ≤ s) : let N` |
| 16758 | theorem | `gst_step6_terminal_packet_kernel` | `theorem gst_step6_terminal_packet_kernel (s n : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n) (hchild : GSTNavigationWitness (gstNavigationConstant (s+1) n)) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : ∃ q, GSTU2DEventTransport.HappyCell (GSTGraphV2InfiniteControl.graph 1 (GSTGraphV2CanonicalNWave.nWaveShift s n (n+1)) (s+2+q)).seven.carry (GSTGraphV2InfiniteControl.graph 1 (GSTGraphV2CanonicalNWave.nWaveShift s n (n+1)) (s+2+q)).seven.digit ∧ ∀ j, ¬ GSTU2DEventTransport.HappyCell` |
| 16860 | theorem | `gst_navigation_witness_of_standalone_navigation` | `theorem gst_navigation_witness_of_standalone_navigation (R : Nat) (h : GSTCanonicalTailStateIso.Navigation R) : GSTNavigationWitness R` |
| 16875 | theorem | `gst_prefix_one_ontological_escape_of_master_inline` | `theorem gst_prefix_one_ontological_escape_of_master_inline (hMaster : GSTFourPowerOntologicalAdapter.FourPowerCreationMaster) (s n : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n) : GSTNavigationWitness (gstNavigationConstant s (1 + 3*n))` |
| 16886 | theorem | `gst_prefix_one_navigation_lift_of_master_inline` | `theorem gst_prefix_one_navigation_lift_of_master_inline (hMaster : GSTFourPowerOntologicalAdapter.FourPowerCreationMaster) : GSTPrefixOneNavigationLift` |
| 16894 | theorem | `gst_four_power_creation_master_inline` | `theorem gst_four_power_creation_master_inline (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) : GSTFourPowerOntologicalAdapter.FourPowerCreationMaster` |
| 16904 | theorem | `gst_prefix_one_navigation_lift` | `theorem gst_prefix_one_navigation_lift (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) : GSTPrefixOneNavigationLift` |
| 16914 | def | `GSTPowerTwoWave` | `def GSTPowerTwoWave (a : Nat) : Prop` |
| 16921 | def | `GSTTwoWaveBadTrace` | `def GSTTwoWaveBadTrace (R : Nat) : Prop` |
| 16928 | theorem | `gst_twoWave_badTrace_of_no_navigation` | `theorem gst_twoWave_badTrace_of_no_navigation (R : Nat) (hR : ¬ GSTNavigationWitness R) (h4R : ¬ GSTNavigationWitness (4*R)) : GSTTwoWaveBadTrace R` |
| 16937 | theorem | `gst_four_pow_adjacent` | `theorem gst_four_pow_adjacent (a : Nat) (ha : 1 ≤ a) : 4 * 4^(a-1) = 4^a` |
| 16949 | theorem | `gst_power_two_wave_large` | `theorem gst_power_two_wave_large (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) (a : Nat) (ha : 500 < a) : GSTPowerTwoWave a` |
| 16963 | theorem | `erdos_ternary_2_even_universal` | `theorem erdos_ternary_2_even_universal (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) (a : Nat) (ha : 5 ≤ a) : hasTernaryTwo (4^a) = true` |
| 17003 | theorem | `erdos_ternary_2_even_universal_omega` | `theorem erdos_ternary_2_even_universal_omega (hShadow : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave) (a : Nat) (ha : 5 ≤ a) : hasTernaryTwo (4^a) = true` |
| 17017 | theorem | `erdos_ternary_2_unconditional_except_shadow` | `theorem erdos_ternary_2_unconditional_except_shadow (n : Nat) (hn : 9 ≤ n) (hcov : n % 2 = 1 ∨ ¬ GSTGraphV2OmegaWaveLaw.omegaShadow (n / 2)) : noTernaryTwo (2^n) = false` |
| 17043 | theorem | `four_power_omega_shadow_wave_of_tail` | `theorem four_power_omega_shadow_wave_of_tail (hTail : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail) : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave` |
| 17076 | theorem | `four_power_omega_shadow_wave_of_tail2` | `theorem four_power_omega_shadow_wave_of_tail2 (hTail2 : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail2) : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave` |
| 17126 | theorem | `four_power_omega_shadow_wave_of_tail3` | `theorem four_power_omega_shadow_wave_of_tail3 (hTail3 : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail3) : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave` |
| 17264 | theorem | `four_power_omega_shadow_wave_of_tail4` | `theorem four_power_omega_shadow_wave_of_tail4 (hTail4 : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail4) : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave` |
| 17470 | theorem | `four_power_omega_shadow_wave_of_tail5` | `theorem four_power_omega_shadow_wave_of_tail5 (hTail5 : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail5) : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave` |
| 17782 | theorem | `four_power_omega_shadow_wave_of_tailE` | `theorem four_power_omega_shadow_wave_of_tailE (hTailE : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailE) : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave` |
| 18040 | theorem | `four_power_omega_shadow_wave_closed_of_tail5` | `theorem four_power_omega_shadow_wave_closed_of_tail5 (hTail5 : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail5) : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed` |
| 18047 | theorem | `four_power_omega_shadow_wave_closed_iff_tail5` | `theorem four_power_omega_shadow_wave_closed_iff_tail5 : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed ↔ GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail5` |
| 18061 | theorem | `four_power_omega_shadow_wave_closed_of_tailE` | `theorem four_power_omega_shadow_wave_closed_of_tailE (hTailE : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailE) : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed` |
| 18068 | theorem | `four_power_omega_shadow_wave_closed_iff_tailE` | `theorem four_power_omega_shadow_wave_closed_iff_tailE : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed ↔ GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailE` |
| 18085 | theorem | `four_power_omega_shadow_wave_closed_of_tail3` | `theorem four_power_omega_shadow_wave_closed_of_tail3 (hTail3 : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail3) : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed` |
| 18096 | theorem | `four_power_omega_shadow_wave_closed_iff_tail3` | `theorem four_power_omega_shadow_wave_closed_iff_tail3 : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed ↔ GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail3` |
| 18109 | theorem | `four_power_omega_shadow_wave_closed_of_tail4` | `theorem four_power_omega_shadow_wave_closed_of_tail4 (hTail4 : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail4) : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed` |
| 18116 | theorem | `four_power_omega_shadow_wave_closed_iff_tail4` | `theorem four_power_omega_shadow_wave_closed_iff_tail4 : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed ↔ GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail4` |
| 18142 | theorem | `four_power_omega_shadow_wave_of_tailF` | `theorem four_power_omega_shadow_wave_of_tailF (hTailF : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF) : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave` |
| 18222 | theorem | `four_power_omega_shadow_wave_closed_of_tailF` | `theorem four_power_omega_shadow_wave_closed_of_tailF (hTailF : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF) : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed` |
| 18230 | theorem | `four_power_omega_shadow_wave_closed_iff_tailF` | `theorem four_power_omega_shadow_wave_closed_iff_tailF : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed ↔ GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF` |
| 18243 | theorem | `erdos_ternary_2_universal_shadow` | `theorem erdos_ternary_2_universal_shadow (hShadow : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave) (n : Nat) (hn : 9 ≤ n) : noTernaryTwo (2^n) = false` |
| 18261 | theorem | `erdos_ternary_2_universal_closed` | `theorem erdos_ternary_2_universal_closed (hClosed : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed) (n : Nat) (hn : 9 ≤ n) : noTernaryTwo (2^n) = false` |
| 18271 | theorem | `erdos_ternary_2_universal_tail` | `theorem erdos_ternary_2_universal_tail (hTail : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail) (n : Nat) (hn : 9 ≤ n) : noTernaryTwo (2^n) = false` |
| 18282 | theorem | `erdos_ternary_2_universal_tail2` | `theorem erdos_ternary_2_universal_tail2 (hTail2 : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail2) (n : Nat) (hn : 9 ≤ n) : noTernaryTwo (2^n) = false` |
| 18292 | theorem | `erdos_ternary_2_universal_tail3` | `theorem erdos_ternary_2_universal_tail3 (hTail3 : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail3) (n : Nat) (hn : 9 ≤ n) : noTernaryTwo (2^n) = false` |
| 18302 | theorem | `erdos_ternary_2_universal_tail4` | `theorem erdos_ternary_2_universal_tail4 (hTail4 : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail4) (n : Nat) (hn : 9 ≤ n) : noTernaryTwo (2^n) = false` |
| 18312 | theorem | `erdos_ternary_2_universal_tail5` | `theorem erdos_ternary_2_universal_tail5 (hTail5 : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tail5) (n : Nat) (hn : 9 ≤ n) : noTernaryTwo (2^n) = false` |
| 18324 | theorem | `erdos_ternary_2_universal_tailE` | `theorem erdos_ternary_2_universal_tailE (hTailE : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailE) (n : Nat) (hn : 9 ≤ n) : noTernaryTwo (2^n) = false` |
| 18344 | theorem | `erdos_ternary_2_universal_of_tailF` | `theorem erdos_ternary_2_universal_of_tailF (hTailF : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF) (n : Nat) (hn : 9 ≤ n) : noTernaryTwo (2^n) = false` |
| 18354 | theorem | `no_two_false_digit_witness` | `theorem no_two_false_digit_witness (n : Nat) (h : noTernaryTwo n = false) : ∃ p : Nat, gstDigit n p = 2` |
| 18389 | theorem | `and` | `theorem and its terminal content. The campaign closes here. -/ /-- **THE FULL COVERAGE FORM.** From the closed wave, every exponent from eight onward — shadow or not — owns its digit two: the coverage law of the Ω-Wave Law, fed the closed statement. -/ theorem omega_shadow_kill_all_of_closed (hClosed : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed) : ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 4^K / 3^p % 3 = 2` |
| 18394 | theorem | `omega_shadow_kill_all_of_closed` | `theorem omega_shadow_kill_all_of_closed (hClosed : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_closed) : ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 4^K / 3^p % 3 = 2` |
| 18402 | theorem | `erdos_even_conjecture_of_kill_all` | `theorem erdos_even_conjecture_of_kill_all (hKill : ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 4^K / 3^p % 3 = 2) : ∀ K : Nat, 8 ≤ K → noTernaryTwo (4^K) = false` |
| 18412 | theorem | `omega_shadow_kill_all_of_even_conjecture` | `theorem omega_shadow_kill_all_of_even_conjecture (hConj : ∀ K : Nat, 8 ≤ K → noTernaryTwo (4^K) = false) : ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 4^K / 3^p % 3 = 2` |
| 18425 | theorem | `erdos_even_conjecture_iff_tailF` | `theorem erdos_even_conjecture_iff_tailF : (∀ K : Nat, 8 ≤ K → noTernaryTwo (4^K) = false) ↔ GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF` |
| 18443 | theorem | `erdos_ternary_2_universal_of_even_conjecture` | `theorem erdos_ternary_2_universal_of_even_conjecture (hConj : ∀ K : Nat, 8 ≤ K → noTernaryTwo (4^K) = false) (n : Nat) (hn : 9 ≤ n) : noTernaryTwo (2^n) = false` |
| 18452 | theorem | `erdos_even_conjecture_of_tailF` | `theorem erdos_even_conjecture_of_tailF (hTailF : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF) : ∀ K : Nat, 8 ≤ K → noTernaryTwo (4^K) = false` |
| 18466 | theorem | `infinite_controller_ternary_two_chokehold` | `theorem infinite_controller_ternary_two_chokehold (hTailF : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF) (n : Nat) (hn : 9 ≤ n) : ∃ p : Nat, (GSTGraphV2InfiniteControl.graph (1 + n % 2) (n / 2) p).seven.digit = 2` |
| 18480 | theorem | `infinite_controller_chokehold_of_universal` | `theorem infinite_controller_chokehold_of_universal (hTailF : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF) (n : Nat) (hn : 9 ≤ n) : ∃ p : Nat, (GSTGraphV2InfiniteControl.graph (1 + n % 2) (n / 2) p).seven.digit = 2` |
