import spine
import quiet_tree
import r1b_runs

/-!
r5b_order.lean — SELECTOR ROUND r5b — THE ORDER OF 4 MODULO 3 ^ (n + 1), THE VALUATION LADDER IN
EXPONENT FORM AND THE RESIDUE LAWS OF THE CASCADE UNIT e(s) (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1b_runs`, all of them earlier lane
modules).  No placeholders, no new axioms, no kernel-bypass tactics.  Kernel evaluation is used on
closed constants only: e 1 = 7, e 2 = 9709, e 2 % 27 = 16, the digits of 7, 16, e 0 and e 1.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.
`e s := (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)` and `v3` are the definitions of spine.lean.

Part 1 — the period of 4 modulo 3 ^ (n + 1) is exactly 3 ^ n:
  * `four_pow_mod_period`      : 4 ^ (a + 3 ^ n) ≡ 4 ^ a (mod 3 ^ (n + 1));
  * `four_pow_mod_period_mul`  : the period iterated, 4 ^ (a + 3 ^ n * k) ≡ 4 ^ a (mod 3 ^ (n + 1));
  * `four_pow_mod_residue`     : 4 ^ x mod 3 ^ (n + 1) depends only on x mod 3 ^ n;
  * `four_pow_order`           : for 0 < a < 3 ^ n, 4 ^ a is not ≡ 1 (mod 3 ^ (n + 1));
  * `four_pow_congr_iff`       : 4 ^ a ≡ 4 ^ b (mod 3 ^ (n + 1)) ↔ a ≡ b (mod 3 ^ n);
  * `four_pow_eq_one_iff`      : 4 ^ a ≡ 1 (mod 3 ^ (n + 1)) ↔ 3 ^ n ∣ a;
  * `mod_eq_of_digits`, `digits_iff` : the columns 0..n of 4 ^ a and 4 ^ b agree ↔ a ≡ b (mod 3 ^ n).
Part 2 — the residues of the cascade unit:
  * `e_mod_nine` : e s % 9 = 7 for s ≥ 1 (the cascade law c(j) ≡ 7 (mod 9));
  * `e_mod_27`   : e s % 27 = 16 for s ≥ 2;
  * `e_congr`, `e_congr_27`, `e_mod_nine_iff`, `e_mod_27_iff` : stability and the exact ranges.
Part 3 — the valuation ladder:
  * `v3_of_dvd_not_dvd`          : a valuation is fixed by one divisibility and one non-divisibility;
  * `v3_four_pow_sub_one`        : v3 (4 ^ n - 1) = v3 n + 1 for n ≥ 1;
  * `three_pow_succ_dvd_iff`     : 3 ^ (k + 1) ∣ 4 ^ n - 1 ↔ 3 ^ k ∣ n for n ≥ 1;
  * `three_pow_dvd_iff`          : 3 ^ k ∣ 4 ^ n - 1 ↔ k ≤ v3 n + 1 for n ≥ 1.
Part 4 — the digits of e: `e_digit_zero` (column 0 is 1), `e_digit_one` (column 1 is 2 for s ≥ 1),
  `e_digit_two` (column 2 is 1 for s ≥ 2), `e_low_digits_two`, `e_low_digits_one`,
  `e_low_digits_zero`, `e_digits_stable`.
Part 5 — the lift step size:
  * `lift_low`   : 4 ^ (r + 3 ^ n) = 4 ^ r + 3 ^ (n + 1) * (4 ^ r * e n), an exact identity;
  * `lift_mod`   : the same modulo 3 ^ (n + 2);
  * `odometer_e` : d (n + 1) (4 ^ (r + 3 ^ n)) = (d (n + 1) (4 ^ r) + 4 ^ r * e n) % 3;
  * `odometer_e'`: d (n + 1) (4 ^ (r + 3 ^ n)) = (d (n + 1) (4 ^ r) + 1) % 3, for every n ≥ 0.

Refuted forms (checked with exact arithmetic, see the comments at the theorems):
  * "e 0 = 3" is false: e 0 = (4 ^ 1 - 1) / 3 = 1 (counterexample s = 0).  Consequently
    `odometer_e'` holds for n = 0 as well and carries no hypothesis `1 ≤ n`.
  * "d 2 (e s) = 1 for 1 ≤ s" is false at s = 1: e 1 = 7 = 21₃ has column 2 equal to 0; the
    statement needs 2 ≤ s (`e_digit_two`).
  * "e s % 9 = 7 for every s" is false at s = 0 (e 0 % 9 = 1), and "e s % 27 = 16 for 1 ≤ s" is
    false at s = 1 (e 1 % 27 = 7).

Every statement was checked with exact integer arithmetic (`../scripts/r5b_check.py`).
-/

set_option maxHeartbeats 1000000

namespace R5B

/-! ### Part 0 — small arithmetic facts -/

/-- For every k, 1 < 3 ^ (k + 1). -/
theorem three_pow_succ_gt_one (k : Nat) : 1 < 3 ^ (k + 1) := by
  have h : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
  have hpos := three_pow_pos k
  omega

/-- 1 % 3 ^ (k + 1) = 1. -/
theorem one_mod_three_pow (k : Nat) : 1 % 3 ^ (k + 1) = 1 :=
  Nat.mod_eq_of_lt (three_pow_succ_gt_one k)

/-- 3 ^ k is a multiple of 9 once k ≥ 2. -/
theorem pow3_mod_nine (k : Nat) (hk : 2 ≤ k) : 3 ^ k % 9 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 hk)

/-- 3 ^ k is a multiple of 27 once k ≥ 3. -/
theorem pow3_mod_27 (k : Nat) (hk : 3 ≤ k) : 3 ^ k % 27 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 hk)

/-- 4 ^ n > 1 for every n ≥ 1. -/
theorem four_pow_gt_one {n : Nat} (hn : 1 ≤ n) : 1 < 4 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : 4 ^ (m + 1) = 4 ^ m * 4 := Nat.pow_succ 4 m
  have h2 : 1 ≤ 4 ^ m := Nat.one_le_pow _ 4 (by decide)
  omega

/-! ### Part 1 — the period of 4 modulo 3 ^ (n + 1) is exactly 3 ^ n -/

/-- PERIOD.  Adding 3 ^ n to the exponent does not change the power of 4 modulo 3 ^ (n + 1):
4 ^ (a + 3 ^ n) % 3 ^ (n + 1) = 4 ^ a % 3 ^ (n + 1). -/
theorem four_pow_mod_period (a n : Nat) : 4 ^ (a + 3 ^ n) % 3 ^ (n + 1) = 4 ^ a % 3 ^ (n + 1) := by
  rw [Nat.pow_add, pow4_3s_eq]
  have h : 4 ^ a * (1 + 3 ^ (n + 1) * e n) = 4 ^ a + 3 ^ (n + 1) * (4 ^ a * e n) := by nring
  rw [h, Nat.add_mul_mod_self_left]

/-- THE PERIOD, ITERATED.  4 ^ (a + 3 ^ n * k) % 3 ^ (n + 1) = 4 ^ a % 3 ^ (n + 1) for every k. -/
theorem four_pow_mod_period_mul (a n k : Nat) :
    4 ^ (a + 3 ^ n * k) % 3 ^ (n + 1) = 4 ^ a % 3 ^ (n + 1) := by
  induction k with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    have h : a + 3 ^ n * (k + 1) = (a + 3 ^ n * k) + 3 ^ n := by nring
    rw [h, four_pow_mod_period, ih]

/-- 4 ^ x modulo 3 ^ (n + 1) depends only on the residue of x modulo 3 ^ n. -/
theorem four_pow_mod_residue (n x : Nat) : 4 ^ x % 3 ^ (n + 1) = 4 ^ (x % 3 ^ n) % 3 ^ (n + 1) := by
  obtain ⟨q, r, hq, hr⟩ : ∃ q r, x / 3 ^ n = q ∧ x % 3 ^ n = r := ⟨_, _, rfl, rfl⟩
  have hx : x = r + 3 ^ n * q := by
    have hd := Nat.div_add_mod x (3 ^ n)
    rw [hq, hr] at hd
    omega
  rw [hr, hx, four_pow_mod_period_mul]

/-- EXACT ORDER, divisibility form.  For 0 < c < 3 ^ n the number 3 ^ (n + 1) does not divide
4 ^ c - 1: by `lte_pow4` the 3-adic valuation of 4 ^ c - 1 is v3 c + 1, and v3 c < n. -/
theorem four_pow_sub_one_not_dvd (n c : Nat) (hc0 : 0 < c) (hc : c < 3 ^ n) :
    ¬ 3 ^ (n + 1) ∣ 4 ^ c - 1 := by
  intro hdvd
  obtain ⟨hm, -⟩ := v3_spec c hc0
  have hlt : v3 c < n := by
    by_cases h : v3 c < n
    · exact h
    · exfalso
      have hp : 3 ^ n ∣ 3 ^ v3 c := Nat.pow_dvd_pow 3 (by omega)
      have hp2 : 3 ^ v3 c ∣ c := ⟨_, hm.symm⟩
      have hle := Nat.le_of_dvd (three_pow_pos n) (Nat.dvd_trans hp hp2)
      omega
  obtain ⟨hdvd1, hndvd2⟩ := lte_pow4 c hc0
  have hle : n + 1 ≤ v3 c + 2 := by omega
  exact hndvd2 (Nat.dvd_trans (Nat.pow_dvd_pow 3 hle) hdvd)

/-- EXACT ORDER, residue form.  For 0 < a < 3 ^ n the power 4 ^ a is not congruent to 1 modulo
3 ^ (n + 1): no positive exponent below 3 ^ n brings 4 back to 1 modulo 3 ^ (n + 1). -/
theorem four_pow_order (n a : Nat) (ha0 : 0 < a) (ha : a < 3 ^ n) :
    ¬ 4 ^ a % 3 ^ (n + 1) = 1 % 3 ^ (n + 1) := by
  intro h
  rw [one_mod_three_pow] at h
  apply four_pow_sub_one_not_dvd n a ha0 ha
  refine ⟨4 ^ a / 3 ^ (n + 1), ?_⟩
  have hdm := Nat.div_add_mod (4 ^ a) (3 ^ (n + 1))
  have hp : 1 ≤ 4 ^ a := Nat.one_le_pow _ 4 (by decide)
  omega

/-- Cancellation below the period: if x, y < 3 ^ n and 4 ^ x ≡ 4 ^ y (mod 3 ^ (n + 1)), then x = y.
(The difference is multiplied by the inverse 4 ^ (3 ^ n - y) of 4 ^ y, which is 4 ^ 3 ^ n ≡ 1.) -/
theorem four_pow_congr_of_lt (n x y : Nat) (hx : x < 3 ^ n) (hy : y < 3 ^ n)
    (h : 4 ^ x % 3 ^ (n + 1) = 4 ^ y % 3 ^ (n + 1)) : x = y := by
  have main : ∀ x y : Nat, y ≤ x → x < 3 ^ n → y < 3 ^ n →
      4 ^ x % 3 ^ (n + 1) = 4 ^ y % 3 ^ (n + 1) → x = y := by
    intro x y hyx hx hy h
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      obtain ⟨c, hc⟩ : ∃ c, x = y + c := ⟨x - y, by omega⟩
      obtain ⟨t, ht⟩ : ∃ t, 3 ^ n = y + t := ⟨3 ^ n - y, by omega⟩
      have hc0 : 0 < c := by omega
      have hcp : c < 3 ^ n := by omega
      have hpos : 1 ≤ 4 ^ c := Nat.one_le_pow _ 4 (by decide)
      obtain ⟨rx, hrx⟩ : ∃ r, 4 ^ x % 3 ^ (n + 1) = r := ⟨_, rfl⟩
      obtain ⟨ry, hry⟩ : ∃ r, 4 ^ y % 3 ^ (n + 1) = r := ⟨_, rfl⟩
      rw [hrx, hry] at h
      have hdx : 3 ^ (n + 1) * (4 ^ x / 3 ^ (n + 1)) + rx = 4 ^ x := by
        have hdm := Nat.div_add_mod (4 ^ x) (3 ^ (n + 1))
        rw [hrx] at hdm
        exact hdm
      have hdy : 3 ^ (n + 1) * (4 ^ y / 3 ^ (n + 1)) + ry = 4 ^ y := by
        have hdm := Nat.div_add_mod (4 ^ y) (3 ^ (n + 1))
        rw [hry] at hdm
        exact hdm
      have hsum : 4 ^ x + 3 ^ (n + 1) * (4 ^ y / 3 ^ (n + 1))
          = 4 ^ y + 3 ^ (n + 1) * (4 ^ x / 3 ^ (n + 1)) := by omega
      have hxt : x + t = c + 3 ^ n := by omega
      have hyt : y + t = 3 ^ n := by omega
      have hL : (4 ^ x + 3 ^ (n + 1) * (4 ^ y / 3 ^ (n + 1))) * 4 ^ t
          = 4 ^ c + 3 ^ (n + 1) * (4 ^ c * e n + 4 ^ y / 3 ^ (n + 1) * 4 ^ t) := by
        rw [Nat.add_mul, ← Nat.pow_add, hxt, Nat.pow_add, pow4_3s_eq]
        nring
      have hR : (4 ^ y + 3 ^ (n + 1) * (4 ^ x / 3 ^ (n + 1))) * 4 ^ t
          = 1 + 3 ^ (n + 1) * (e n + 4 ^ x / 3 ^ (n + 1) * 4 ^ t) := by
        rw [Nat.add_mul, ← Nat.pow_add, hyt, pow4_3s_eq]
        nring
      have hkey : 4 ^ c + 3 ^ (n + 1) * (4 ^ c * e n + 4 ^ y / 3 ^ (n + 1) * 4 ^ t)
          = 1 + 3 ^ (n + 1) * (e n + 4 ^ x / 3 ^ (n + 1) * 4 ^ t) := by
        rw [← hL, ← hR, hsum]
      have h1 : 3 ^ (n + 1) * (e n + 4 ^ x / 3 ^ (n + 1) * 4 ^ t)
          = 3 ^ (n + 1) * (4 ^ c * e n + 4 ^ y / 3 ^ (n + 1) * 4 ^ t) + (4 ^ c - 1) := by omega
      have hd1 : 3 ^ (n + 1) ∣ 3 ^ (n + 1) * (4 ^ c * e n + 4 ^ y / 3 ^ (n + 1) * 4 ^ t) + (4 ^ c - 1) :=
        ⟨_, h1⟩
      have hd2 : 3 ^ (n + 1) ∣ 3 ^ (n + 1) * (4 ^ c * e n + 4 ^ y / 3 ^ (n + 1) * 4 ^ t) := ⟨_, rfl⟩
      have hd3 : 3 ^ (n + 1) ∣ 4 ^ c - 1 := by
        rw [← Nat.add_sub_cancel_left (3 ^ (n + 1) * (4 ^ c * e n + 4 ^ y / 3 ^ (n + 1) * 4 ^ t))
          (4 ^ c - 1)]
        exact Nat.dvd_sub hd1 hd2
      exact four_pow_sub_one_not_dvd n c hc0 hcp hd3
  rcases Nat.lt_or_ge y x with hlt | hge
  · exact main x y (by omega) hx hy h
  · exact main y x hge hy hx h.symm

/-- THE CONVERSE OF THE PERIOD.  4 ^ a ≡ 4 ^ b (mod 3 ^ (n + 1)) if and only if a ≡ b (mod 3 ^ n).
With `four_pow_mod_period` this says that the order of 4 modulo 3 ^ (n + 1) is exactly 3 ^ n. -/
theorem four_pow_congr_iff (n a b : Nat) :
    4 ^ a % 3 ^ (n + 1) = 4 ^ b % 3 ^ (n + 1) ↔ a % 3 ^ n = b % 3 ^ n := by
  have key := four_pow_mod_residue n
  rw [key a, key b]
  constructor
  · intro h
    exact four_pow_congr_of_lt n _ _ (Nat.mod_lt _ (three_pow_pos n)) (Nat.mod_lt _ (three_pow_pos n)) h
  · intro h
    rw [h]

/-- THE ORDER IN DIVISIBILITY FORM.  4 ^ a ≡ 1 (mod 3 ^ (n + 1)) exactly when 3 ^ n divides a. -/
theorem four_pow_eq_one_iff (n a : Nat) : 4 ^ a % 3 ^ (n + 1) = 1 % 3 ^ (n + 1) ↔ 3 ^ n ∣ a := by
  have h0 : 4 ^ (0 : Nat) % 3 ^ (n + 1) = 1 % 3 ^ (n + 1) := by rw [Nat.pow_zero]
  constructor
  · intro h
    have h' : a % 3 ^ n = 0 % 3 ^ n := (four_pow_congr_iff n a 0).mp (by rw [h0]; exact h)
    rw [Nat.zero_mod] at h'
    exact (Nat.dvd_iff_mod_eq_zero).mpr h'
  · intro hd
    have h' : a % 3 ^ n = 0 % 3 ^ n := by
      rw [Nat.zero_mod]
      exact (Nat.dvd_iff_mod_eq_zero).mp hd
    rw [← h0]
    exact (four_pow_congr_iff n a 0).mpr h'

/-- Digits determine the residue: if x and y have the same digits in columns 0..n, then
x ≡ y (mod 3 ^ (n + 1)).  (The converse is `digit_eq_of_mod` of spine.lean.) -/
theorem mod_eq_of_digits (n : Nat) : ∀ (x y : Nat), (∀ p, p ≤ n → d p x = d p y) →
    x % 3 ^ (n + 1) = y % 3 ^ (n + 1) := by
  induction n with
  | zero =>
    intro x y h
    rw [R1B.mod_split x 0, R1B.mod_split y 0, h 0 (by omega)]
    simp only [Nat.pow_zero, Nat.mod_one, Nat.one_mul, Nat.add_zero]
  | succ n ih =>
    intro x y h
    rw [R1B.mod_split x (n + 1), R1B.mod_split y (n + 1), h (n + 1) (by omega),
      ih x y (fun p hp => h p (by omega))]

/-- DIGITS AND THE PERIOD.  The columns 0..n of 4 ^ a and 4 ^ b agree exactly when a ≡ b (mod 3 ^ n). -/
theorem digits_iff (n a b : Nat) :
    (∀ p, p ≤ n → d p (4 ^ a) = d p (4 ^ b)) ↔ a % 3 ^ n = b % 3 ^ n := by
  constructor
  · intro h
    exact (four_pow_congr_iff n a b).mp (mod_eq_of_digits n (4 ^ a) (4 ^ b) h)
  · intro h p hp
    exact digit_eq_of_mod (k := n + 1) (p := p) (by omega) ((four_pow_congr_iff n a b).mpr h)

/-! ### Part 2 — the residues of the cascade unit e(s) -/

/-- e 1 = (4 ^ 3 - 1) / 9 = 7. -/
theorem e_one : e 1 = 7 := by decide

/-- e 2 = (4 ^ 9 - 1) / 27 = 9709. -/
theorem e_two : e 2 = 9709 := by decide

/-- The step of the cascade law modulo 9.  For s ≥ 1 both exponents s + 1 ≥ 2 and 2 s + 1 ≥ 3 are
at least 2, so the factor 1 + 3 ^ (s + 1) e s + 3 ^ (2 s + 1) (e s) ^ 2 of `e_succ` is ≡ 1 (mod 9)
and e (s + 1) ≡ e s (mod 9). -/
theorem e_mod_nine_step (s : Nat) (hs : 1 ≤ s) : e (s + 1) % 9 = e s % 9 := by
  have h1 : 3 ^ (s + 1) % 9 = 0 := pow3_mod_nine (s + 1) (by omega)
  have h2 : 3 ^ (2 * s + 1) % 9 = 0 := pow3_mod_nine (2 * s + 1) (by omega)
  have hG : (1 + 3 ^ (s + 1) * e s + 3 ^ (2 * s + 1) * e s * e s) % 9 = 1 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
      Nat.zero_mod, h1, h2] <;> omega
  rw [e_succ, Nat.mul_mod, hG, Nat.mul_one, Nat.mod_mod]

/-- THE CASCADE LAW MODULO 9, by induction: e (k + 1) % 9 = 7 for every k. -/
theorem e_mod_nine_of_succ (k : Nat) : e (k + 1) % 9 = 7 := by
  induction k with
  | zero => decide
  | succ k ih => rw [e_mod_nine_step (k + 1) (by omega)]; exact ih

/-- THE CASCADE LAW MODULO 9: e s % 9 = 7 for every s ≥ 1 (e 1 = 7 and the step above).
For s = 0 the value is e 0 % 9 = 1. -/
theorem e_mod_nine (s : Nat) (hs : 1 ≤ s) : e s % 9 = 7 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  exact e_mod_nine_of_succ k

/-- The step modulo 27.  For s ≥ 2 both exponents s + 1 ≥ 3 and 2 s + 1 ≥ 5 are at least 3, so the
factor of `e_succ` is ≡ 1 (mod 27) and e (s + 1) ≡ e s (mod 27). -/
theorem e_mod_27_step (s : Nat) (hs : 2 ≤ s) : e (s + 1) % 27 = e s % 27 := by
  have h1 : 3 ^ (s + 1) % 27 = 0 := pow3_mod_27 (s + 1) (by omega)
  have h2 : 3 ^ (2 * s + 1) % 27 = 0 := pow3_mod_27 (2 * s + 1) (by omega)
  have hG : (1 + 3 ^ (s + 1) * e s + 3 ^ (2 * s + 1) * e s * e s) % 27 = 1 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
      Nat.zero_mod, h1, h2] <;> omega
  rw [e_succ, Nat.mul_mod, hG, Nat.mul_one, Nat.mod_mod]

/-- THE CASCADE LAW MODULO 27, by induction: e (k + 2) % 27 = 16 for every k. -/
theorem e_mod_27_of_two (k : Nat) : e (k + 2) % 27 = 16 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, e_mod_27_step (k + 2) (by omega)]
    exact ih

/-- THE CASCADE LAW MODULO 27: e s % 27 = 16 for every s ≥ 2 (e 2 = 9709 ≡ 16, then the step).
For s = 1 the value is e 1 % 27 = 7. -/
theorem e_mod_27 (s : Nat) (hs : 2 ≤ s) : e s % 27 = 16 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  exact e_mod_27_of_two k

/-- STABILITY MODULO 9: e s and e t are congruent modulo 9 whenever 1 ≤ s ≤ t. -/
theorem e_congr {s t : Nat} (hs : 1 ≤ s) (hst : s ≤ t) : e s % 9 = e t % 9 := by
  rw [e_mod_nine s hs, e_mod_nine t (by omega)]

/-- STABILITY MODULO 27: e s and e t are congruent modulo 27 whenever 2 ≤ s ≤ t. -/
theorem e_congr_27 {s t : Nat} (hs : 2 ≤ s) (hst : s ≤ t) : e s % 27 = e t % 27 := by
  rw [e_mod_27 s hs, e_mod_27 t (by omega)]

/-- Exactly the indices s ≥ 1 carry the residue 7 modulo 9 (e 0 % 9 = 1). -/
theorem e_mod_nine_iff (s : Nat) : e s % 9 = 7 ↔ 1 ≤ s := by
  constructor
  · intro h
    rcases Nat.lt_or_ge s 1 with hlt | hge
    · exfalso
      have hs0 : s = 0 := by omega
      subst hs0
      exact absurd h (by decide)
    · exact hge
  · intro hs
    exact e_mod_nine s hs

/-- Exactly the indices s ≥ 2 carry the residue 16 modulo 27 (e 0 % 27 = 1, e 1 % 27 = 7). -/
theorem e_mod_27_iff (s : Nat) : e s % 27 = 16 ↔ 2 ≤ s := by
  constructor
  · intro h
    rcases Nat.lt_or_ge s 2 with hlt | hge
    · exfalso
      have hs2 : s = 0 ∨ s = 1 := by omega
      rcases hs2 with h0 | h0
      · subst h0; exact absurd h (by decide)
      · subst h0; exact absurd h (by decide)
    · exact hge
  · intro hs
    exact e_mod_27 s hs

/-! ### Part 3 — the valuation ladder in exponent form -/

/-- Divisibility bounds the valuation from below: if the positive number x is divisible by 3 ^ k,
then k ≤ v3 x. -/
theorem le_v3_of_dvd {x k : Nat} (hx : 0 < x) (h1 : 3 ^ k ∣ x) : k ≤ v3 x := by
  obtain ⟨hm, h3m⟩ := v3_spec x hx
  by_cases hle : k ≤ v3 x
  · exact hle
  · exfalso
    have hlt : v3 x + 1 ≤ k := by omega
    obtain ⟨q, hq⟩ : 3 ^ (v3 x + 1) ∣ x := Nat.dvd_trans (Nat.pow_dvd_pow 3 hlt) h1
    have hq' : x = 3 ^ v3 x * (3 * q) := by
      calc x = 3 ^ (v3 x + 1) * q := hq.symm
        _ = 3 ^ v3 x * (3 * q) := by rw [Nat.pow_succ]; nring
    have hdiv := Nat.div_eq_of_eq_mul_right (three_pow_pos (v3 x)) hq'
    rw [hdiv] at h3m
    exact h3m (Nat.mod_eq_zero_of_dvd ⟨q, rfl⟩)

/-- Non-divisibility bounds the valuation from above: if the positive number x is not divisible
by 3 ^ (k + 1), then v3 x ≤ k. -/
theorem v3_le_of_not_dvd {x k : Nat} (hx : 0 < x) (h2 : ¬ 3 ^ (k + 1) ∣ x) : v3 x ≤ k := by
  obtain ⟨hm, -⟩ := v3_spec x hx
  by_cases hle : v3 x ≤ k
  · exact hle
  · exfalso
    have hlt : k + 1 ≤ v3 x := by omega
    exact h2 (Nat.dvd_trans (Nat.pow_dvd_pow 3 hlt) ⟨_, hm.symm⟩)

/-- A valuation is determined by one divisibility and one non-divisibility: for a positive x with
3 ^ k ∣ x and 3 ^ (k + 1) ∤ x one has v3 x = k. -/
theorem v3_of_dvd_not_dvd {x k : Nat} (hx : 0 < x) (h1 : 3 ^ k ∣ x) (h2 : ¬ 3 ^ (k + 1) ∣ x) :
    v3 x = k := by
  have a := le_v3_of_dvd hx h1
  have b := v3_le_of_not_dvd hx h2
  omega

/-- 4 ^ n - 1 is positive for n ≥ 1. -/
theorem four_pow_sub_one_pos (n : Nat) (hn : 1 ≤ n) : 0 < 4 ^ n - 1 := by
  have h := four_pow_gt_one hn
  omega

/-- THE VALUATION LADDER (lifting the exponent for the base 4): v3 (4 ^ n - 1) = v3 n + 1 for
every n ≥ 1.  Both the divisibility 3 ^ (v3 n + 1) ∣ 4 ^ n - 1 and the non-divisibility
3 ^ (v3 n + 2) ∤ 4 ^ n - 1 are `lte_pow4`; the value of v3 follows by `v3_of_dvd_not_dvd`. -/
theorem v3_four_pow_sub_one (n : Nat) (hn : 1 ≤ n) : v3 (4 ^ n - 1) = v3 n + 1 :=
  v3_of_dvd_not_dvd (four_pow_sub_one_pos n hn) (lte_pow4 n hn).1 (lte_pow4 n hn).2

/-- THE LADDER, divisibility form: for n ≥ 1, 3 ^ (k + 1) divides 4 ^ n - 1 exactly when 3 ^ k
divides n. -/
theorem three_pow_succ_dvd_iff (n k : Nat) (hn : 1 ≤ n) : 3 ^ (k + 1) ∣ 4 ^ n - 1 ↔ 3 ^ k ∣ n := by
  constructor
  · intro hd
    have h1 : k + 1 ≤ v3 (4 ^ n - 1) := le_v3_of_dvd (four_pow_sub_one_pos n hn) hd
    rw [v3_four_pow_sub_one n hn] at h1
    obtain ⟨hm, -⟩ := v3_spec n hn
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega)) ⟨_, hm.symm⟩
  · intro hd
    have h1 : k ≤ v3 n := le_v3_of_dvd (by omega : 0 < n) hd
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : k + 1 ≤ v3 n + 1)) (lte_pow4 n hn).1

/-- THE LADDER, exponent form: for n ≥ 1, 3 ^ k divides 4 ^ n - 1 exactly when k ≤ v3 n + 1. -/
theorem three_pow_dvd_iff (n k : Nat) (hn : 1 ≤ n) : 3 ^ k ∣ 4 ^ n - 1 ↔ k ≤ v3 n + 1 := by
  constructor
  · intro hd
    have h1 := le_v3_of_dvd (four_pow_sub_one_pos n hn) hd
    rw [v3_four_pow_sub_one n hn] at h1
    omega
  · intro hk
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : k ≤ v3 n + 1)) (lte_pow4 n hn).1

/-! ### Part 4 — the low ternary digits of e(s) -/

/-- Column 0 of e(s) is 1 for every s (e(s) ≡ 1 (mod 3), `e_mod_three`). -/
theorem e_digit_zero (s : Nat) : d 0 (e s) = 1 := by
  unfold d
  rw [Nat.pow_zero, Nat.div_one, e_mod_three]

/-- Column 1 of e(s) is 2 for s ≥ 1: e(s) ≡ 7 = 21₃ (mod 9). -/
theorem e_digit_one (s : Nat) (hs : 1 ≤ s) : d 1 (e s) = 2 := by
  calc d 1 (e s) = d 1 7 :=
      digit_eq_of_mod (k := 2) (p := 1) (by omega)
        (by rw [show (3 : Nat) ^ 2 = 9 from rfl]; exact e_mod_nine s hs)
    _ = 2 := by decide

/-- Column 2 of e(s) is 1 for s ≥ 2: e(s) ≡ 16 = 121₃ (mod 27).  (For s = 1 this fails:
e 1 = 7 = 21₃ has column 2 equal to 0.) -/
theorem e_digit_two (s : Nat) (hs : 2 ≤ s) : d 2 (e s) = 1 := by
  calc d 2 (e s) = d 2 16 :=
      digit_eq_of_mod (k := 3) (p := 2) (by omega)
        (by rw [show (3 : Nat) ^ 3 = 27 from rfl]; exact e_mod_27 s hs)
    _ = 1 := by decide

/-- THE LOW DIGITS OF THE CASCADE UNIT for s ≥ 2: columns 0, 1, 2 of e(s) are 1, 2, 1 (121₃ = 16). -/
theorem e_low_digits_two (s : Nat) (hs : 2 ≤ s) : d 0 (e s) = 1 ∧ d 1 (e s) = 2 ∧ d 2 (e s) = 1 :=
  ⟨e_digit_zero s, e_digit_one s (by omega), e_digit_two s hs⟩

/-- THE LOW DIGITS OF THE CASCADE UNIT at s = 1: e 1 = 7 = 21₃, columns 0, 1, 2 are 1, 2, 0. -/
theorem e_low_digits_one : e 1 = 7 ∧ d 0 (e 1) = 1 ∧ d 1 (e 1) = 2 ∧ d 2 (e 1) = 0 := by decide

/-- THE LOW DIGITS OF THE CASCADE UNIT at s = 0: e 0 = 1, columns 0, 1, 2 are 1, 0, 0. -/
theorem e_low_digits_zero : e 0 = 1 ∧ d 0 (e 0) = 1 ∧ d 1 (e 0) = 0 ∧ d 2 (e 0) = 0 := by decide

/-- THE DIGITS OF e, STABLE FORM.  Column 0 of e(s) is always 1; column 1 is 2 exactly for s ≥ 1;
column 2 is 1 exactly for s ≥ 2. -/
theorem e_digits_stable (s : Nat) :
    d 0 (e s) = 1 ∧ (d 1 (e s) = 2 ↔ 1 ≤ s) ∧ (d 2 (e s) = 1 ↔ 2 ≤ s) := by
  refine ⟨e_digit_zero s, ?_, ?_⟩
  · constructor
    · intro h
      rcases Nat.lt_or_ge s 1 with hlt | hge
      · exfalso
        have hs0 : s = 0 := by omega
        subst hs0
        rw [e_low_digits_zero.2.2.1] at h
        exact absurd h (by decide)
      · exact hge
    · intro hs
      exact e_digit_one s hs
  · constructor
    · intro h
      rcases Nat.lt_or_ge s 2 with hlt | hge
      · exfalso
        have hs2 : s = 0 ∨ s = 1 := by omega
        rcases hs2 with h0 | h0
        · subst h0
          rw [e_low_digits_zero.2.2.2] at h
          exact absurd h (by decide)
        · subst h0
          rw [e_low_digits_one.2.2.2] at h
          exact absurd h (by decide)
      · exact hge
    · intro hs
      exact e_digit_two s hs

/-! ### Part 5 — the lift step size -/

/-- THE LIFT STEP, EXACT.  4 ^ (r + 3 ^ n) = 4 ^ r + 3 ^ (n + 1) * (4 ^ r * e n) as integers
(this is `lift_eq n r 1`: 4 ^ (r + 3 ^ n) = 4 ^ r * (1 + 3 ^ (n + 1) * e n)). -/
theorem lift_low (r n : Nat) : 4 ^ (r + 3 ^ n) = 4 ^ r + 3 ^ (n + 1) * (4 ^ r * e n) := by
  rw [Nat.pow_add, pow4_3s_eq]
  nring

/-- The lift step modulo 3 ^ (n + 2): lifting the exponent r by 3 ^ n adds 3 ^ (n + 1) * (4 ^ r * e n)
to the power of 4, modulo 3 ^ (n + 2). -/
theorem lift_mod (r n : Nat) :
    4 ^ (r + 3 ^ n) % 3 ^ (n + 2) = (4 ^ r + 3 ^ (n + 1) * (4 ^ r * e n)) % 3 ^ (n + 2) := by
  rw [lift_low]

/-- THE ODOMETER STEP IN TERMS OF e.  Column n + 1 of 4 ^ (r + 3 ^ n) is column n + 1 of 4 ^ r
advanced by 4 ^ r * e n (mod 3). -/
theorem odometer_e (n r : Nat) : d (n + 1) (4 ^ (r + 3 ^ n)) = (d (n + 1) (4 ^ r) + 4 ^ r * e n) % 3 := by
  rw [digit_eq_of_mod (k := n + 2) (p := n + 1) (by omega) (lift_mod r n), digit_add_shift]

/-- THE ODOMETER STEP.  Column n + 1 advances by exactly 1 (mod 3) under the lift by 3 ^ n,
for every n ≥ 0 (e n ≡ 1 and 4 ^ r ≡ 1 modulo 3).  No hypothesis 1 ≤ n is needed: e 0 = 1. -/
theorem odometer_e' (n r : Nat) : d (n + 1) (4 ^ (r + 3 ^ n)) = (d (n + 1) (4 ^ r) + 1) % 3 := by
  rw [odometer_e]
  have hm : 4 ^ r * e n % 3 = 1 := by
    rw [Nat.mul_mod, pow4_mod_three, e_mod_three] <;> decide
  omega

/-! ### Audit: axioms of every theorem in this file -/

#print axioms three_pow_succ_gt_one
#print axioms one_mod_three_pow
#print axioms pow3_mod_nine
#print axioms pow3_mod_27
#print axioms four_pow_gt_one
#print axioms four_pow_mod_period
#print axioms four_pow_mod_period_mul
#print axioms four_pow_mod_residue
#print axioms four_pow_sub_one_not_dvd
#print axioms four_pow_order
#print axioms four_pow_congr_of_lt
#print axioms four_pow_congr_iff
#print axioms four_pow_eq_one_iff
#print axioms mod_eq_of_digits
#print axioms digits_iff
#print axioms e_one
#print axioms e_two
#print axioms e_mod_nine_step
#print axioms e_mod_nine_of_succ
#print axioms e_mod_nine
#print axioms e_mod_27_step
#print axioms e_mod_27_of_two
#print axioms e_mod_27
#print axioms e_congr
#print axioms e_congr_27
#print axioms e_mod_nine_iff
#print axioms e_mod_27_iff
#print axioms le_v3_of_dvd
#print axioms v3_le_of_not_dvd
#print axioms v3_of_dvd_not_dvd
#print axioms four_pow_sub_one_pos
#print axioms v3_four_pow_sub_one
#print axioms three_pow_succ_dvd_iff
#print axioms three_pow_dvd_iff
#print axioms e_digit_zero
#print axioms e_digit_one
#print axioms e_digit_two
#print axioms e_low_digits_two
#print axioms e_low_digits_one
#print axioms e_low_digits_zero
#print axioms e_digits_stable
#print axioms lift_low
#print axioms lift_mod
#print axioms odometer_e
#print axioms odometer_e'

end R5B
