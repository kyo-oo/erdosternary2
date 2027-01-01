-- Operation 114, seat B1 (wave 20, session 3): RATIONAL (EVENTUALLY PERIODIC) INDICES OF THE REPUNIT REDUCTION.
-- Repository mathematics only: elementary arithmetic on the repository's `digit3`, the repunit `Z_m` of
-- BX1RepunitReductionLaw, the digit-shift law of MY34 and the digit-congruence law of MY49.
-- Modular statements over Nat only; no 3-adic type.  Every theorem has a LABEL (NEW or RESTATEMENT).
-- CONTENTS:
--   §1 the square root of 64 in 1 + 9Z_3: uniqueness, t = 3^N - 8, Z(1/2) = -1, Z(-1/2) = -1/8, 4Z(-1/2) = -1/2;
--   §2 the period-1 tail family Z(c - 1/2) = -(Z_c + 1)/8: its exact modular identities and the quiet c = 0 path.
-- The consequence "for c >= 1 the value is a negative integer, hence loud" and the corrected positive family
-- W_d = 8 Z_d + 1 are proved on paper in reports/B1.md, NOT in this file (their Lean proofs were not finished).
-- THE TARGET IS NOT PROVED.  The sign in the seat brief is corrected in §2: the un-negated expression
-- (Z_c+1)/8 is NOT Z(c-1/2); it is the different positive family W_(c-1), whose only survivor in 0..3000 is d=0.
import ErdosTernary2
import MY34BackwardQuietLaw
import MY49QuietTilingLaw
import BX1RepunitReductionLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 0. The geometric tail S_r = 1 + 9 + ... + 9^(r-1) (the representative of -1/8) and the all-ones word R_n -/

/-- `S_r = 1 + 9 + ... + 9^(r-1)`, so `8 S_r + 1 = 9^r`: in Z_3, `S = -1/8`. -/
def op114_b1_S : Nat → Nat
  | 0 => 0
  | r + 1 => 9 * op114_b1_S r + 1

/-- `R_n = 1 + 3 + ... + 3^(n-1)`, so `2 R_n + 1 = 3^n`: the all-ones word of length n. -/
def op114_b1_R : Nat → Nat
  | 0 => 0
  | n + 1 => 3 * op114_b1_R n + 1

/-- `W_d = 8 Z_d + 1 = (Z_(d+1)+1)/8`: the corrected positive period-1 family. -/
def op114_b1_W : Nat → Nat
  | 0 => 1
  | d + 1 => 64 * op114_b1_W d - 7

-- LABEL: NEW (definitional)
theorem op114_b1_S_succ (r : Nat) : op114_b1_S (r + 1) = 9 * op114_b1_S r + 1 := rfl

-- LABEL: NEW (definitional)
theorem op114_b1_R_succ (n : Nat) : op114_b1_R (n + 1) = 3 * op114_b1_R n + 1 := rfl

-- LABEL: NEW (definitional)
theorem op114_b1_W_succ (d : Nat) : op114_b1_W (d + 1) = 64 * op114_b1_W d - 7 := rfl

-- LABEL: NEW (core Nat.pow_add; `64 = 4^3` and `4^(3m)=64^m` of BX1 are not needed)
theorem op114_b1_S_closed (r : Nat) : 8 * op114_b1_S r + 1 = 9 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [op114_b1_S_succ, show (9 : Nat) ^ (r + 1) = 9 * 9 ^ r from by rw [Nat.pow_succ]; ac_rfl]
      omega

-- LABEL: NEW (the recursion of R)
theorem op114_b1_R_closed (n : Nat) : 2 * op114_b1_R n + 1 = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [op114_b1_R_succ, show (3 : Nat) ^ (n + 1) = 3 * 3 ^ n from by rw [Nat.pow_succ]; ac_rfl]
      omega

-- LABEL: NEW (`2*(4*S_r)+1 = 9^r = 3^(2r) = 2*R_(2r)+1`)
theorem op114_b1_four_S (r : Nat) : 4 * op114_b1_S r = op114_b1_R (2 * r) := by
  have h1 : 2 * (4 * op114_b1_S r) + 1 = 9 ^ r := by
    have h := op114_b1_S_closed r; omega
  have h2 : 9 ^ r = 3 ^ (2 * r) := by
    rw [show (9 : Nat) = 3 ^ 2 from rfl]
    exact (Nat.pow_mul 3 2 r).symm
  have h3 := op114_b1_R_closed (2 * r)
  omega

/-- Every row below n of R_n is 1.
LABEL: NEW (the recursion + MY34 `op114_my34_digit_succ`). -/
-- LABEL: NEW (the recursion + MY34 op114_my34_digit_succ)
theorem op114_b1_R_digits (n : Nat) : ∀ q, q < n → digit3 (op114_b1_R n) q = 1 := by
  induction n with
  | zero => intro q hq; omega
  | succ n ih =>
      intro q hq
      match q with
      | 0 => show (3 * op114_b1_R n + 1) / 3 ^ 0 % 3 = 1
             rw [Nat.pow_zero, Nat.div_one, Nat.add_mod]
             have hz : 3 * op114_b1_R n % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 3 (op114_b1_R n))
             simp [hz]
      | q + 1 =>
          show gstDigit (3 * op114_b1_R n + 1) (q + 1) = 1
          rw [op114_my34_digit_succ q (3 * op114_b1_R n + 1)]
          have hd : (3 * op114_b1_R n + 1) / 3 = op114_b1_R n := by
            have h := Nat.add_mul_div_left 1 (op114_b1_R n) (show (0 : Nat) < 3 from by decide)
            have he : 1 + 3 * op114_b1_R n = 3 * op114_b1_R n + 1 := by omega
            rw [he] at h
            rw [show (1 : Nat) / 3 = 0 from Nat.div_eq_of_lt (by decide), Nat.zero_add] at h
            exact h
          rw [hd]
          exact ih q (by omega)

/-- The low rows of x % 3^n are the rows of x (a direct use of MY49's digit-congruence law).
LABEL: RESTATEMENT of MY49 `my49_digit3_congr`. -/
-- LABEL: RESTATEMENT of MY49 `my49_digit3_congr`
theorem op114_b1_digit_mod (x n q : Nat) (hq : q < n) : digit3 (x % 3 ^ n) q = digit3 x q :=
  my49_digit3_congr (x % 3 ^ n) x n q (Nat.mod_mod x (3 ^ n)) hq

/-- Rows below 2r of S_r alternate 1,0,1,0,...: S_r is the trit sequence 1,0,1,0,... of -1/8.
LABEL: NEW (the recursion + MY34 op114_my34_digit_succ). -/
-- LABEL: NEW (the recursion + MY34 op114_my34_digit_succ)
theorem op114_b1_S_digits (r : Nat) : ∀ q, q < 2 * r → digit3 (op114_b1_S r) q = if q % 2 = 0 then 1 else 0 := by
  induction r with
  | zero => intro q hq; omega
  | succ r ih =>
      intro q hq
      match q with
      | 0 => show (9 * op114_b1_S r + 1) / 3 ^ 0 % 3 = if 0 % 2 = 0 then 1 else 0
             rw [Nat.pow_zero, Nat.div_one, Nat.add_mod]
             have hz : 9 * op114_b1_S r % 3 = 0 := Nat.mod_eq_zero_of_dvd ⟨3 * op114_b1_S r, by omega⟩
             simp [hz]
      | 1 => show (9 * op114_b1_S r + 1) / 3 ^ 1 % 3 = if 1 % 2 = 0 then 1 else 0
             have h := Nat.add_mul_div_left 1 (3 * op114_b1_S r) (show (0 : Nat) < 3 from by decide)
             have he : 1 + 3 * (3 * op114_b1_S r) = 9 * op114_b1_S r + 1 := by omega
             rw [he] at h
             have hd : (9 * op114_b1_S r + 1) / 3 = 3 * op114_b1_S r := by
               rw [show (1 : Nat) / 3 = 0 from Nat.div_eq_of_lt (by decide), Nat.zero_add] at h
               exact h
             show ((9 * op114_b1_S r + 1) / 3 ^ 1) % 3 = _
             rw [show (3 : Nat) ^ 1 = 3 from rfl, hd]
             have hz : 3 * op114_b1_S r % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 3 (op114_b1_S r))
             simp [hz]
      | q + 2 =>
          show gstDigit (9 * op114_b1_S r + 1) (q + 2) = if (q + 2) % 2 = 0 then 1 else 0
          rw [op114_my34_digit_succ (q + 1) (9 * op114_b1_S r + 1)]
          have hd : (9 * op114_b1_S r + 1) / 3 = 3 * op114_b1_S r := by
            have h := Nat.add_mul_div_left 1 (3 * op114_b1_S r) (show (0 : Nat) < 3 from by decide)
            have he : 1 + 3 * (3 * op114_b1_S r) = 9 * op114_b1_S r + 1 := by omega
            rw [he] at h
            rw [show (1 : Nat) / 3 = 0 from Nat.div_eq_of_lt (by decide), Nat.zero_add] at h
            exact h
          rw [hd, op114_my34_digit_succ q (3 * op114_b1_S r), Nat.mul_div_cancel_left _ (show 0 < 3 from by decide)]
          show gstDigit (op114_b1_S r) q = _
          rw [show (q + 2) % 2 = q % 2 from by omega,
            show gstDigit (op114_b1_S r) q = digit3 (op114_b1_S r) q from rfl, ih q (by omega)]

/-- If `a ≡ 2 (mod 3)` and 3 divides `a*b`, then 3 divides b.
LABEL: NEW (elementary arithmetic). -/
-- LABEL: NEW (elementary arithmetic)
theorem op114_b1_three_dvd_right (a b : Nat) (ha : a % 3 = 2) (h : 3 ∣ a * b) : 3 ∣ b := by
  have hm : (a * b) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod, ha] at hm
  have hb := Nat.mod_lt b (show (0 : Nat) < 3 from by decide)
  rcases Nat.eq_zero_or_pos (b % 3) with h0 | hpos
  · exact Nat.dvd_of_mod_eq_zero h0
  · omega

/-- The power version used for the square root: if `a ≡ 2 (mod 3)` and `3^(N+1) | a*b`, then `3^(N+1) | b`.
LABEL: NEW (induction + op114_b1_three_dvd_right). -/
-- LABEL: NEW (induction + op114_b1_three_dvd_right)
theorem op114_b1_three_pow_dvd_right (N : Nat) (a b : Nat) (ha : a % 3 = 2) (h : 3 ^ (N + 1) ∣ a * b) :
    3 ^ (N + 1) ∣ b := by
  induction N with
  | zero =>
      -- REPAIR (lane run 53088487022): under Mathlib `3 ^ (0 + 1)` needs `Nat.zero_add` before `Nat.pow_one`.
      have h3 : 3 ∣ a * b := by simpa only [Nat.zero_add, Nat.pow_one] using h
      simpa only [Nat.zero_add, Nat.pow_one] using op114_b1_three_dvd_right a b ha h3
  | succ N ih =>
      have hN : 3 ^ (N + 1) ∣ a * b := by
        obtain ⟨k, hk⟩ := h
        refine ⟨3 * k, ?_⟩
        rw [show 3 ^ (N + 1) * (3 * k) = 3 ^ (N + 2) * k from by
          rw [show (3 : Nat) ^ (N + 2) = 3 ^ (N + 1) * 3 from Nat.pow_succ 3 (N + 1)]; ac_rfl]
        simpa only [Nat.add_assoc, show (1 : Nat) + 1 = 2 from rfl] using hk
      have hb := ih hN
      obtain ⟨c, hc⟩ := hb
      have hcan : 3 ^ (N + 2) ∣ 3 ^ (N + 1) * (a * c) := by
        rw [← show a * b = 3 ^ (N + 1) * (a * c) from by rw [hc]; ac_rfl]
        exact h
      have hdiv := Nat.dvd_of_mul_dvd_mul_left (show 0 < 3 ^ (N + 1) from Nat.pow_pos (by decide)) hcan
      have hc3 : 3 ∣ c := op114_b1_three_dvd_right a c ha hdiv
      obtain ⟨d, hd⟩ := hc3
      subst hc
      subst hd
      have heq : 3 ^ (N + 1) * (3 * d) = 3 ^ (N + 2) * d := by
        rw [show (3 : Nat) ^ (N + 2) = 3 ^ (N + 1) * 3 from Nat.pow_succ 3 (N + 1)]
        ac_rfl
      rw [heq]
      exact Nat.dvd_mul_right (3 ^ (N + 2)) d

/-- The all-2 word `3^L - 1`: every row below L is 2.
LABEL: NEW (elementary division; no use of MY16). -/
-- LABEL: NEW (elementary division)
theorem op114_b1_all_two_digits (L : Nat) : ∀ q, q < L → digit3 (3 ^ L - 1) q = 2 := by
  intro q hq
  obtain ⟨r, hr⟩ : ∃ r, L = q + (r + 1) := ⟨L - q - 1, by omega⟩
  subst L
  have hp : 3 ^ (q + (r + 1)) = 3 ^ q * 3 ^ (r + 1) := Nat.pow_add 3 q (r + 1)
  show (3 ^ (q + (r + 1)) - 1) / 3 ^ q % 3 = 2
  rw [hp]
  have he : 3 ^ q * 3 ^ (r + 1) - 1 = (3 ^ q - 1) + 3 ^ q * (3 ^ (r + 1) - 1) := by
    have hA : 1 ≤ 3 ^ q := Nat.one_le_pow _ _ (by decide)
    have hB : 1 ≤ 3 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
    have hprod : 1 ≤ 3 ^ q * 3 ^ (r + 1) := by rw [← hp]; exact Nat.one_le_pow _ _ (by decide)
    have hle : 3 ^ q ≤ 3 ^ q * 3 ^ (r + 1) := by
      calc 3 ^ q = 3 ^ q * 1 := (Nat.mul_one _).symm
        _ ≤ 3 ^ q * 3 ^ (r + 1) := Nat.mul_le_mul (Nat.le_refl _) hB
    have hadd : (3 ^ q - 1) + 3 ^ q * (3 ^ (r + 1) - 1) + 1 = 3 ^ q * 3 ^ (r + 1) := by
      rw [Nat.mul_sub]; omega
    omega
  rw [he, Nat.add_mul_div_left _ _ (Nat.pow_pos (show (0 : Nat) < 3 from by decide)),
    Nat.div_eq_of_lt (Nat.sub_lt (Nat.pow_pos (show (0 : Nat) < 3 from by decide)) (by decide)),
    Nat.zero_add]
  rw [show (3 : Nat) ^ (r + 1) = 3 * 3 ^ r from by rw [Nat.pow_succ]; ac_rfl]
  have hC : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by decide)
  omega

/-- For N ≥ 4, `u = 3^N - 8` is the square root of 64 in the class `1 (mod 9)`.
LABEL: NEW (elementary modular arithmetic). -/
-- LABEL: NEW (elementary modular arithmetic)
theorem op114_b1_sqrt_exists (N : Nat) (hN : 4 ≤ N) :
    (3 ^ N - 8) * (3 ^ N - 8) % 3 ^ N = 64 % 3 ^ N ∧ (3 ^ N - 8) % 9 = 1 ∧ 3 ^ N - 8 < 3 ^ N := by
  have hM : 81 ≤ 3 ^ N := by
    have h := Nat.pow_le_pow_right (show 0 < 3 from by decide) hN
    have h81 : (3 : Nat) ^ 4 = 81 := rfl
    omega
  have hpos : 1 ≤ 3 ^ N := by omega
  have hadd : (3 ^ N - 8) * (3 ^ N - 8) + 16 * 3 ^ N = 3 ^ N * 3 ^ N + 64 := by
    have hM16 : 16 * 3 ^ N ≤ 3 ^ N * 3 ^ N :=
      Nat.mul_le_mul (show 16 ≤ 3 ^ N from by omega) (show 3 ^ N ≤ 3 ^ N from by omega)
    rw [Nat.mul_sub, Nat.sub_mul, Nat.sub_mul, Nat.mul_comm 8 (3 ^ N)]
    omega
  have hmod : 16 * 3 ^ N % 3 ^ N = 0 := Nat.mod_eq_zero_of_dvd ⟨16, by ac_rfl⟩
  have hmodM : 3 ^ N * 3 ^ N % 3 ^ N = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right (3 ^ N) (3 ^ N))
  have h64 : 64 % 3 ^ N = 64 := Nat.mod_eq_of_lt (by omega)
  have hsq : (3 ^ N - 8) * (3 ^ N - 8) % 3 ^ N = 64 % 3 ^ N := by
    have h := congrArg (fun x => x % 3 ^ N) hadd
    have hL : ((3 ^ N - 8) * (3 ^ N - 8) + 16 * 3 ^ N) % 3 ^ N =
        (3 ^ N - 8) * (3 ^ N - 8) % 3 ^ N := by
      rw [Nat.add_mod, hmod, Nat.add_zero, Nat.mod_mod]
    have hR : (3 ^ N * 3 ^ N + 64) % 3 ^ N = 64 % 3 ^ N := by
      rw [Nat.add_mod, hmodM, Nat.zero_add, Nat.mod_mod]
    rw [hL, hR] at h
    exact h
  have h9pow : 3 ^ N = 9 * 3 ^ (N - 2) := by
    obtain ⟨L, hL⟩ : ∃ L, N = L + 2 := ⟨N - 2, by omega⟩
    subst N
    rw [Nat.add_sub_cancel, Nat.pow_add, show (3 : Nat) ^ 2 = 9 from rfl]
    ac_rfl
  have hu : 3 ^ N - 8 = 1 + 9 * (3 ^ (N - 2) - 1) := by omega
  have hmod9 : (3 ^ N - 8) % 9 = 1 := by
    rw [hu, Nat.add_mod]
    have hz : 9 * (3 ^ (N - 2) - 1) % 9 = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 9 (3 ^ (N - 2) - 1))
    omega
  exact ⟨hsq, hmod9, by omega⟩

/-- UNIQUENESS OF THE SQUARE ROOT IN `1 + 9Z_3`: for N ≥ 4 the only `t < 3^N` with `t*t ≡ 64` and `t ≡ 1 (mod 9)`
is `3^N - 8` (the representative of -8).
LABEL: NEW (factorization `(t-8)(t+8)` + op114_b1_three_pow_dvd_right). -/
-- LABEL: NEW (factorization + op114_b1_three_pow_dvd_right)
theorem op114_b1_sqrt_unique (N : Nat) (hN : 4 ≤ N) (t : Nat) (ht : t < 3 ^ N)
    (hs : t * t % 3 ^ N = 64 % 3 ^ N) (h9 : t % 9 = 1) : t = 3 ^ N - 8 := by
  have hM : 81 ≤ 3 ^ N := by
    have h := Nat.pow_le_pow_right (show 0 < 3 from by decide) hN
    have h81 : (3 : Nat) ^ 4 = 81 := rfl
    omega
  have h64 : 64 % 3 ^ N = 64 := Nat.mod_eq_of_lt (by omega)
  rw [h64] at hs
  have hdvd : 3 ^ N ∣ t * t - 64 := by
    have hd := Nat.dvd_sub_mod (n := 3 ^ N) (t * t)
    rw [hs] at hd
    exact hd
  have ht8 : 8 ≤ t := by
    rcases Nat.lt_or_ge t 8 with h | h
    · have hmul : t * t ≤ 49 := Nat.mul_le_mul (show t ≤ 7 from by omega) (show t ≤ 7 from by omega)
      have hmodt : t * t % 3 ^ N = t * t := Nat.mod_eq_of_lt (by omega)
      omega
    · omega
  have htt : 8 * 8 ≤ t * t := Nat.mul_le_mul (show 8 ≤ t from by omega) (show 8 ≤ t from by omega)
  have hfactor : t * t - 64 = (t - 8) * (t + 8) := by
    have h8t : 8 * t ≤ t * t := Nat.mul_le_mul (show 8 ≤ t from by omega) (show t ≤ t from by omega)
    have h64 : 64 ≤ 8 * t := Nat.mul_le_mul (show 8 ≤ 8 from by omega) (show 8 ≤ t from by omega)
    rw [Nat.mul_add, Nat.sub_mul, Nat.sub_mul]
    omega
  rw [hfactor] at hdvd
  have ht3 : t % 3 = 1 := by
    have h := Nat.mod_mod_of_dvd t (show 3 ∣ 9 from by decide)
    rw [h9] at h
    exact h.symm
  have ha : (t - 8) % 3 = 2 := by
    have had := Nat.add_mod 8 (t - 8) 3
    rw [show 8 + (t - 8) = t from by omega, ht3] at had
    omega
  have hplus : 3 ^ N ∣ t + 8 := by
    have hN1 : N - 1 + 1 = N := by omega
    rw [← hN1] at hdvd
    simpa only [hN1] using op114_b1_three_pow_dvd_right (N - 1) (t - 8) (t + 8) ha hdvd
  obtain ⟨k, hk⟩ := hplus
  have hk1 : k = 1 := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · have hk0 : t + 8 = 0 := by rw [h0] at hk; simp at hk
      omega
    · rcases Nat.lt_or_ge k 2 with h1 | h2
      · omega
      · have hkM : 2 * 3 ^ N ≤ t + 8 := by
          rw [hk, Nat.mul_comm (3 ^ N) k]
          exact Nat.mul_le_mul_right (3 ^ N) (show 2 ≤ k from by omega)
        omega
  rw [hk1] at hk
  have hk2 : t + 8 = 3 ^ N := by simpa using hk
  omega

/-- `Z(1/2) = (t-1)/9` with `t = 3^N - 8`: exactly `3^(N-2) - 1`, the all-2 word, to N-2 rows.
LABEL: NEW (op114_b1_sqrt_unique + op114_b1_all_two_digits). -/
-- LABEL: NEW (op114_b1_sqrt_unique + op114_b1_all_two_digits)
theorem op114_b1_Z_half_plus (N : Nat) (hN : 4 ≤ N) :
    (3 ^ N - 8 - 1) / 9 % 3 ^ (N - 2) = 3 ^ (N - 2) - 1 ∧
      ∀ q, q < N - 2 → digit3 ((3 ^ N - 8 - 1) / 9 % 3 ^ (N - 2)) q = 2 := by
  have hM : 3 ^ N = 9 * 3 ^ (N - 2) := by
    obtain ⟨L, hL⟩ : ∃ L, N = L + 2 := ⟨N - 2, by omega⟩
    subst N
    rw [Nat.add_sub_cancel, Nat.pow_add, show (3 : Nat) ^ 2 = 9 from rfl]; ac_rfl
  have hpos : 1 ≤ 3 ^ (N - 2) := Nat.one_le_pow _ _ (by decide)
  have hdiv : (3 ^ N - 8 - 1) / 9 = 3 ^ (N - 2) - 1 := by
    apply Nat.div_eq_of_eq_mul_right (show 0 < 9 from by decide)
    omega
  rw [hdiv]
  have hlt : 3 ^ (N - 2) - 1 < 3 ^ (N - 2) := Nat.sub_lt (by omega) (by omega)
  refine ⟨Nat.mod_eq_of_lt hlt, fun q hq => ?_⟩
  rw [Nat.mod_eq_of_lt hlt]
  exact op114_b1_all_two_digits _ q hq

/-- The inverse class: `t * S_N ≡ 1 (mod 3^N)`, where `S_N` is the representative of `-1/8`.
LABEL: NEW (op114_b1_S_closed; `t + 8 = 3^N`). -/
-- LABEL: NEW (op114_b1_S_closed)
theorem op114_b1_sqrt_inv (N : Nat) (hN : 4 ≤ N) : (3 ^ N - 8) * op114_b1_S N % 3 ^ N = 1 := by
  have hS := op114_b1_S_closed N
  have hM : 9 ^ N = 3 ^ N * 3 ^ N := by
    rw [show (9 : Nat) = 3 * 3 from rfl, Nat.mul_pow]
  rw [hM] at hS
  have hprod : 3 ^ N * op114_b1_S N = (3 ^ N - 8) * op114_b1_S N + 8 * op114_b1_S N := by
    have hpos : 8 ≤ 3 ^ N := by
      have h := Nat.pow_le_pow_right (show 0 < 3 from by decide) hN
      have h81 : (3 : Nat) ^ 4 = 81 := rfl
      omega
    calc 3 ^ N * op114_b1_S N = ((3 ^ N - 8) + 8) * op114_b1_S N := by rw [Nat.sub_add_cancel hpos]
      _ = (3 ^ N - 8) * op114_b1_S N + 8 * op114_b1_S N := Nat.add_mul _ _ _
  have hkey : (3 ^ N - 8) * op114_b1_S N + 3 ^ N * 3 ^ N = 3 ^ N * op114_b1_S N + 1 := by
    omega
  have hm := Nat.mul_mod (3 ^ N - 8) (op114_b1_S N) (3 ^ N)
  have h0 : 3 ^ N * 3 ^ N % 3 ^ N = 0 := Nat.mul_mod_right _ _
  have h1 : (3 ^ N * op114_b1_S N + 1) % 3 ^ N = 1 := by
    rw [Nat.add_mod]
    have hz : 3 ^ N * op114_b1_S N % 3 ^ N = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right (3 ^ N) (op114_b1_S N))
    rw [hz, Nat.zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by
      have h := Nat.pow_le_pow_right (show 0 < 3 from by decide) hN
      have h81 : (3 : Nat) ^ 4 = 81 := rfl
      omega)
  have := congrArg (fun x => x % 3 ^ N) hkey
  rw [Nat.add_mod, Nat.add_mod, h0, h1] at this
  simpa only [Nat.zero_add, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] using this

/-- `Z(-1/2) = (t⁻¹ - 1)/9 = -1/8`: rows alternate 1,0,1,0,...; and `4 Z(-1/2) = -1/2`: every row is 1.
LABEL: NEW (op114_b1_sqrt_inv + op114_b1_S_digits + op114_b1_R_digits). -/
-- LABEL: NEW (op114_b1_sqrt_inv + the word laws of §0)
theorem op114_b1_Z_half_minus (N : Nat) (hN : 4 ≤ N) :
    (op114_b1_S N - 1) / 9 % 3 ^ (N - 2) = op114_b1_S (N - 1) % 3 ^ (N - 2) ∧
      (∀ q, q < N - 2 → digit3 ((op114_b1_S N - 1) / 9 % 3 ^ (N - 2)) q = if q % 2 = 0 then 1 else 0) ∧
      (∀ q, q < N - 2 → digit3 (4 * ((op114_b1_S N - 1) / 9) % 3 ^ (N - 2)) q = 1) := by
  obtain ⟨L, hL⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  subst N
  have hdiv : (op114_b1_S (L + 1) - 1) / 9 = op114_b1_S L := by
    rw [op114_b1_S_succ]
    apply Nat.div_eq_of_eq_mul_right (show 0 < 9 from by decide)
    omega
  have hpos : 1 ≤ 3 ^ (L + 1 - 2) := Nat.one_le_pow _ _ (by decide)
  have hmod : 4 * op114_b1_S L % 3 ^ (L + 1 - 2) = op114_b1_R (2 * L) % 3 ^ (L + 1 - 2) := by
    rw [← op114_b1_four_S]
  refine ⟨by simp only [hdiv, Nat.add_sub_cancel], ?_, ?_⟩
  · intro q hq
    rw [hdiv, op114_b1_digit_mod _ _ q (by omega), op114_b1_S_digits L q (by omega)]
  · intro q hq
    have hfour : 4 * ((op114_b1_S (L + 1) - 1) / 9) % 3 ^ (L + 1 - 2) =
        op114_b1_R (2 * L) % 3 ^ (L + 1 - 2) := by
      rw [hdiv, op114_b1_four_S]
    rw [hfour, op114_b1_digit_mod _ _ q (by omega), op114_b1_R_digits _ q (by omega)]

/-- The modular negative: `W * (M^2 - 1) ≡ -W (mod M)` for every M ≥ 1.
LABEL: NEW (elementary arithmetic; no subtraction lemma for `%` is assumed). -/
-- LABEL: NEW (elementary arithmetic)
theorem op114_b1_neg_mul (W M : Nat) (hM : 1 ≤ M) : W * (M * M - 1) % M = (M - W % M) % M := by
  have hM2 : 1 ≤ M * M := by
    have h := Nat.mul_le_mul (show 1 ≤ M from by omega) (show 1 ≤ M from by omega)
    omega
  have hle : W ≤ W * (M * M) := by
    calc W = W * 1 := (Nat.mul_one _).symm
      _ ≤ W * (M * M) := Nat.mul_le_mul (Nat.le_refl W) hM2
  have hA : W * (M * M - 1) + W = W * (M * M) := by
    rw [Nat.mul_sub]; omega
  have hsub : M ∣ W - W % M := Nat.dvd_sub_mod (n := M) W
  have hdvd : M ∣ W * (M * M - 1) + W % M := by
    have heq : W * (M * M - 1) + W % M = W * (M * M) - (W - W % M) := by
      have hmod : W % M ≤ W := Nat.mod_le W M
      calc W * (M * M - 1) + W % M = (W * (M * M - 1) + W) - W + W % M := by omega
        _ = W * (M * M) - W + W % M := by rw [hA]
        _ = W * (M * M) - (W - W % M) := by omega
    rw [heq]
    have hd2 : M ∣ W * (M * M) := by
      rw [show W * (M * M) = M * (W * M) from by ac_rfl]
      exact Nat.dvd_mul_right M (W * M)
    exact Nat.dvd_sub hd2 hsub
  have hs := Nat.dvd_sub_mod (n := M) (W * (M * M - 1))
  have hsum : M ∣ W * (M * M - 1) % M + W % M := by
    have heq : W * (M * M - 1) + W % M - (W * (M * M - 1) - W * (M * M - 1) % M) =
        W * (M * M - 1) % M + W % M := by
      have := Nat.mod_le (W * (M * M - 1)) M
      omega
    rw [← heq]
    exact Nat.dvd_sub hdvd hs
  have hltM : W % M < M := Nat.mod_lt W (by omega)
  have hltA : W * (M * M - 1) % M < M := Nat.mod_lt _ (by omega)
  obtain ⟨k, hk⟩ := hsum
  have hk01 : k = 0 ∨ k = 1 := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · omega
    · rcases Nat.lt_or_ge k 2 with h1 | h2
      · omega
      · exfalso
        have hge : 2 * M ≤ M * k := by
          have h1 : 2 * M ≤ k * M := Nat.mul_le_mul_right M (show 2 ≤ k from by omega)
          rw [Nat.mul_comm k M] at h1
          exact h1
        have hlt : W * (M * M - 1) % M + W % M < 2 * M := by omega
        omega
  rcases Nat.eq_zero_or_pos (W % M) with hr0 | hrpos
  · rcases hk01 with h0 | h1
    · rw [h0] at hk
      simp only [Nat.mul_zero] at hk
      have hz : W * (M * M - 1) % M = 0 := by omega
      rw [hr0, Nat.sub_zero, Nat.mod_self, hz]
    · rw [h1] at hk
      omega
  · rcases hk01 with h0 | h1
    · rw [h0] at hk
      simp only [Nat.mul_zero] at hk
      omega
    · rw [h1] at hk
      have hrt : M - W % M < M := by omega
      rw [Nat.mod_eq_of_lt hrt]
      omega

/-- The period-1 tail value `Z(c - 1/2) = -(Z_c+1)/8`, as a residue modulo `3^N`: `-(Z_c+1)/8 = (Z_c+1)*S_N`.
LABEL: NEW (definitional; S_N is the representative of -1/8). -/
def op114_b1_Zhalf (c N : Nat) : Nat := ((op114_bx1_Z c + 1) * op114_b1_S N) % 3 ^ N

/-- The value `4 * Z(c - 1/2)`, as a residue modulo `3^N`. -/
def op114_b1_FourZhalf (c N : Nat) : Nat := ((op114_bx1_Z c + 1) * (4 * op114_b1_S N)) % 3 ^ N

-- LABEL: NEW (the recursions of W and Z)
theorem op114_b1_W_eq (d : Nat) : op114_b1_W d = 8 * op114_bx1_Z d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [op114_b1_W_succ, op114_bx1_Z_succ, ih]
      omega

-- LABEL: NEW (op114_b1_W_eq + op114_b1_neg_mul)
theorem op114_b1_Zhalf_eq (c N : Nat) (hc : 1 ≤ c) :
    op114_b1_Zhalf c N = (3 ^ N - op114_b1_W (c - 1) % 3 ^ N) % 3 ^ N := by
  have hz : op114_bx1_Z c + 1 = 8 * op114_b1_W (c - 1) := by
    obtain ⟨d, hd⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    subst c
    rw [op114_bx1_Z_succ, op114_b1_W_eq]
    simp only [Nat.add_sub_cancel]
    omega
  have hs := op114_b1_S_closed N
  have hM : 9 ^ N = 3 ^ N * 3 ^ N := by
    rw [show (9 : Nat) = 3 * 3 from rfl, Nat.mul_pow]
  rw [hM] at hs
  have hM2 : 1 ≤ 3 ^ N * 3 ^ N := by
    have h := Nat.mul_le_mul (show 1 ≤ 3 ^ N from Nat.one_le_pow _ _ (by decide))
      (show 1 ≤ 3 ^ N from Nat.one_le_pow _ _ (by decide))
    omega
  have hSq : 8 * op114_b1_S N = 3 ^ N * 3 ^ N - 1 := by omega
  have heq : (op114_bx1_Z c + 1) * op114_b1_S N = op114_b1_W (c - 1) * (3 ^ N * 3 ^ N - 1) := by
    rw [hz, show 8 * op114_b1_W (c - 1) * op114_b1_S N = op114_b1_W (c - 1) * (8 * op114_b1_S N) from by ac_rfl, hSq]
  unfold op114_b1_Zhalf
  rw [heq]
  exact op114_b1_neg_mul _ _ (Nat.one_le_pow _ _ (by decide))

-- LABEL: NEW (op114_b1_W_eq + op114_b1_neg_mul)
theorem op114_b1_FourZhalf_eq (c N : Nat) (hc : 1 ≤ c) :
    op114_b1_FourZhalf c N = (3 ^ N - (4 * op114_b1_W (c - 1)) % 3 ^ N) % 3 ^ N := by
  have hz : op114_bx1_Z c + 1 = 8 * op114_b1_W (c - 1) := by
    obtain ⟨d, hd⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    subst c
    rw [op114_bx1_Z_succ, op114_b1_W_eq]
    simp only [Nat.add_sub_cancel]
    omega
  have hs := op114_b1_S_closed N
  have hM : 9 ^ N = 3 ^ N * 3 ^ N := by
    rw [show (9 : Nat) = 3 * 3 from rfl, Nat.mul_pow]
  rw [hM] at hs
  have hM2 : 1 ≤ 3 ^ N * 3 ^ N := by
    have h := Nat.mul_le_mul (show 1 ≤ 3 ^ N from Nat.one_le_pow _ _ (by decide))
      (show 1 ≤ 3 ^ N from Nat.one_le_pow _ _ (by decide))
    omega
  have hSq : 8 * op114_b1_S N = 3 ^ N * 3 ^ N - 1 := by omega
  have heq : (op114_bx1_Z c + 1) * (4 * op114_b1_S N) =
      4 * op114_b1_W (c - 1) * (3 ^ N * 3 ^ N - 1) := by
    rw [hz]
    have hmove : 8 * op114_b1_W (c - 1) * (4 * op114_b1_S N) =
        4 * op114_b1_W (c - 1) * (8 * op114_b1_S N) := by ac_rfl
    rw [hmove, hSq]
  unfold op114_b1_FourZhalf
  rw [heq]
  exact op114_b1_neg_mul _ _ (Nat.one_le_pow _ _ (by decide))

/-- At c = 0 the family is the quiet path: Z(-1/2) alternates 1,0 and 4Z(-1/2) is all 1.
LABEL: NEW (op114_b1_S_digits, op114_b1_R_digits, op114_b1_digit_mod). -/
-- LABEL: NEW (op114_b1_S_digits, op114_b1_R_digits)
theorem op114_b1_Zhalf_zero (N : Nat) :
    (∀ q, q < N → digit3 (op114_b1_Zhalf 0 N) q = if q % 2 = 0 then 1 else 0) ∧
      (∀ q, q < N → digit3 (op114_b1_FourZhalf 0 N) q = 1) := by
  have hz : op114_bx1_Z 0 + 1 = 1 := by decide
  constructor
  · intro q hq
    unfold op114_b1_Zhalf
    rw [hz, Nat.one_mul, op114_b1_digit_mod _ _ q hq, op114_b1_S_digits N q (by omega)]
  · intro q hq
    unfold op114_b1_FourZhalf
    rw [hz, Nat.one_mul, op114_b1_four_S, op114_b1_digit_mod _ _ q hq, op114_b1_R_digits _ q (by omega)]
