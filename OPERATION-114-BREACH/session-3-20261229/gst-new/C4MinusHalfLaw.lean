import ErdosTernary2
import MY49QuietTilingLaw
import BX1RepunitReductionLaw
import B2SpineLaw
import SZ2QuietPassLaw
import MY11CardinalChainLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! # C4 (wave 20, session 3): THE MINUS-HALF PATH AND ITS NEIGHBOURHOOD — exact first-2 rows, and the ball law.

Repository mathematics only (GST framework): the repunit state `Z_m` of BX1RepunitReductionLaw (`Z_0 = 0`,
`Z_(m+1) = 64 Z_m + 7`, `9 Z_m + 1 = 64^m`), its odometer law, lift-digits law, isometry, two-lifts law and survivor
count `2^r` (BX1 §3–5), the counting primitives and digit lemmas of SZ2QuietPassLaw, the digit congruence
`my49_digit3_congr` of MY49, `op114_my34_digit_succ` of MY34 and the residue lemmas of MY11CardinalChainLaw.
The valuation identity `3^(r+2) ∣ 8^(3^r) + 1` is A4's `op114_a4_pow_two_pow_three_dvd` (wave 20), reproved here.
Every theorem is preceded by a `-- LABEL:` line (RESTATEMENT of the repository theorem it combines, or NEW).
Tactics: exact, apply, refine, obtain, induction, rw, simp only (core lemmas), omega, decide on closed numerals
(the numerals are `8 ^ 27` and `3 ^ 10`, far below the limit).  No sorry / admit / axiom / native_decide / set_option.

CONTENTS (digits are LSB-indexed, `digit3 x q = x / 3^q % 3`; `sz2QuietBelow x n` = no digit 2 in rows `0..n-1`):
  §0 the words `S_j = 1010…` (`8 S_j + 1 = 9^j`) and `mr r = (3^r − 1)/2 = 111…1` (`2 mr r + 1 = 3^r`)
  §1 THE MINUS-HALF PATH: `8 Z_(mr r) + 1 = 3^r · c_r` with `c_r = (8^(3^r) + 1)/3^(r+2)` (A4's identity);
     `Z_(mr r) ≡ −1/8` and `4 Z_(mr r) ≡ −1/2 (mod 3^r)`: QUIET BELOW ROW r IN BOTH TREES
  §2 THE BALL LAW: every class `m ≡ mr r (mod 3^r)` is a survivor of both trees at depth r
  §3 THE NEIGHBOURHOOD ROW LAW: for such m and `k < r`, `digit_k (4 Z_m) = digit_k m` and
     `digit_k Z_m = digit_k m` (k even) / `digit_k m + 2 mod 3` (k odd); the exact criterion for `first2 = k`
  §4 THE EXACT FIRST-2 ROW ON THE PATH: the recursion of `c_r`, its stability, and
     `Z_(mr r)`: rows r..r+4 = `00102` (r even) / `20011` (r odd);  `4 Z_(mr r)`: rows r..r+4 = `00112`
  §5 THE BALL COUNT: of the `3^c` classes within `3^−(R−c)` of −1/2 exactly `2^c` survive to depth R (both trees);
     the other `2^R − 2^c` survivors are outside: the tree is NOT a spiral around −1/2
  §6 the surviving lifts at the path node: `{0, 1}` (A, even r), `{1, 2}` (A, odd r), `{0, 1}` (B); the lift closest
     to −1/2 (`t = 1`, the path) always survives

THE TARGET (every `4^K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE: the minus-half path is one explicit
infinite path of each tree; its integer points `mr r ≈ 3^r/2` die at row r (odd r) or r + 4 (even r), a logarithmic
first-2 row, and §5 shows that the fraction of depth-R survivors within `3^−(R−c)` of −1/2 is exactly `2^−(R−c)`. -/

/-! ## 0. The two words -/

/-- The alternating word `S_j = 1010…1` (j ones at even rows): `8 S_j + 1 = 9^j`, so `S_j ≡ −1/8 (mod 3^r)` for `2j ≥ r`.
LABEL: NEW (definitional; the recursion of B1 `op114_b1_S`). -/
-- LABEL: NEW (definitional)
def op114_c4_S : Nat → Nat
  | 0 => 0
  | j + 1 => 9 * op114_c4_S j + 1

/-- The all-ones word `mr r = (3^r − 1)/2` (r ones): `2 mr r + 1 = 3^r`; the index of the minus-half path.
LABEL: NEW (definitional; B1 `op114_b1_R`). -/
-- LABEL: NEW (definitional)
def op114_c4_mr : Nat → Nat
  | 0 => 0
  | r + 1 => 3 * op114_c4_mr r + 1

-- LABEL: NEW (definitional)
theorem op114_c4_S_succ (j : Nat) : op114_c4_S (j + 1) = 9 * op114_c4_S j + 1 := rfl

-- LABEL: NEW (definitional)
theorem op114_c4_mr_succ (r : Nat) : op114_c4_mr (r + 1) = 3 * op114_c4_mr r + 1 := rfl

/-- `8 S_j + 1 = 9^j`.
LABEL: RESTATEMENT of B1 `op114_b1_S_closed`. -/
-- LABEL: RESTATEMENT of B1 op114_b1_S_closed
theorem op114_c4_S_closed (j : Nat) : 8 * op114_c4_S j + 1 = 9 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
      rw [op114_c4_S_succ, Nat.pow_succ, Nat.mul_comm (9 ^ j) 9]
      omega

/-- `2 mr r + 1 = 3^r`.
LABEL: RESTATEMENT of B1 `op114_b1_R_closed`. -/
-- LABEL: RESTATEMENT of B1 op114_b1_R_closed
theorem op114_c4_mr_closed (r : Nat) : 2 * op114_c4_mr r + 1 = 3 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
      rw [op114_c4_mr_succ, Nat.pow_succ, Nat.mul_comm (3 ^ r) 3]
      omega

/-- `mr r < 3^r`.
LABEL: NEW (op114_c4_mr_closed). -/
-- LABEL: NEW (op114_c4_mr_closed)
theorem op114_c4_mr_lt (r : Nat) : op114_c4_mr r < 3 ^ r := by
  have h := op114_c4_mr_closed r
  omega

/-- `digit3 x (p + 1) = digit3 (x / 3) p` (the same definition as MY34's `gstDigit`).
LABEL: RESTATEMENT of MY34 `op114_my34_digit_succ` (definitional). -/
-- LABEL: RESTATEMENT of MY34 op114_my34_digit_succ
theorem op114_c4_digit_succ (p x : Nat) : digit3 x (p + 1) = digit3 (x / 3) p := op114_my34_digit_succ p x

/-- The rows of the alternating word: `digit_q (S_j) = 1` if `q` is even, `0` if `q` is odd, for `q < 2 j`.
LABEL: RESTATEMENT of B1 `op114_b1_S_digits` (via MY34 `op114_my34_digit_succ`). -/
-- LABEL: RESTATEMENT of B1 op114_b1_S_digits
theorem op114_c4_S_digits (j : Nat) : ∀ q, q < 2 * j → digit3 (op114_c4_S j) q = if q % 2 = 0 then 1 else 0 := by
  induction j with
  | zero => intro q hq; omega
  | succ j ih =>
      intro q hq
      rw [op114_c4_S_succ]
      have h1 : (9 * op114_c4_S j + 1) / 3 = 3 * op114_c4_S j := by omega
      have h2 : (3 * op114_c4_S j) / 3 = op114_c4_S j := by omega
      match q with
      | 0 =>
          show (9 * op114_c4_S j + 1) / 3 ^ 0 % 3 = 1
          rw [Nat.pow_zero, Nat.div_one]
          omega
      | q + 1 =>
          show digit3 (9 * op114_c4_S j + 1) (q + 1) = _
          rw [op114_c4_digit_succ q (9 * op114_c4_S j + 1), h1]
          match q with
          | 0 =>
              show (3 * op114_c4_S j) / 3 ^ 0 % 3 = 0
              rw [Nat.pow_zero, Nat.div_one]
              exact Nat.mul_mod_right _ _
          | q + 1 =>
              show digit3 (3 * op114_c4_S j) (q + 1) = _
              have hpar : (q + 1 + 1) % 2 = q % 2 := by omega
              rw [op114_c4_digit_succ q (3 * op114_c4_S j), h2, ih q (by omega), hpar]

/-- The rows of the all-ones word: `digit_q (mr r) = 1` for `q < r`.
LABEL: RESTATEMENT of B1 `op114_b1_R_digits` (via MY34 `op114_my34_digit_succ`). -/
-- LABEL: RESTATEMENT of B1 op114_b1_R_digits
theorem op114_c4_mr_digits (r : Nat) : ∀ q, q < r → digit3 (op114_c4_mr r) q = 1 := by
  induction r with
  | zero => intro q hq; omega
  | succ r ih =>
      intro q hq
      rw [op114_c4_mr_succ]
      have h1 : (3 * op114_c4_mr r + 1) / 3 = op114_c4_mr r := by omega
      match q with
      | 0 =>
          show (3 * op114_c4_mr r + 1) / 3 ^ 0 % 3 = 1
          rw [Nat.pow_zero, Nat.div_one]
          omega
      | q + 1 =>
          show digit3 (3 * op114_c4_mr r + 1) (q + 1) = 1
          rw [op114_c4_digit_succ q (3 * op114_c4_mr r + 1), h1, ih q (by omega)]

/-! ## 1. The minus-half path: `8 Z_(mr r) + 1 = 3^r · c_r` and quietness below row r -/

/-- `8 · (a % M) % M = 8 · a % M`: residues may be multiplied by a constant.
LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem op114_c4_mul_mod_res (k a M : Nat) : k * (a % M) % M = k * a % M := by
  calc k * (a % M) % M = (k % M * ((a % M) % M)) % M := Nat.mul_mod _ _ _
    _ = (k % M * (a % M)) % M := by rw [Nat.mod_mod]
    _ = k * a % M := (Nat.mul_mod _ _ _).symm

/-- Unit cancellation for the unit 8 (MY11's method): `8 x ≡ 8 y (mod 3^L) → x ≡ y (mod 3^L)`.
LABEL: NEW (MY11 `op114_my11_res_eq_of_dvd_sub` + core `Nat.Coprime.dvd_of_dvd_mul_left`). -/
-- LABEL: NEW (MY11 op114_my11_res_eq_of_dvd_sub)
theorem op114_c4_unit_cancel_eight (L x y : Nat) (h : 8 * x % 3 ^ L = 8 * y % 3 ^ L) : x % 3 ^ L = y % 3 ^ L := by
  have hcop : (3 ^ L).Coprime (8 : Nat) := Nat.Coprime.pow L 3 (by decide : Nat.Coprime 3 2)
  have hpos : 0 < 3 ^ L := Nat.pow_pos (by decide)
  have key : ∀ x y, 8 * x % 3 ^ L = 8 * y % 3 ^ L → y % 3 ^ L ≤ x % 3 ^ L → x % 3 ^ L = y % 3 ^ L := by
    intro x y h hle
    have hprod : x % 3 ^ L * 8 % 3 ^ L = y % 3 ^ L * 8 % 3 ^ L := by
      rw [Nat.mul_comm (x % 3 ^ L) 8, Nat.mul_comm (y % 3 ^ L) 8, op114_c4_mul_mod_res 8,
        op114_c4_mul_mod_res 8, h]
    have hle8 : y % 3 ^ L * 8 ≤ x % 3 ^ L * 8 := Nat.mul_le_mul_right 8 hle
    have hd : 3 ^ L ∣ x % 3 ^ L * 8 - y % 3 ^ L * 8 :=
      op114_my11_dvd_sub_of_mod (3 ^ L) (x % 3 ^ L * 8) (y % 3 ^ L * 8) hpos hle8 hprod
    have hd' : 3 ^ L ∣ (x % 3 ^ L - y % 3 ^ L) * 8 := by rw [Nat.sub_mul]; exact hd
    rw [Nat.mul_comm] at hd'
    have hres := op114_my11_res_eq_of_dvd_sub (3 ^ L) (x % 3 ^ L) (y % 3 ^ L) hle
      (Nat.Coprime.dvd_of_dvd_mul_left hcop hd')
    rw [Nat.mod_mod, Nat.mod_mod] at hres
    exact hres
  rcases Nat.le_total (y % 3 ^ L) (x % 3 ^ L) with hle | hle
  · exact key x y h hle
  · exact (key y x h.symm hle).symm

/-- The socket constant of the minus-half path: `c_r = (8^(3^r) + 1) / 3^(r+2)` (`c_0 = 1, c_1 = 19, c_2 = 1657009, …`).
LABEL: NEW (definitional). -/
-- LABEL: NEW (definitional)
def op114_c4_c (r : Nat) : Nat := (8 ^ (3 ^ r) + 1) / 3 ^ (r + 2)

/-- **THE VALUATION IDENTITY** (A4's): `3^(r+2) ∣ 2^(3^(r+1)) + 1`, i.e. `v_3 (2^(3^(r+1)) + 1) = r + 2`.
Proof: `x ↦ x^3` with `x^3 + 1 = (x + 1)(x(x − 1) + 1)`; when `x ≡ −1 (mod 3)`, the second factor is `≡ 0 (mod 3)`.
LABEL: RESTATEMENT of A4 `op114_a4_pow_two_pow_three_dvd` (wave 20). -/
-- LABEL: RESTATEMENT of A4 op114_a4_pow_two_pow_three_dvd
theorem op114_c4_odd_pow (r : Nat) : 2 ∣ 3 ^ r - 1 := by
  have h : 3 ^ r % 2 = 1 := by
    rw [Nat.pow_mod]
    show (1 : Nat) ^ r % 2 = 1
    rw [Nat.one_pow]
  omega

-- LABEL: RESTATEMENT of A4 op114_a4_pow_two_pow_three_dvd
theorem op114_c4_pow_two_dvd (r : Nat) : 3 ^ (r + 2) ∣ 2 ^ (3 ^ (r + 1)) + 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
      have hall : ∀ n, 2 ^ (2 * n + 1) % 3 = 2 := by
        intro n
        induction n with
        | zero => decide
        | succ k ihk =>
            rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, Nat.pow_add, Nat.mul_mod, ihk]
      have hodd : 2 ^ (3 ^ (r + 1)) % 3 = 2 := by
        have hpos : 0 < 3 ^ (r + 1) := Nat.pow_pos (by decide)
        have hpar : 2 ∣ 3 ^ (r + 1) - 1 := op114_c4_odd_pow (r + 1)
        have hk : 3 ^ (r + 1) = 2 * ((3 ^ (r + 1) - 1) / 2) + 1 := by
          rw [Nat.mul_div_cancel' hpar, Nat.sub_add_cancel hpos]
        rw [hk]
        exact hall ((3 ^ (r + 1) - 1) / 2)
      obtain ⟨x, hx⟩ : ∃ x, 2 ^ (3 ^ (r + 1)) = x := ⟨_, rfl⟩
      rw [hx] at hodd
      obtain ⟨y, hy⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      have hcub : x ^ 3 + 1 = (x + 1) * (x * (x - 1) + 1) := by
        rw [hy, show y + 1 + 1 = y + 2 from rfl, Nat.add_sub_cancel]
        have h3 : (y + 1) ^ 3 = (y + 1) * (y + 1) * (y + 1) := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rw [h3]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm]
        omega
      have hsub : (x - 1) % 3 = 1 := by
        obtain ⟨k, hk⟩ : ∃ k, x = 3 * k + 2 := ⟨x / 3, by omega⟩
        rw [hk]
        have h : 3 * k + 2 - 1 = 3 * k + 1 := by omega
        rw [h]
        omega
      have h3 : 3 ∣ x * (x - 1) + 1 := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hodd, hsub]
      obtain ⟨v, hv⟩ := h3
      rw [hx] at ih
      obtain ⟨u, hu⟩ := ih
      have hexp : 2 ^ (3 ^ (r + 1 + 1)) = x ^ 3 := by rw [Nat.pow_succ, Nat.pow_mul, hx]
      rw [hexp, hcub, hv, hu]
      refine ⟨u * v, ?_⟩
      rw [show 3 ^ (r + 1 + 2) = 3 ^ (r + 2) * 3 by rw [show r + 1 + 2 = (r + 2) + 1 from rfl, Nat.pow_succ]]
      simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- The valuation identity in base 8: `3^(r+2) ∣ 8^(3^r) + 1`.
LABEL: NEW (op114_c4_pow_two_dvd × `8^(3^r) = 2^(3^(r+1))`). -/
-- LABEL: NEW (op114_c4_pow_two_dvd)
theorem op114_c4_pow_eight_dvd (r : Nat) : 3 ^ (r + 2) ∣ 8 ^ (3 ^ r) + 1 := by
  have hconv : (8 : Nat) ^ (3 ^ r) = 2 ^ (3 ^ (r + 1)) := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_mul]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hconv]
  exact op114_c4_pow_two_dvd r

/-- The closed form of the socket constant: `3^(r+2) · c_r = 8^(3^r) + 1`.
LABEL: NEW (op114_c4_pow_eight_dvd). -/
-- LABEL: NEW (op114_c4_pow_eight_dvd)
theorem op114_c4_c_closed (r : Nat) : 3 ^ (r + 2) * op114_c4_c r = 8 ^ (3 ^ r) + 1 := by
  unfold op114_c4_c
  rw [Nat.mul_comm]
  exact Nat.div_mul_cancel (op114_c4_pow_eight_dvd r)

/-- **THE PATH IDENTITY**: `8 Z_(mr r) + 1 = 3^r · c_r` (so `Z_(mr r) ≡ −1/8` and `4 Z_(mr r) ≡ −1/2 (mod 3^r)`).
LABEL: NEW (BX1 `op114_bx1_Z_pow` + op114_c4_c_closed; A4's `op114_a4_minus_half_path` in exact form). -/
-- LABEL: NEW (op114_bx1_Z_pow + op114_c4_c_closed)
theorem op114_c4_path_identity (r : Nat) : 8 * op114_bx1_Z (op114_c4_mr r) + 1 = 3 ^ r * op114_c4_c r := by
  have h1 : 2 * op114_c4_mr r + 1 = 3 ^ r := op114_c4_mr_closed r
  have h64 : 64 ^ op114_c4_mr r = 8 ^ (2 * op114_c4_mr r) := by
    rw [show (64 : Nat) = 8 ^ 2 from rfl, Nat.pow_mul]
  have h8 : 8 * 8 ^ (2 * op114_c4_mr r) = 8 ^ (3 ^ r) := by
    rw [← h1, Nat.pow_succ, Nat.mul_comm]
  have hkey : 8 * 64 ^ op114_c4_mr r = 8 ^ (3 ^ r) := by rw [h64, h8]
  have hc := op114_c4_c_closed r
  rw [← hkey] at hc
  have hp2 : 3 ^ (r + 2) = 9 * 3 ^ r := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  rw [hp2] at hc
  have hpow : 9 * op114_bx1_Z (op114_c4_mr r) + 1 = 64 ^ op114_c4_mr r := op114_bx1_Z_pow (op114_c4_mr r)
  rw [← hpow] at hc
  have hc' : 9 * (3 ^ r * op114_c4_c r) = 9 * (8 * op114_bx1_Z (op114_c4_mr r) + 1) := by
    rw [← Nat.mul_assoc, hc]
    omega
  exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) hc').symm

/-- `(M · c − 1) % M = M − 1` for `M, c ≥ 1`.
LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem op114_c4_mul_sub_one_mod (M c : Nat) (hM : 1 ≤ M) (hc : 1 ≤ c) : (M * c - 1) % M = M - 1 := by
  obtain ⟨d, hd⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  subst hd
  show (M * (d + 1) - 1) % M = M - 1
  rw [Nat.mul_add, Nat.mul_one]
  have hsplit : M * d + M - 1 = M * d + (M - 1) := by omega
  rw [hsplit, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (show M - 1 < M by omega)

/-- **The path residue**: `Z_(mr r) ≡ S_r (mod 3^r)` for `r ≥ 1` — the rows below r are the alternating word.
LABEL: NEW (op114_c4_path_identity + op114_c4_S_closed + op114_c4_unit_cancel_eight). -/
-- LABEL: NEW (op114_c4_path_identity + op114_c4_S_closed)
theorem op114_c4_path_residue (r : Nat) (hr : 1 ≤ r) :
    op114_bx1_Z (op114_c4_mr r) % 3 ^ r = op114_c4_S r % 3 ^ r := by
  apply op114_c4_unit_cancel_eight r
  have hid := op114_c4_path_identity r
  have hS := op114_c4_S_closed r
  have hpow : 3 ^ (r + r) = 3 ^ r * 3 ^ r := by rw [← Nat.pow_add]
  have hSd : 3 ^ r ∣ 9 ^ r := by
    rw [show (9 : Nat) ^ r = (3 * 3) ^ r from rfl, Nat.mul_pow]
    exact Nat.dvd_mul_right (3 ^ r) (3 ^ r)
  obtain ⟨w, hw⟩ := hSd
  have hZ : 8 * op114_bx1_Z (op114_c4_mr r) = 3 ^ r * op114_c4_c r - 1 := Nat.eq_sub_of_add_eq hid
  have hSe : 8 * op114_c4_S r = 3 ^ r * w - 1 := by
    have hs := hS
    rw [hw] at hs
    exact Nat.eq_sub_of_add_eq hs
  have hpos : 0 < 3 ^ r := Nat.pow_pos (by decide)
  have hc1 : 1 ≤ op114_c4_c r := by
    rcases Nat.eq_zero_or_pos (op114_c4_c r) with h | h
    · have hcc := op114_c4_c_closed r
      rw [h, Nat.mul_zero (3 ^ (r + 2))] at hcc
      generalize hA : 8 ^ 3 ^ r = A at hcc
      omega
    · exact h
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, Nat.mul_zero (3 ^ r)] at hw
      have hp : 0 < 9 ^ r := Nat.pow_pos (by decide)
      generalize hB : 9 ^ r = B at hw hp
      omega
    · exact h
  rw [hZ, hSe, op114_c4_mul_sub_one_mod _ _ (by omega) hc1, op114_c4_mul_sub_one_mod _ _ (by omega) hw1]


/-- **The rows of the A-path**: rows `q < r` of `Z_(mr r)` are the alternating word (`1` at even rows).
LABEL: NEW (op114_c4_path_residue + MY49 `my49_digit3_congr` + op114_c4_S_digits). -/
-- LABEL: NEW (op114_c4_path_residue + my49_digit3_congr)
theorem op114_c4_path_digits_A (r : Nat) (hr : 1 ≤ r) :
    ∀ q, q < r → digit3 (op114_bx1_Z (op114_c4_mr r)) q = if q % 2 = 0 then 1 else 0 := by
  intro q hq
  rw [my49_digit3_congr (op114_bx1_Z (op114_c4_mr r)) (op114_c4_S r) r q (op114_c4_path_residue r hr) hq]
  exact op114_c4_S_digits r q (by omega)

/-- `(a + M · b) % M = a % M`.
LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem op114_c4_add_mul_mod (a M b : Nat) : (a + M * b) % M = a % M := by
  rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]

/-- **The B-path residue**: `4 Z_(mr r) ≡ mr r (mod 3^r)` for `r ≥ 1` — the rows below r are the all-ones word.
LABEL: NEW (op114_c4_path_identity + op114_c4_mr_closed + op114_c4_unit_cancel_eight). -/
-- LABEL: NEW (op114_c4_path_identity + op114_c4_unit_cancel_eight)
theorem op114_c4_path_residue_B (r : Nat) :
    4 * op114_bx1_Z (op114_c4_mr r) % 3 ^ r = op114_c4_mr r % 3 ^ r := by
  have hid := op114_c4_path_identity r
  have hmr := op114_c4_mr_closed r
  have hkey : 8 * (4 * op114_bx1_Z (op114_c4_mr r)) + 4 * 3 ^ r =
      8 * op114_c4_mr r + 4 * (3 ^ r * op114_c4_c r) := by
    have hid' := hid
    have hmr' := hmr
    omega
  apply op114_c4_unit_cancel_eight r
  have hcc : 4 * (3 ^ r * op114_c4_c r) = 3 ^ r * (4 * op114_c4_c r) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  calc 8 * (4 * op114_bx1_Z (op114_c4_mr r)) % 3 ^ r
      = (8 * (4 * op114_bx1_Z (op114_c4_mr r)) + 3 ^ r * 4) % 3 ^ r :=
        (op114_c4_add_mul_mod _ _ 4).symm
  _ = (8 * (4 * op114_bx1_Z (op114_c4_mr r)) + 4 * 3 ^ r) % 3 ^ r := by rw [Nat.mul_comm (3 ^ r) 4]
  _ = (8 * op114_c4_mr r + 4 * (3 ^ r * op114_c4_c r)) % 3 ^ r := by rw [hkey]
  _ = (8 * op114_c4_mr r + 3 ^ r * (4 * op114_c4_c r)) % 3 ^ r := by rw [hcc]
  _ = 8 * op114_c4_mr r % 3 ^ r := op114_c4_add_mul_mod _ _ _

/-- **The rows of the B-path**: rows `q < r` of `4 Z_(mr r)` are all `1`.
LABEL: NEW (op114_c4_path_residue_B + MY49 `my49_digit3_congr` + op114_c4_mr_digits). -/
-- LABEL: NEW (op114_c4_path_residue_B + my49_digit3_congr)
theorem op114_c4_path_digits_B (r : Nat) :
    ∀ q, q < r → digit3 (4 * op114_bx1_Z (op114_c4_mr r)) q = 1 := by
  intro q hq
  rw [my49_digit3_congr (4 * op114_bx1_Z (op114_c4_mr r)) (op114_c4_mr r) r q (op114_c4_path_residue_B r) hq]
  exact op114_c4_mr_digits r q hq

/-- **THE MINUS-HALF PATH IS QUIET BELOW ROW r IN THE A-TREE**: `Z_(mr r)` has no digit 2 in rows `0..r-1`.
LABEL: NEW (op114_c4_path_digits_A). -/
-- LABEL: NEW (op114_c4_path_digits_A)
theorem op114_c4_path_quiet_A (r : Nat) (hr : 1 ≤ r) : sz2QuietBelow (op114_bx1_Z (op114_c4_mr r)) r := by
  intro q hq
  rw [op114_c4_path_digits_A r hr q hq]
  split <;> decide

/-- **THE MINUS-HALF PATH IS QUIET BELOW ROW r IN THE B-TREE**: `4 Z_(mr r)` has no digit 2 in rows `0..r-1`.
LABEL: NEW (op114_c4_path_digits_B). -/
-- LABEL: NEW (op114_c4_path_digits_B)
theorem op114_c4_path_quiet_B (r : Nat) (hr : 1 ≤ r) : sz2QuietBelow (4 * op114_bx1_Z (op114_c4_mr r)) r := by
  intro q hq
  rw [op114_c4_path_digits_B r q hq]
  decide

/-- **THE MINUS-HALF PATH IS AN INFINITE SURVIVOR OF BOTH TREES** (Boolean form, every depth).
LABEL: NEW (op114_c4_path_quiet_A/B + SZ2 `sz2_quiet_iff`). -/
-- LABEL: NEW (op114_c4_path_quiet_A + op114_c4_path_quiet_B)
theorem op114_c4_path_quiet (r : Nat) :
    sz2Quiet (op114_bx1_Z (op114_c4_mr r)) r = true ∧ sz2Quiet (4 * op114_bx1_Z (op114_c4_mr r)) r = true := by
  rcases Nat.eq_zero_or_pos r with h | h
  · rw [h]
    exact ⟨rfl, rfl⟩
  · exact ⟨(sz2_quiet_iff _ _).mpr (op114_c4_path_quiet_A r h), (sz2_quiet_iff _ _).mpr (op114_c4_path_quiet_B r h)⟩

/-- Row k (k < r, k even) of `Z_(mr r)` is `1`.
LABEL: NEW (op114_c4_path_digits_A). -/
-- LABEL: NEW (op114_c4_path_digits_A)
theorem op114_c4_path_digit_even (r k : Nat) (hr : 1 ≤ r) (hk : k < r) (h : k % 2 = 0) :
    digit3 (op114_bx1_Z (op114_c4_mr r)) k = 1 := by
  have hd := op114_c4_path_digits_A r hr k hk
  rw [h] at hd
  exact hd

/-- Row k (k < r, k odd) of `Z_(mr r)` is `0`.
LABEL: NEW (op114_c4_path_digits_A). -/
-- LABEL: NEW (op114_c4_path_digits_A)
theorem op114_c4_path_digit_odd (r k : Nat) (hr : 1 ≤ r) (hk : k < r) (h : k % 2 = 1) :
    digit3 (op114_bx1_Z (op114_c4_mr r)) k = 0 := by
  have hd := op114_c4_path_digits_A r hr k hk
  rw [h] at hd
  exact hd

/-! ## 2. The ball law: every class `m ≡ mr r (mod 3^r)` survives to depth r in both trees -/

/-- **THE BALL LAW (A-tree)**: every index in the class of `mr r` modulo `3^r` — every index within `3^−r` of −1/2 —
has `Z_m` quiet below row r.
LABEL: NEW (BX1 `op114_bx1_Z_isometry` + op114_c4_path_quiet_A). -/
-- LABEL: NEW (op114_bx1_Z_isometry + op114_c4_path_quiet_A)
theorem op114_c4_ball_A (r m : Nat) (hr : 1 ≤ r) (hm : m % 3 ^ r = op114_c4_mr r) :
    sz2QuietBelow (op114_bx1_Z m) r := by
  have hm' : m % 3 ^ r = op114_c4_mr r % 3 ^ r := by
    rw [Nat.mod_eq_of_lt (op114_c4_mr_lt r)]
    exact hm
  have hiso : op114_bx1_Z m % 3 ^ r = op114_bx1_Z (op114_c4_mr r) % 3 ^ r :=
    (op114_bx1_Z_isometry r m (op114_c4_mr r)).mpr hm'
  intro q hq
  rw [my49_digit3_congr (op114_bx1_Z m) (op114_bx1_Z (op114_c4_mr r)) r q hiso hq]
  exact op114_c4_path_quiet_A r hr q hq

/-- **THE BALL LAW (B-tree)**: every index in the class of `mr r` modulo `3^r` has `4 Z_m` quiet below row r.
LABEL: NEW (BX1 `op114_bx1_Z_isometry` + op114_c4_path_quiet_B). -/
-- LABEL: NEW (op114_bx1_Z_isometry + op114_c4_path_quiet_B)
theorem op114_c4_ball_B (r m : Nat) (hr : 1 ≤ r) (hm : m % 3 ^ r = op114_c4_mr r) :
    sz2QuietBelow (4 * op114_bx1_Z m) r := by
  have hm' : m % 3 ^ r = op114_c4_mr r % 3 ^ r := by
    rw [Nat.mod_eq_of_lt (op114_c4_mr_lt r)]
    exact hm
  have hiso : op114_bx1_Z m % 3 ^ r = op114_bx1_Z (op114_c4_mr r) % 3 ^ r :=
    (op114_bx1_Z_isometry r m (op114_c4_mr r)).mpr hm'
  have h4 : 4 * op114_bx1_Z m % 3 ^ r = 4 * op114_bx1_Z (op114_c4_mr r) % 3 ^ r := by
    rw [← op114_c4_mul_mod_res 4 (op114_bx1_Z m) (3 ^ r), ← op114_c4_mul_mod_res 4 (op114_bx1_Z (op114_c4_mr r)) (3 ^ r),
      hiso]
  intro q hq
  rw [my49_digit3_congr (4 * op114_bx1_Z m) (4 * op114_bx1_Z (op114_c4_mr r)) r q h4 hq]
  exact op114_c4_path_quiet_B r hr q hq

/-! ## 3. The neighbourhood row law -/

/-- The trit of the lift: `digit_k (mr r + t · 3^k) = (1 + t) % 3` for `k < r`.
LABEL: NEW (SZ2 `sz2_digit_add_pow` + op114_c4_mr_digits). -/
-- LABEL: NEW (sz2_digit_add_pow + op114_c4_mr_digits)
theorem op114_c4_lift_trit (r k t : Nat) (hk : k < r) :
    digit3 (op114_c4_mr r + t * 3 ^ k) k = (1 + t) % 3 := by
  rw [sz2_digit_add_pow, op114_c4_mr_digits r k hk]

/-- Every index of the class of `mr r` modulo `3^r` is, modulo `3^(k+1)`, one of the three lifts `mr r + t · 3^k`.
LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem op114_c4_lift_exists (r k m : Nat) (hk : k < r) (hm : m % 3 ^ r = op114_c4_mr r) :
    ∃ t, t < 3 ∧ m % 3 ^ (k + 1) = (op114_c4_mr r + t * 3 ^ k) % 3 ^ (k + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, m = 3 ^ r * u + op114_c4_mr r := by
    have h := Nat.mod_add_div m (3 ^ r)
    refine ⟨m / 3 ^ r, ?_⟩
    omega
  obtain ⟨d, hd⟩ : ∃ d, r = k + d := ⟨r - k, by omega⟩
  have hpow : 3 ^ r = 3 ^ k * 3 ^ d := by rw [hd, Nat.pow_add]
  have hk1 : 3 ^ (k + 1) = 3 ^ k * 3 := by rw [Nat.pow_succ, Nat.mul_comm]
  refine ⟨(3 ^ d * u) % 3, Nat.mod_lt _ (by decide), ?_⟩
  have hgen : (3 ^ k * ((3 ^ d * u) % 3)) % 3 ^ (k + 1) = 3 ^ k * (3 ^ d * u) % 3 ^ (k + 1) := by
    rw [hk1, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  have hm' : m = op114_c4_mr r + 3 ^ k * (3 ^ d * u) := by
    calc m = 3 ^ r * u + op114_c4_mr r := hu
      _ = (3 ^ k * 3 ^ d) * u + op114_c4_mr r := by rw [hpow]
      _ = 3 ^ k * (3 ^ d * u) + op114_c4_mr r := by rw [Nat.mul_assoc]
      _ = op114_c4_mr r + 3 ^ k * (3 ^ d * u) := Nat.add_comm _ _
  have hkey : (op114_c4_mr r + 3 ^ k * ((3 ^ d * u) % 3)) % 3 ^ (k + 1) =
      (op114_c4_mr r + 3 ^ k * (3 ^ d * u)) % 3 ^ (k + 1) := by
    calc (op114_c4_mr r + 3 ^ k * ((3 ^ d * u) % 3)) % 3 ^ (k + 1)
        = (op114_c4_mr r % 3 ^ (k + 1) + (3 ^ k * ((3 ^ d * u) % 3)) % 3 ^ (k + 1)) % 3 ^ (k + 1) :=
          Nat.add_mod _ _ _
      _ = (op114_c4_mr r % 3 ^ (k + 1) + 3 ^ k * (3 ^ d * u) % 3 ^ (k + 1)) % 3 ^ (k + 1) := by rw [hgen]
      _ = (op114_c4_mr r + 3 ^ k * (3 ^ d * u)) % 3 ^ (k + 1) := (Nat.add_mod _ _ _).symm
  calc m % 3 ^ (k + 1) = (op114_c4_mr r + 3 ^ k * (3 ^ d * u)) % 3 ^ (k + 1) := by rw [hm']
    _ = (op114_c4_mr r + 3 ^ k * ((3 ^ d * u) % 3)) % 3 ^ (k + 1) := hkey.symm
    _ = (op114_c4_mr r + (3 ^ d * u) % 3 * 3 ^ k) % 3 ^ (k + 1) := by rw [Nat.mul_comm]

/-- **THE NEIGHBOURHOOD ROW LAW (B-tree)**: for `m ≡ mr r (mod 3^r)` and `k < r`, row k of `4 Z_m` is the trit
k of m: `digit_k (4 Z_m) = digit_k m`.
LABEL: NEW (op114_c4_lift_exists + BX1 `op114_bx1_Z_isometry` + `op114_bx1_odometer` + SZ2 `sz2_digit_add_pow`
+ op114_c4_path_digits_B). -/
-- LABEL: NEW (op114_c4_lift_exists + op114_bx1_Z_isometry + op114_bx1_odometer + sz2_digit_add_pow)
theorem op114_c4_neighbour_B (r k m : Nat) (hr : 1 ≤ r) (hk : k < r) (hm : m % 3 ^ r = op114_c4_mr r) :
    digit3 (4 * op114_bx1_Z m) k = digit3 m k := by
  obtain ⟨t, ht, hmod⟩ := op114_c4_lift_exists r k m hk hm
  have hm' : m % 3 ^ (k + 1) = (op114_c4_mr r + t * 3 ^ k) % 3 ^ (k + 1) := hmod
  have hiso : op114_bx1_Z m % 3 ^ (k + 1) = op114_bx1_Z (op114_c4_mr r + t * 3 ^ k) % 3 ^ (k + 1) :=
    (op114_bx1_Z_isometry (k + 1) m (op114_c4_mr r + t * 3 ^ k)).mpr hm'
  have hodo := op114_bx1_odometer k t (op114_c4_mr r)
  have h4' : 4 * op114_bx1_Z m % 3 ^ (k + 1) =
      (4 * op114_bx1_Z (op114_c4_mr r) + 4 * t * 3 ^ k) % 3 ^ (k + 1) := by
    calc 4 * op114_bx1_Z m % 3 ^ (k + 1)
        = 4 * (op114_bx1_Z m % 3 ^ (k + 1)) % 3 ^ (k + 1) :=
          (op114_c4_mul_mod_res 4 _ (3 ^ (k + 1))).symm
      _ = 4 * (op114_bx1_Z (op114_c4_mr r + t * 3 ^ k) % 3 ^ (k + 1)) % 3 ^ (k + 1) := by rw [hiso]
      _ = 4 * ((op114_bx1_Z (op114_c4_mr r) + t * 3 ^ k) % 3 ^ (k + 1)) % 3 ^ (k + 1) := by rw [hodo]
      _ = (4 * (op114_bx1_Z (op114_c4_mr r) + t * 3 ^ k)) % 3 ^ (k + 1) := op114_c4_mul_mod_res 4 _ _
      _ = (4 * op114_bx1_Z (op114_c4_mr r) + 4 * t * 3 ^ k) % 3 ^ (k + 1) := by
          rw [Nat.mul_add, ← Nat.mul_assoc]
  rw [my49_digit3_congr (4 * op114_bx1_Z m) (4 * op114_bx1_Z (op114_c4_mr r) + 4 * t * 3 ^ k) (k + 1) k h4' (by omega)]
  rw [sz2_digit_add_pow, op114_c4_path_digits_B r k hk]
  have ht3 : digit3 (op114_c4_mr r + t * 3 ^ k) k = (1 + t) % 3 := op114_c4_lift_trit r k t hk
  rw [my49_digit3_congr m (op114_c4_mr r + t * 3 ^ k) (k + 1) k hm' (by omega), ht3]
  omega

/-- **THE NEIGHBOURHOOD ROW LAW (A-tree)**: for `m ≡ mr r (mod 3^r)` and `k < r`, row k of `Z_m` is the trit k
of m when k is even, and the trit k of m advanced by 2 when k is odd.
LABEL: NEW (op114_c4_lift_exists + BX1 `op114_bx1_Z_isometry` + `op114_bx1_odometer` + SZ2 `sz2_digit_add_pow`
+ op114_c4_path_digits_A). -/
-- LABEL: NEW (op114_c4_lift_exists + op114_bx1_Z_isometry + op114_bx1_odometer + sz2_digit_add_pow)
theorem op114_c4_neighbour_A (r k m : Nat) (hr : 1 ≤ r) (hk : k < r) (hm : m % 3 ^ r = op114_c4_mr r) :
    digit3 (op114_bx1_Z m) k = (digit3 m k + 2 * (k % 2)) % 3 := by
  obtain ⟨t, ht, hmod⟩ := op114_c4_lift_exists r k m hk hm
  have hm' : m % 3 ^ (k + 1) = (op114_c4_mr r + t * 3 ^ k) % 3 ^ (k + 1) := hmod
  have hiso : op114_bx1_Z m % 3 ^ (k + 1) = op114_bx1_Z (op114_c4_mr r + t * 3 ^ k) % 3 ^ (k + 1) :=
    (op114_bx1_Z_isometry (k + 1) m (op114_c4_mr r + t * 3 ^ k)).mpr hm'
  have hodo := op114_bx1_odometer k t (op114_c4_mr r)
  rw [my49_digit3_congr (op114_bx1_Z m) (op114_bx1_Z (op114_c4_mr r + t * 3 ^ k)) (k + 1) k hiso (by omega)]
  rw [my49_digit3_congr (op114_bx1_Z (op114_c4_mr r + t * 3 ^ k)) (op114_bx1_Z (op114_c4_mr r) + t * 3 ^ k)
    (k + 1) k hodo (by omega), sz2_digit_add_pow]
  have ht3 : digit3 (op114_c4_mr r + t * 3 ^ k) k = (1 + t) % 3 := op114_c4_lift_trit r k t hk
  have hdm : digit3 m k = (1 + t) % 3 := by
    rw [my49_digit3_congr m (op114_c4_mr r + t * 3 ^ k) (k + 1) k hm' (by omega)]
    exact ht3
  rw [hdm]
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · rw [op114_c4_path_digit_even r k hr hk h0, h0, Nat.mul_zero, Nat.add_zero, Nat.mod_mod]
  · rw [op114_c4_path_digit_odd r k hr hk h1, h1, Nat.mul_one, Nat.zero_add]
    calc t % 3 = (t + 3) % 3 := (Nat.add_mod_right t 3).symm
      _ = ((1 + t) + 2) % 3 := by congr 1; omega
      _ = ((1 + t) % 3 + 2 % 3) % 3 := Nat.add_mod (1 + t) 2 3
      _ = ((1 + t) % 3 + 2) % 3 := by rw [show (2 : Nat) % 3 = 2 from Nat.mod_eq_of_lt (by decide)]

/-- The all-ones word splits: `mr r = 3^k · mr (r − k) + mr k` for `k ≤ r`.
LABEL: NEW (op114_c4_mr_closed). -/
-- LABEL: NEW (op114_c4_mr_closed)
theorem op114_c4_mr_split (r k : Nat) (hk : k ≤ r) :
    op114_c4_mr r = 3 ^ k * op114_c4_mr (r - k) + op114_c4_mr k := by
  have h1 := op114_c4_mr_closed r
  have h2 := op114_c4_mr_closed (r - k)
  have h3 := op114_c4_mr_closed k
  have hpow : 3 ^ k * 3 ^ (r - k) = 3 ^ r := by rw [← Nat.pow_add]; congr 1; omega
  have h2' : 2 * op114_c4_mr (r - k) = 3 ^ (r - k) - 1 := by omega
  have hB : 2 * (3 ^ k * op114_c4_mr (r - k)) = 3 ^ r - 3 ^ k := by
    rw [Nat.mul_left_comm 2 (3 ^ k) (op114_c4_mr (r - k)), h2', Nat.mul_sub, Nat.mul_one, ← hpow]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Nat.mul_add]
  generalize hP : 3 ^ k * op114_c4_mr (r - k) = P at hB ⊢
  have hle : 3 ^ k ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hk
  omega

/-- `mr r % 3^k = mr k` for `k ≤ r`.
LABEL: NEW (op114_c4_mr_split). -/
-- LABEL: NEW (op114_c4_mr_split)
theorem op114_c4_mr_mod (r k : Nat) (hk : k ≤ r) : op114_c4_mr r % 3 ^ k = op114_c4_mr k := by
  rw [op114_c4_mr_split r k hk, Nat.mul_comm (3 ^ k) (op114_c4_mr (r - k)), Nat.add_comm,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (op114_c4_mr_lt k)]

/-- Every index of the class of `mr r` modulo `3^r` is in the class of `mr k` modulo `3^k` (`k ≤ r`).
LABEL: NEW (op114_c4_mr_mod). -/
-- LABEL: NEW (op114_c4_mr_mod)
theorem op114_c4_ball_mod (r k m : Nat) (hk : k ≤ r) (hm : m % 3 ^ r = op114_c4_mr r) :
    m % 3 ^ k = op114_c4_mr k := by
  rw [← Nat.mod_mod_of_dvd m (Nat.pow_dvd_pow 3 hk), hm, op114_c4_mr_mod r k hk]

/-- "The first digit 2 is at row k": quiet below k and row k is 2.
LABEL: NEW (definitional). -/
-- LABEL: NEW (definitional)
def op114_c4_first2 (x k : Nat) : Prop := sz2QuietBelow x k ∧ digit3 x k = 2

/-- **FIRST-2 CRITERION (B-tree)**: for `m ≡ mr r (mod 3^r)`, `k < r`, `k ≥ 1`: the first digit 2 of `4 Z_m` is at
row k iff trit k of m is 2.
LABEL: NEW (op114_c4_ball_B + op114_c4_neighbour_B). -/
-- LABEL: NEW (op114_c4_ball_B + op114_c4_neighbour_B)
theorem op114_c4_first2_B (r k m : Nat) (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk : k < r)
    (hm : m % 3 ^ r = op114_c4_mr r) :
    op114_c4_first2 (4 * op114_bx1_Z m) k ↔ digit3 m k = 2 := by
  constructor
  · intro h
    rw [← op114_c4_neighbour_B r k m hr hk hm]
    exact h.2
  · intro h
    refine ⟨op114_c4_ball_B k m hk1 (op114_c4_ball_mod r k m (by omega) hm), ?_⟩
    rw [op114_c4_neighbour_B r k m hr hk hm, h]

/-- **FIRST-2 CRITERION (A-tree, even k)**: for `m ≡ mr r (mod 3^r)`, `k < r` even: the first digit 2 of `Z_m` is at
row k iff trit k of m is 2.
LABEL: NEW (op114_c4_ball_A + op114_c4_neighbour_A). -/
-- LABEL: NEW (op114_c4_ball_A + op114_c4_neighbour_A)
theorem op114_c4_first2_A_even (r k m : Nat) (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk : k < r) (hpar : k % 2 = 0)
    (hm : m % 3 ^ r = op114_c4_mr r) :
    op114_c4_first2 (op114_bx1_Z m) k ↔ digit3 m k = 2 := by
  constructor
  · intro h
    have hd := op114_c4_neighbour_A r k m hr hk hm
    rw [hpar] at hd
    have hlt : digit3 m k < 3 := op114_pf_digit3_lt_three m k
    have h2 : (digit3 m k + 2 * 0) % 3 = 2 := by rw [← hd]; exact h.2
    rw [Nat.add_zero, Nat.mod_eq_of_lt hlt] at h2
    exact h2
  · intro h
    refine ⟨op114_c4_ball_A k m hk1 (op114_c4_ball_mod r k m (by omega) hm), ?_⟩
    rw [op114_c4_neighbour_A r k m hr hk hm, hpar, h]

/-- **FIRST-2 CRITERION (A-tree, odd k)**: for `m ≡ mr r (mod 3^r)`, `k < r` odd: the first digit 2 of `Z_m` is at
row k iff trit k of m is 0 (the lift `t = 2`, the farthest from −1/2).
LABEL: NEW (op114_c4_ball_A + op114_c4_neighbour_A). -/
-- LABEL: NEW (op114_c4_ball_A + op114_c4_neighbour_A)
theorem op114_c4_first2_A_odd (r k m : Nat) (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk : k < r) (hpar : k % 2 = 1)
    (hm : m % 3 ^ r = op114_c4_mr r) :
    op114_c4_first2 (op114_bx1_Z m) k ↔ digit3 m k = 0 := by
  constructor
  · intro h
    have hd := op114_c4_neighbour_A r k m hr hk hm
    rw [hpar, h.2] at hd
    -- hd : 2 = (digit3 m k + 2 * 1) % 3
    have hlt : digit3 m k < 3 := op114_pf_digit3_lt_three m k
    have hd3 : digit3 m k = 0 ∨ digit3 m k = 1 ∨ digit3 m k = 2 := by omega
    rcases hd3 with e | e | e
    · exact e
    · rw [e] at hd; exact absurd hd (by decide)
    · rw [e] at hd; exact absurd hd (by decide)
  · intro h
    refine ⟨op114_c4_ball_A k m hk1 (op114_c4_ball_mod r k m (by omega) hm), ?_⟩
    rw [op114_c4_neighbour_A r k m hr hk hm, hpar, h]


/-! ## 4. The exact first-2 row on the path: the recursion and stability of `c_r` -/

/-- A4's cubic identity: `(y + 2) · ((y + 1) · y + 1) = (y + 1)^3 + 1`, i.e. `b^3 + 1 = (b + 1)(b(b − 1) + 1)`.
LABEL: RESTATEMENT of A4 `op114_a4_cubic`. -/
-- LABEL: RESTATEMENT of A4 op114_a4_cubic
theorem op114_c4_cubic (y : Nat) : (y + 2) * ((y + 1) * y + 1) = (y + 1) ^ 3 + 1 := by
  have h : (y + 1) ^ 3 = (y + 1) * (y + 1) * (y + 1) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [h]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]
  omega

/-- **THE RECURSION OF THE SOCKET CONSTANT**: `c_(r+1) = c_r + 3^(r+2) · c_r² · (3^(r+1) c_r − 1)`
(from `8^(3^(r+1)) = (8^(3^r))^3` and `b^3 + 1 = (b + 1)(b(b − 1) + 1)`); equivalently
`c_(r+1) + 3^(r+2) c_r² = c_r + 3^(2r+3) c_r³` since `3^(r+1) c_r − 1 = X − 1` and `3 · X · c_r = 3^(r+2) c_r²`.
LABEL: NEW (op114_c4_c_closed + op114_c4_cubic). -/
-- LABEL: NEW (op114_c4_c_closed + op114_c4_cubic)
theorem op114_c4_c_rec (r : Nat) :
    op114_c4_c (r + 1) = op114_c4_c r +
      3 ^ (r + 2) * (op114_c4_c r * op114_c4_c r * (3 ^ (r + 1) * op114_c4_c r - 1)) := by
  have hb := (op114_c4_c_closed r).symm
  have hnext := (op114_c4_c_closed (r + 1)).symm
  have hcube : 8 ^ (3 ^ (r + 1)) = (8 ^ (3 ^ r)) ^ 3 := by
    rw [Nat.pow_succ, Nat.pow_mul]
  rw [hcube] at hnext
  have h8 : 0 < 8 ^ (3 ^ r) := Nat.pow_pos (by decide)
  obtain ⟨y, hy⟩ : ∃ y, 8 ^ (3 ^ r) = y + 1 := ⟨8 ^ (3 ^ r) - 1, by omega⟩
  rw [hy] at hnext hb
  -- hnext : (y+1)^3 + 1 = 3^(r+3) c_(r+1);  hb : y + 1 + 1 = 3^(r+2) c_r
  rw [← op114_c4_cubic y] at hnext
  have hb' : y + 2 = 3 ^ (r + 2) * op114_c4_c r := hb
  rw [hb'] at hnext
  -- hnext : 3^(r+2) c_r * ((y+1) y + 1) = 3^(r+3) c_(r+1)
  have hpow : 3 ^ (r + 3) = 3 * 3 ^ (r + 2) := by rw [Nat.pow_succ]; omega
  rw [hpow] at hnext
  have hcancel : 3 ^ (r + 2) * (op114_c4_c r * ((y + 1) * y + 1)) = 3 ^ (r + 2) * (3 * op114_c4_c (r + 1)) := by
    calc 3 ^ (r + 2) * (op114_c4_c r * ((y + 1) * y + 1))
        = 3 ^ (r + 2) * op114_c4_c r * ((y + 1) * y + 1) := (Nat.mul_assoc _ _ _).symm
      _ = 3 * 3 ^ (r + 2) * op114_c4_c (r + 1) := hnext
      _ = 3 ^ (r + 2) * (3 * op114_c4_c (r + 1)) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
  have hnext' : op114_c4_c r * ((y + 1) * y + 1) = 3 * op114_c4_c (r + 1) :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3) : 0 < 3 ^ (r + 2)) hcancel
  -- (y+1) y + 1 = y^2 + y + 1 with y = 3^(r+2) c_r - 2 = 3 X - 2, X = 3^(r+1) c_r
  have hpow2 : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := by rw [Nat.pow_succ]; omega
  obtain ⟨X, hX⟩ : ∃ X, 3 ^ (r + 1) * op114_c4_c r = X := ⟨_, rfl⟩
  have hbX : y + 2 = 3 * X := by
    calc y + 2 = 3 ^ (r + 2) * op114_c4_c r := hb'
      _ = (3 * 3 ^ (r + 1)) * op114_c4_c r := by rw [hpow2]
      _ = 3 * (3 ^ (r + 1) * op114_c4_c r) := Nat.mul_assoc 3 (3 ^ (r + 1)) (op114_c4_c r)
      _ = 3 * X := by rw [← hX]
  have hy' : y = 3 * X - 2 := by omega
  have hcpos : 0 < op114_c4_c r := by
    rcases Nat.eq_zero_or_pos (op114_c4_c r) with h | h
    · have hcc := op114_c4_c_closed r
      rw [h, Nat.mul_zero (3 ^ (r + 2))] at hcc
      generalize hA : 8 ^ 3 ^ r = A at hcc
      omega
    · exact h
  have hXpos : 0 < X := by
    rw [← hX]
    exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3) : 0 < 3 ^ (r + 1)) hcpos
  have hquad : (y + 1) * y + 1 = 3 * (3 * X * (X - 1) + 1) := by
    rcases X with _ | W
    · omega
    · have hy'' : y = 3 * W + 1 := by omega
      rw [hy'', Nat.add_sub_cancel]
      have h4 : 3 * W * 3 = 9 * W := by
        calc 3 * W * 3 = 3 * (W * 3) := Nat.mul_assoc 3 W 3
          _ = W * (3 * 3) := Nat.mul_left_comm 3 W 3
          _ = 9 * W := by rw [show (3 : Nat) * 3 = 9 from rfl, Nat.mul_comm]
      -- (3W + 1 + 1) * (3W + 1) + 1 = 9 (W·W) + 9 W + 3 = 3 * (3 * (W + 1) * W + 1)
      have e1 : (3 * W + 1 + 1) * (3 * W + 1) + 1 = 9 * (W * W) + 9 * W + 3 := by
        have s1 : (3 * W + 1 + 1) * (3 * W + 1) = (3 * W + 1 + 1) * (3 * W) + (3 * W + 1 + 1) * 1 :=
          Nat.mul_add _ _ _
        have s2 : (3 * W + 1 + 1) * 1 = 3 * W + 1 + 1 := Nat.mul_one _
        have s3 : (3 * W + 1 + 1) * (3 * W) = ((3 * W + 1 + 1) * 3) * W := (Nat.mul_assoc _ _ _).symm
        have s4 : (3 * W + 1 + 1) * 3 = 9 * W + 3 + 3 := by
          rw [Nat.add_mul, Nat.add_mul, h4]
        have s5 : (9 * W + 3 + 3) * W = 9 * (W * W) + (3 + 3) * W := by
          rw [Nat.add_mul (9 * W + 3) 3 W, Nat.add_mul (9 * W) 3 W, (Nat.mul_assoc 9 W W).symm] <;>
            omega
        rw [s1, s2, s3, s4, s5]
        omega
      have e2 : 3 * (3 * (W + 1) * W + 1) = 9 * (W * W) + 9 * W + 3 := by
        have t1 : (W + 1) * W = W * W + 1 * W := Nat.add_mul W 1 W
        have t3 : 3 * (3 * (W * W + W) + 1) = 3 * (3 * (W * W + W)) + 3 * 1 := Nat.mul_add _ _ _
        have t4 : 3 * (W * W + W) = 3 * (W * W) + 3 * W := Nat.mul_add _ _ _
        have t5 : 3 * (3 * (W * W) + 3 * W) = 3 * (3 * (W * W)) + 3 * (3 * W) := Nat.mul_add _ _ _
        rw [Nat.mul_assoc 3 (W + 1) W, t1, Nat.one_mul, t3, t4, t5]
        omega
      rw [e1, e2]
  rw [hquad] at hnext'
  -- c_r * (3 * (...)) = 3 * c_(r+1)  →  c_(r+1) = c_r * (3 X (X-1) + 1)
  have hnext'' : op114_c4_c r * (3 * X * (X - 1) + 1) = op114_c4_c (r + 1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc 3 * (op114_c4_c r * (3 * X * (X - 1) + 1))
        = op114_c4_c r * (3 * (3 * X * (X - 1) + 1)) := by
          rw [Nat.mul_left_comm 3 (op114_c4_c r), Nat.mul_assoc]
      _ = 3 * op114_c4_c (r + 1) := hnext'
  -- the product form: c_r · (3 X (X − 1)) = 3^(r+2) · (c_r² (X − 1))  with X = 3^(r+1) c_r
  rw [← hnext'', ← hX, Nat.mul_add, Nat.mul_one]
  have hprod : op114_c4_c r * (3 * (3 ^ (r + 1) * op114_c4_c r) * (3 ^ (r + 1) * op114_c4_c r - 1)) =
      3 ^ (r + 2) * (op114_c4_c r * op114_c4_c r * (3 ^ (r + 1) * op114_c4_c r - 1)) := by
    rw [hpow2]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hprod]
  omega

/-- **THE STABILITY OF THE SOCKET CONSTANT**: `c_(r+1) ≡ c_r (mod 3^(r+2))`.
LABEL: NEW (op114_c4_c_rec). -/
-- LABEL: NEW (op114_c4_c_rec)
theorem op114_c4_c_stable_step (r : Nat) :
    op114_c4_c (r + 1) % 3 ^ (r + 2) = op114_c4_c r % 3 ^ (r + 2) := by
  rw [op114_c4_c_rec r, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]

/-- `c_t ≡ c_r (mod 3^(r+2))` for `r ≤ t`.
LABEL: NEW (op114_c4_c_stable_step). -/
-- LABEL: NEW (op114_c4_c_stable_step)
theorem op114_c4_c_stable (t r : Nat) (h : r ≤ t) : op114_c4_c t % 3 ^ (r + 2) = op114_c4_c r % 3 ^ (r + 2) := by
  induction t with
  | zero =>
      have hr : r = 0 := by omega
      subst hr
      rfl
  | succ t ih =>
      rcases Nat.lt_or_ge r (t + 1) with hlt | hge
      · have hrt : r ≤ t := by omega
        have h1 := ih hrt
        have h2 := op114_c4_c_stable_step t
        have hdvd : 3 ^ (r + 2) ∣ 3 ^ (t + 2) := Nat.pow_dvd_pow 3 (by omega : r + 2 ≤ t + 2)
        have h2' := congrArg (fun x => x % 3 ^ (r + 2)) h2
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h2'
        rw [h2', h1]
      · have hr : r = t + 1 := by omega
        subst hr
        rfl

/-- `c_r % 243 = 154` (the numeral: `c_3 = (8^27 + 1) / 243 = 9950006745799417075771`).
LABEL: NEW (kernel numeral). -/
-- LABEL: NEW (kernel numeral)
theorem op114_c4_c_three_mod : op114_c4_c 3 % 243 = 154 := by
  decide

/-- **The socket constant is stable from r = 3 on**: `c_r ≡ c_3 (mod 3^5)` for `r ≥ 3`, so `c_r % 243 = 154`.
LABEL: NEW (op114_c4_c_stable + op114_c4_c_three_mod). -/
-- LABEL: NEW (op114_c4_c_stable + op114_c4_c_three_mod)
theorem op114_c4_c_mod (r : Nat) (hr : 3 ≤ r) : op114_c4_c r % 243 = 154 := by
  have h := op114_c4_c_stable r 3 hr
  rw [show 3 + 2 = 5 from rfl] at h
  rw [show (243 : Nat) = 3 ^ 5 from rfl, h]
  exact op114_c4_c_three_mod


/-! ## 4 (continued). The rows `r..r+4` of `Z_(mr r)` and `4 Z_(mr r)` for `r ≥ 3` -/

/-- `152 = 1/8 (mod 243)`: `8 · 152 = 5 · 243 + 1`.
LABEL: NEW (kernel numeral). -/
-- LABEL: NEW (kernel numeral)
theorem op114_c4_inv_eight : 8 * 152 = 5 * 243 + 1 := by decide

/-- Rows shift under division: `digit3 x (r + j) = digit3 (x / 3^r) j`.
LABEL: NEW (MY34 `op114_my34_digit_succ`). -/
-- LABEL: NEW (op114_my34_digit_succ)
theorem op114_c4_digit_shift : ∀ x r j, digit3 x (r + j) = digit3 (x / 3 ^ r) j := by
  intro x r
  induction r generalizing x with
  | zero =>
      intro j
      show digit3 x (0 + j) = digit3 (x / 3 ^ 0) j
      rw [Nat.zero_add, Nat.pow_zero, Nat.div_one]
  | succ r ih =>
      intro j
      rw [show r + 1 + j = (r + j) + 1 from by omega, op114_c4_digit_succ (r + j) x, ih (x / 3) j,
        Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 3 (3 ^ r)]

/-- Dividing a congruence: `a ≡ b (mod 3^(r+5))` gives `a / 3^r ≡ b / 3^r (mod 3^5)`.
LABEL: NEW (MY11 `op114_my11_dvd_sub_of_mod` + core division). -/
-- LABEL: NEW (MY11 op114_my11_dvd_sub_of_mod)
theorem op114_c4_div_shift_mod (a b r : Nat) (h : a % 3 ^ (r + 5) = b % 3 ^ (r + 5)) :
    a / 3 ^ r % 3 ^ 5 = b / 3 ^ r % 3 ^ 5 := by
  have hpow : 3 ^ (r + 5) = 3 ^ 5 * 3 ^ r := by rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 3 ^ (r + 5) := Nat.pow_pos (by decide)
  have hkey : ∀ u k, (u + 3 ^ (r + 5) * k) / 3 ^ r % 3 ^ 5 = u / 3 ^ r % 3 ^ 5 := by
    intro u k
    rw [hpow, Nat.mul_assoc, Nat.mul_comm (3 ^ r) k, ← Nat.mul_assoc]
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 3) : 0 < 3 ^ r), Nat.add_mul_mod_self_left]
  rcases Nat.le_total b a with hle | hle
  · obtain ⟨k, hk⟩ := op114_my11_dvd_sub_of_mod (3 ^ (r + 5)) a b hpos hle h
    have ha : a = b + 3 ^ (r + 5) * k := by omega
    rw [ha, hkey]
  · obtain ⟨k, hk⟩ := op114_my11_dvd_sub_of_mod (3 ^ (r + 5)) b a hpos hle h.symm
    have hb : b = a + 3 ^ (r + 5) * k := by omega
    rw [hb, hkey]

/-- `S_(j+1) / 9 = S_j`.
LABEL: NEW (op114_c4_S_succ). -/
-- LABEL: NEW (op114_c4_S_succ)
theorem op114_c4_S_div_nine (j : Nat) : op114_c4_S (j + 1) / 9 = op114_c4_S j := by
  rw [op114_c4_S_succ]
  omega

/-- `S_j / 9^s = S_(j − s)` for `s ≤ j`.
LABEL: NEW (op114_c4_S_div_nine). -/
-- LABEL: NEW (op114_c4_S_div_nine)
theorem op114_c4_S_div_nine_pow (s : Nat) : ∀ j, s ≤ j → op114_c4_S j / 9 ^ s = op114_c4_S (j - s) := by
  induction s with
  | zero => intro j _; rw [Nat.pow_zero, Nat.div_one, Nat.sub_zero]
  | succ s ih =>
      intro j hj
      obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hi] at hj ⊢
      rw [show i + 1 - (s + 1) = i - s from by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul,
        ih (i + 1) (by omega : s ≤ i + 1), show i + 1 - s = (i - s) + 1 from by omega, op114_c4_S_div_nine]

/-- `S_j % 243 = 91` for `j ≥ 3` (`S_3 = 1 + 9 + 81`).
LABEL: NEW (op114_c4_S_succ). -/
-- LABEL: NEW (op114_c4_S_succ)
theorem op114_c4_S_mod (j : Nat) (hj : 3 ≤ j) : op114_c4_S j % 243 = 91 := by
  induction j with
  | zero => omega
  | succ j ih =>
      rcases Nat.lt_or_ge 3 (j + 1) with h | h
      · rw [op114_c4_S_succ]
        have hmod : (9 * op114_c4_S j + 1) % 243 = (9 * 91 + 1) % 243 := by
          rw [Nat.add_mod, Nat.mul_mod, ih (by omega)]
        rw [hmod]
      · have : j = 2 := by omega
        subst this
        decide

/-- `S_j % 81 = 10` for `j ≥ 2` (`S_2 = 1 + 9`).
LABEL: NEW (op114_c4_S_succ). -/
-- LABEL: NEW (op114_c4_S_succ)
theorem op114_c4_S_mod_81 (j : Nat) (hj : 2 ≤ j) : op114_c4_S j % 81 = 10 := by
  induction j with
  | zero => omega
  | succ j ih =>
      rcases Nat.lt_or_ge 2 (j + 1) with h | h
      · rw [op114_c4_S_succ]
        have hmod : (9 * op114_c4_S j + 1) % 81 = (9 * 10 + 1) % 81 := by
          rw [Nat.add_mod, Nat.mul_mod, ih (by omega)]
        rw [hmod]
      · have : j = 1 := by omega
        subst this
        decide

/-- `4 · S_j = mr (2 j)`: four times the alternating word is the all-ones word.
LABEL: NEW (op114_c4_S_closed + op114_c4_mr_closed). -/
-- LABEL: NEW (op114_c4_S_closed + op114_c4_mr_closed)
theorem op114_c4_four_S (j : Nat) : 4 * op114_c4_S j = op114_c4_mr (2 * j) := by
  have h1 := op114_c4_S_closed j
  have h2 := op114_c4_mr_closed (2 * j)
  have hpow : 9 ^ j = 3 ^ (2 * j) := by
    rw [show (9 : Nat) = 3 * 3 from rfl, Nat.mul_pow, ← Nat.pow_add]
    congr 1
    omega
  rw [hpow] at h1
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  omega

/-- `mr n % 243 = 121` for `n ≥ 5` (`mr 5 = 121`).
LABEL: NEW (op114_c4_mr_succ). -/
-- LABEL: NEW (op114_c4_mr_succ)
theorem op114_c4_mr_residue243 (n : Nat) (hn : 5 ≤ n) : op114_c4_mr n % 243 = 121 := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases Nat.lt_or_ge 5 (n + 1) with h | h
      · rw [op114_c4_mr_succ]
        have hmod : (3 * op114_c4_mr n + 1) % 243 = (3 * 121 + 1) % 243 := by
          rw [Nat.add_mod, Nat.mul_mod, ih (by omega)]
        rw [hmod]
      · have : n = 4 := by omega
        subst this
        decide

/-- `mr (2 J) / 3^r`: with `J = r + 3`, the all-ones word of length `2 J` divided by `3^r` is `mr (2 J − r)`.
LABEL: NEW (op114_c4_mr_split). -/
-- LABEL: NEW (op114_c4_mr_split)
theorem op114_c4_mr_div (J r : Nat) (hr : r ≤ 2 * J) : op114_c4_mr (2 * J) / 3 ^ r = op114_c4_mr (2 * J - r) := by
  rw [op114_c4_mr_split (2 * J) r hr, Nat.add_comm, Nat.mul_comm (3 ^ r) (op114_c4_mr (2 * J - r)),
    Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 3) : 0 < 3 ^ r),
    Nat.div_eq_of_lt (op114_c4_mr_lt r), Nat.zero_add]

/-- **The path representative (A-tree)**: `Z_(mr r) ≡ 3^r · (c_r · 152) + S_(r+3) (mod 3^(r+5))`.
LABEL: NEW (op114_c4_path_identity + op114_c4_inv_eight + op114_c4_S_closed + MY11's residue lemmas). -/
-- LABEL: NEW (op114_c4_path_identity + op114_c4_inv_eight)
theorem op114_c4_path_rep_A (r : Nat) :
    op114_bx1_Z (op114_c4_mr r) % 3 ^ (r + 5) =
      (3 ^ r * (op114_c4_c r * 152) + op114_c4_S (r + 3)) % 3 ^ (r + 5) := by
  have hid := op114_c4_path_identity r
  have hS := op114_c4_S_closed (r + 3)
  have hp5 : 3 ^ (r + 5) = 243 * 3 ^ r := by
    rw [show (243 : Nat) = 3 ^ 5 from rfl, ← Nat.pow_add]
    congr 1
    omega
  have h8 : 8 * (3 ^ r * (op114_c4_c r * 152)) = 3 ^ r * op114_c4_c r * 1216 := by
    calc 8 * (3 ^ r * (op114_c4_c r * 152)) = 3 ^ r * op114_c4_c r * (152 * 8) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = 3 ^ r * op114_c4_c r * 1216 := by rw [show (152 : Nat) * 8 = 1216 from rfl]
  -- 8 W + 1 = 8 Z + 1 + 5 · 243 · 3^r · c_r + 9^(r+3)
  have hW : 8 * (3 ^ r * (op114_c4_c r * 152) + op114_c4_S (r + 3)) + 1 =
      8 * op114_bx1_Z (op114_c4_mr r) + 1 + 5 * 243 * 3 ^ r * op114_c4_c r + 9 ^ (r + 3) := by
    calc 8 * (3 ^ r * (op114_c4_c r * 152) + op114_c4_S (r + 3)) + 1
        = 8 * (3 ^ r * (op114_c4_c r * 152)) + (8 * op114_c4_S (r + 3) + 1) := by rw [Nat.mul_add]; omega
      _ = 8 * (3 ^ r * (op114_c4_c r * 152)) + 9 ^ (r + 3) := by rw [hS]
      _ = 3 ^ r * op114_c4_c r * 1216 + 9 ^ (r + 3) := by rw [h8]
      _ = 3 ^ r * op114_c4_c r + 5 * 243 * 3 ^ r * op114_c4_c r + 9 ^ (r + 3) := by
          have hrel : 5 * 243 * 3 ^ r * op114_c4_c r = 5 * 243 * (3 ^ r * op114_c4_c r) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          rw [hrel]
          generalize hA : 3 ^ r * op114_c4_c r = A
          omega
      _ = 8 * op114_bx1_Z (op114_c4_mr r) + 1 + 5 * 243 * 3 ^ r * op114_c4_c r + 9 ^ (r + 3) := by rw [hid]
  have hpos : 0 < 3 ^ (r + 5) := Nat.pow_pos (by decide)
  have hle : op114_bx1_Z (op114_c4_mr r) ≤ 3 ^ r * (op114_c4_c r * 152) + op114_c4_S (r + 3) := by
    have h8W : 8 * op114_bx1_Z (op114_c4_mr r) ≤ 8 * (3 ^ r * (op114_c4_c r * 152) + op114_c4_S (r + 3)) := by
      have hW' := hW
      generalize hP : 3 ^ r * (op114_c4_c r * 152) = P at hW' ⊢
      generalize hQ : 5 * 243 * 3 ^ r * op114_c4_c r = Q at hW'
      generalize hB : 9 ^ (r + 3) = B at hW'
      omega
    exact Nat.le_of_mul_le_mul_left h8W (by decide : 0 < 8)
  have hq : 3 ^ (r + 5) ∣ 9 ^ (r + 3) := by
    rw [show (9 : Nat) = 3 * 3 from rfl, Nat.mul_pow, ← Nat.pow_add]
    exact Nat.pow_dvd_pow 3 (by omega : r + 5 ≤ (r + 3) + (r + 3))
  have hsum : 3 ^ (r + 5) ∣ 5 * 243 * 3 ^ r * op114_c4_c r + 9 ^ (r + 3) := by
    obtain ⟨q, hq'⟩ := hq
    refine ⟨5 * op114_c4_c r + q, ?_⟩
    rw [Nat.mul_add, hq']
    have hterm : 3 ^ (r + 5) * (5 * op114_c4_c r) = 5 * 243 * 3 ^ r * op114_c4_c r := by
      rw [hp5]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hterm]
  have hsub : 8 * (3 ^ r * (op114_c4_c r * 152) + op114_c4_S (r + 3)) - 8 * op114_bx1_Z (op114_c4_mr r) =
      5 * 243 * 3 ^ r * op114_c4_c r + 9 ^ (r + 3) := by omega
  have hd : 3 ^ (r + 5) ∣ 8 * ((3 ^ r * (op114_c4_c r * 152) + op114_c4_S (r + 3)) -
      op114_bx1_Z (op114_c4_mr r)) := by
    rw [Nat.mul_sub, hsub]
    exact hsum
  have hcop : (3 ^ (r + 5)).Coprime (8 : Nat) := Nat.Coprime.pow _ 3 (by decide : Nat.Coprime 3 2)
  exact (op114_my11_res_eq_of_dvd_sub (3 ^ (r + 5)) (3 ^ r * (op114_c4_c r * 152) + op114_c4_S (r + 3))
    (op114_bx1_Z (op114_c4_mr r)) hle (Nat.Coprime.dvd_of_dvd_mul_left hcop hd)).symm

/-- **The path representative (B-tree)**: `4 Z_(mr r) ≡ 3^r · (4 c_r · 152) + mr (2 (r+3)) (mod 3^(r+5))`.
LABEL: NEW (op114_c4_path_rep_A + op114_c4_four_S). -/
-- LABEL: NEW (op114_c4_path_rep_A + op114_c4_four_S)
theorem op114_c4_path_rep_B (r : Nat) :
    4 * op114_bx1_Z (op114_c4_mr r) % 3 ^ (r + 5) =
      (3 ^ r * (4 * op114_c4_c r * 152) + op114_c4_mr (2 * (r + 3))) % 3 ^ (r + 5) := by
  have h := op114_c4_path_rep_A r
  have hS := op114_c4_four_S (r + 3)
  have h4 : 4 * op114_bx1_Z (op114_c4_mr r) % 3 ^ (r + 5) =
      4 * (3 ^ r * (op114_c4_c r * 152) + op114_c4_S (r + 3)) % 3 ^ (r + 5) := by
    calc 4 * op114_bx1_Z (op114_c4_mr r) % 3 ^ (r + 5)
        = 4 * (op114_bx1_Z (op114_c4_mr r) % 3 ^ (r + 5)) % 3 ^ (r + 5) :=
          (op114_c4_mul_mod_res 4 _ (3 ^ (r + 5))).symm
      _ = 4 * ((3 ^ r * (op114_c4_c r * 152) + op114_c4_S (r + 3)) % 3 ^ (r + 5)) % 3 ^ (r + 5) := by rw [h]
      _ = 4 * (3 ^ r * (op114_c4_c r * 152) + op114_c4_S (r + 3)) % 3 ^ (r + 5) :=
          op114_c4_mul_mod_res 4 _ (3 ^ (r + 5))
  rw [h4, Nat.mul_add]
  have h1 : 4 * (3 ^ r * (op114_c4_c r * 152)) = 3 ^ r * (4 * op114_c4_c r * 152) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [h1, hS]

/-- Dividing the representative: `(3^r · A + S) / 3^r = A + S / 3^r`.
LABEL: NEW (core division). -/
-- LABEL: NEW (core division)
theorem op114_c4_rep_div (r A S : Nat) : (3 ^ r * A + S) / 3 ^ r = A + S / 3 ^ r := by
  rw [Nat.mul_comm (3 ^ r) A, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 3) : 0 < 3 ^ r),
    Nat.add_comm (S / 3 ^ r) A]

/-- Rows below 5 are read off the residue mod `3^5`.
LABEL: NEW (MY49 `my49_digit3_congr`). -/
-- LABEL: NEW (my49_digit3_congr)
theorem op114_c4_digit_mod (x j : Nat) (hj : j < 5) : digit3 x j = digit3 (x % 3 ^ 5) j := by
  have h : x % 3 ^ 5 = (x % 3 ^ 5) % 3 ^ 5 := (Nat.mod_mod x (3 ^ 5)).symm
  exact my49_digit3_congr x (x % 3 ^ 5) 5 j h hj

/-- The divided alternating word, even case: `S_(2s+3) / 3^(2s) = S_(s+3)`.
LABEL: NEW (op114_c4_S_div_nine_pow). -/
-- LABEL: NEW (op114_c4_S_div_nine_pow)
theorem op114_c4_S_div_even (s : Nat) : op114_c4_S (2 * s + 3) / 3 ^ (2 * s) = op114_c4_S (s + 3) := by
  have hpow : 3 ^ (2 * s) = 9 ^ s := by
    rw [show (9 : Nat) = 3 ^ 2 from rfl, ← Nat.pow_mul]
  rw [hpow, op114_c4_S_div_nine_pow s (2 * s + 3) (by omega), show 2 * s + 3 - s = s + 3 from by omega]

/-- The divided alternating word, odd case: `S_(2s+4) / 3^(2s+1) = 3 · S_(s+3)`.
LABEL: NEW (op114_c4_S_div_nine_pow). -/
-- LABEL: NEW (op114_c4_S_div_nine_pow)
theorem op114_c4_S_div_odd (s : Nat) : op114_c4_S (2 * s + 4) / 3 ^ (2 * s + 1) = 3 * op114_c4_S (s + 3) := by
  have hpow : 3 ^ (2 * s) = 9 ^ s := by
    rw [show (9 : Nat) = 3 ^ 2 from rfl, ← Nat.pow_mul]
  rw [show 3 ^ (2 * s + 1) = 3 ^ (2 * s) * 3 from Nat.pow_succ 3 (2 * s), ← Nat.div_div_eq_div_mul, hpow,
    op114_c4_S_div_nine_pow s (2 * s + 4) (by omega), show 2 * s + 4 - s = (s + 3) + 1 from by omega,
    op114_c4_S_succ]
  omega

/-- `S_(2s+3) / 3^(2s) ≡ 91 = 10101_3 (mod 243)`.
LABEL: NEW (op114_c4_S_div_even + op114_c4_S_mod). -/
-- LABEL: NEW (op114_c4_S_div_even + op114_c4_S_mod)
theorem op114_c4_S_div_even_mod (s : Nat) : op114_c4_S (2 * s + 3) / 3 ^ (2 * s) % 243 = 91 := by
  rw [op114_c4_S_div_even]
  exact op114_c4_S_mod (s + 3) (by omega)

/-- `S_(2s+4) / 3^(2s+1) ≡ 30 = 01010_3 (mod 243)`.
LABEL: NEW (op114_c4_S_div_odd + op114_c4_S_mod_81). -/
-- LABEL: NEW (op114_c4_S_div_odd + op114_c4_S_mod_81)
theorem op114_c4_S_div_odd_mod (s : Nat) : op114_c4_S (2 * s + 4) / 3 ^ (2 * s + 1) % 243 = 30 := by
  rw [op114_c4_S_div_odd, show (243 : Nat) = 3 * 81 from rfl, Nat.mul_mod_mul_left,
    op114_c4_S_mod_81 (s + 3) (by omega)]

/-- The divided all-ones word: `mr (2 (r+3)) / 3^r = mr (r+6) ≡ 121 = 11111_3 (mod 243)`.
LABEL: NEW (op114_c4_mr_div + op114_c4_mr_residue243). -/
-- LABEL: NEW (op114_c4_mr_div + op114_c4_mr_residue243)
theorem op114_c4_mr_div_mod (r : Nat) : op114_c4_mr (2 * (r + 3)) / 3 ^ r % 243 = 121 := by
  rw [op114_c4_mr_div (r + 3) r (by omega), show 2 * (r + 3) - r = r + 6 from by omega]
  exact op114_c4_mr_residue243 (r + 6) (by omega)

/-- `(c_r · 152) % 243 = 80 = 2222_3` for `r ≥ 3` (`c_r % 243 = 154`, `152 ≡ 1/8`).
LABEL: NEW (op114_c4_c_mod). -/
-- LABEL: NEW (op114_c4_c_mod)
theorem op114_c4_c152_mod (r : Nat) (hr : 3 ≤ r) : op114_c4_c r * 152 % 243 = 80 := by
  rw [Nat.mul_mod, op114_c4_c_mod r hr] <;> decide

/-- `(4 c_r · 152) % 243 = 77` for `r ≥ 3`.
LABEL: NEW (op114_c4_c152_mod). -/
-- LABEL: NEW (op114_c4_c152_mod)
theorem op114_c4_four_c152_mod (r : Nat) (hr : 3 ≤ r) : 4 * op114_c4_c r * 152 % 243 = 77 := by
  rw [show 4 * op114_c4_c r * 152 = 4 * (op114_c4_c r * 152) from Nat.mul_assoc 4 (op114_c4_c r) 152,
    (op114_c4_mul_mod_res 4 (op114_c4_c r * 152) 243).symm, op114_c4_c152_mod r hr] <;> decide

/-- **THE ROWS `r..r+4` OF THE A-PATH**: for `r ≥ 3` and `j < 5`,
`digit_(r+j) Z_(mr r) = digit_j ((c_r · 152 + S_(r+3) / 3^r) % 243)`.
LABEL: NEW (op114_c4_path_rep_A + op114_c4_digit_shift + op114_c4_div_shift_mod). -/
-- LABEL: NEW (op114_c4_path_rep_A + op114_c4_digit_shift + op114_c4_div_shift_mod)
theorem op114_c4_path_rows_A (r j : Nat) (hj : j < 5) :
    digit3 (op114_bx1_Z (op114_c4_mr r)) (r + j) =
      digit3 ((op114_c4_c r * 152 + op114_c4_S (r + 3) / 3 ^ r) % 243) j := by
  rw [op114_c4_digit_shift, my49_digit3_congr _ _ 5 j (op114_c4_div_shift_mod _ _ r (op114_c4_path_rep_A r)) hj,
    op114_c4_rep_div, op114_c4_digit_mod _ j hj] <;>
    rw [show (3 : Nat) ^ 5 = 243 by decide]  -- REPAIR (lane run 53181431467): Mathlib keeps `3 ^ 5`

/-- **THE ROWS `r..r+4` OF THE B-PATH**: for `j < 5`,
`digit_(r+j) (4 Z_(mr r)) = digit_j ((4 c_r · 152 + mr (2 (r+3)) / 3^r) % 243)`.
LABEL: NEW (op114_c4_path_rep_B + op114_c4_digit_shift + op114_c4_div_shift_mod). -/
-- LABEL: NEW (op114_c4_path_rep_B + op114_c4_digit_shift + op114_c4_div_shift_mod)
theorem op114_c4_path_rows_B (r j : Nat) (hj : j < 5) :
    digit3 (4 * op114_bx1_Z (op114_c4_mr r)) (r + j) =
      digit3 ((4 * op114_c4_c r * 152 + op114_c4_mr (2 * (r + 3)) / 3 ^ r) % 243) j := by
  rw [op114_c4_digit_shift, my49_digit3_congr _ _ 5 j (op114_c4_div_shift_mod _ _ r (op114_c4_path_rep_B r)) hj,
    op114_c4_rep_div, op114_c4_digit_mod _ j hj] <;>
    rw [show (3 : Nat) ^ 5 = 243 by decide]  -- REPAIR (lane run 53181431467): Mathlib keeps `3 ^ 5`

/-- The residue of the A-path rows: `(c_r·152 + S_(r+3)/3^r) % 243` is `171` for even `r ≥ 3` and `110` for odd `r ≥ 3`.
LABEL: NEW (op114_c4_c152_mod + op114_c4_S_div_even_mod / op114_c4_S_div_odd_mod). -/
-- LABEL: NEW (op114_c4_c152_mod + op114_c4_S_div_even_mod)
theorem op114_c4_path_residue_rows_A_even (r : Nat) (hr : 3 ≤ r) (h : r % 2 = 0) :
    (op114_c4_c r * 152 + op114_c4_S (r + 3) / 3 ^ r) % 243 = 171 := by
  obtain ⟨s, hs⟩ : ∃ s, r = 2 * s := ⟨r / 2, by omega⟩
  subst hs
  rw [Nat.add_mod, op114_c4_c152_mod (2 * s) hr, op114_c4_S_div_even_mod s] <;> decide

-- LABEL: NEW (op114_c4_c152_mod + op114_c4_S_div_odd_mod)
theorem op114_c4_path_residue_rows_A_odd (r : Nat) (hr : 3 ≤ r) (h : r % 2 = 1) :
    (op114_c4_c r * 152 + op114_c4_S (r + 3) / 3 ^ r) % 243 = 110 := by
  obtain ⟨s, hs⟩ : ∃ s, r = 2 * s + 1 := ⟨r / 2, by omega⟩
  subst hs
  rw [Nat.add_mod, op114_c4_c152_mod (2 * s + 1) hr, op114_c4_S_div_odd_mod s] <;> decide

/-- The residue of the B-path rows: `(4 c_r·152 + mr (2(r+3))/3^r) % 243 = 198` for `r ≥ 3`.
LABEL: NEW (op114_c4_four_c152_mod + op114_c4_mr_div_mod). -/
-- LABEL: NEW (op114_c4_four_c152_mod + op114_c4_mr_div_mod)
theorem op114_c4_path_residue_rows_B (r : Nat) (hr : 3 ≤ r) :
    (4 * op114_c4_c r * 152 + op114_c4_mr (2 * (r + 3)) / 3 ^ r) % 243 = 198 := by
  rw [Nat.add_mod, op114_c4_four_c152_mod r hr, op114_c4_mr_div_mod r] <;> decide

/-- **THE EXACT ROWS OF `Z_(mr r)` FOR EVEN `r ≥ 3`**: rows `r..r+4` are `0, 0, 1, 0, 2`.
LABEL: NEW (op114_c4_path_rows_A + op114_c4_path_residue_A_even; the numerals `171 = 00102_3`). -/
-- LABEL: NEW (op114_c4_path_rows_A + op114_c4_path_residue_A_even)
theorem op114_c4_path_rows_A_even (r : Nat) (hr : 3 ≤ r) (h : r % 2 = 0) :
    digit3 (op114_bx1_Z (op114_c4_mr r)) r = 0 ∧ digit3 (op114_bx1_Z (op114_c4_mr r)) (r + 1) = 0 ∧
      digit3 (op114_bx1_Z (op114_c4_mr r)) (r + 2) = 1 ∧ digit3 (op114_bx1_Z (op114_c4_mr r)) (r + 3) = 0 ∧
      digit3 (op114_bx1_Z (op114_c4_mr r)) (r + 4) = 2 := by
  have hd : ∀ j, j < 5 → digit3 (op114_bx1_Z (op114_c4_mr r)) (r + j) = digit3 (171 : Nat) j := by
    intro j hj
    rw [op114_c4_path_rows_A r j hj, op114_c4_path_residue_rows_A_even r hr h]
  exact ⟨hd 0 (by decide), hd 1 (by decide), hd 2 (by decide), hd 3 (by decide), hd 4 (by decide)⟩

/-- **THE EXACT ROWS OF `Z_(mr r)` FOR ODD `r ≥ 3`**: rows `r..r+4` are `2, 0, 0, 1, 1`.
LABEL: NEW (op114_c4_path_rows_A + op114_c4_path_residue_A_odd; the numerals `110 = 20011_3`). -/
-- LABEL: NEW (op114_c4_path_rows_A + op114_c4_path_residue_A_odd)
theorem op114_c4_path_rows_A_odd (r : Nat) (hr : 3 ≤ r) (h : r % 2 = 1) :
    digit3 (op114_bx1_Z (op114_c4_mr r)) r = 2 ∧ digit3 (op114_bx1_Z (op114_c4_mr r)) (r + 1) = 0 ∧
      digit3 (op114_bx1_Z (op114_c4_mr r)) (r + 2) = 0 ∧ digit3 (op114_bx1_Z (op114_c4_mr r)) (r + 3) = 1 ∧
      digit3 (op114_bx1_Z (op114_c4_mr r)) (r + 4) = 1 := by
  have hd : ∀ j, j < 5 → digit3 (op114_bx1_Z (op114_c4_mr r)) (r + j) = digit3 (110 : Nat) j := by
    intro j hj
    rw [op114_c4_path_rows_A r j hj, op114_c4_path_residue_rows_A_odd r hr h]
  exact ⟨hd 0 (by decide), hd 1 (by decide), hd 2 (by decide), hd 3 (by decide), hd 4 (by decide)⟩

/-- **THE EXACT ROWS OF `4 Z_(mr r)` FOR `r ≥ 3`**: rows `r..r+4` are `0, 0, 1, 1, 2`.
LABEL: NEW (op114_c4_path_rows_B + op114_c4_path_residue_B; the numerals `198 = 00112_3`). -/
-- LABEL: NEW (op114_c4_path_rows_B + op114_c4_path_residue_B)
theorem op114_c4_path_rows_B_all (r : Nat) (hr : 3 ≤ r) :
    digit3 (4 * op114_bx1_Z (op114_c4_mr r)) r = 0 ∧ digit3 (4 * op114_bx1_Z (op114_c4_mr r)) (r + 1) = 0 ∧
      digit3 (4 * op114_bx1_Z (op114_c4_mr r)) (r + 2) = 1 ∧
      digit3 (4 * op114_bx1_Z (op114_c4_mr r)) (r + 3) = 1 ∧
      digit3 (4 * op114_bx1_Z (op114_c4_mr r)) (r + 4) = 2 := by
  have hd : ∀ j, j < 5 → digit3 (4 * op114_bx1_Z (op114_c4_mr r)) (r + j) = digit3 (198 : Nat) j := by
    intro j hj
    rw [op114_c4_path_rows_B r j hj, op114_c4_path_residue_rows_B r hr]
  exact ⟨hd 0 (by decide), hd 1 (by decide), hd 2 (by decide), hd 3 (by decide), hd 4 (by decide)⟩

/-- **THE EXACT FIRST-2 ROW ON THE A-PATH, ODD r**: for odd `r ≥ 3`, the first digit 2 of `Z_(mr r)` is at row r.
LABEL: NEW (op114_c4_path_quiet_A + op114_c4_path_rows_A_odd). -/
-- LABEL: NEW (op114_c4_path_quiet_A + op114_c4_path_rows_A_odd)
theorem op114_c4_path_first2_A_odd (r : Nat) (hr : 3 ≤ r) (h : r % 2 = 1) :
    op114_c4_first2 (op114_bx1_Z (op114_c4_mr r)) r :=
  ⟨op114_c4_path_quiet_A r (by omega), (op114_c4_path_rows_A_odd r hr h).1⟩

/-- **THE EXACT FIRST-2 ROW ON THE A-PATH, EVEN r**: for even `r ≥ 4`, the first digit 2 of `Z_(mr r)` is at row `r + 4`.
LABEL: NEW (op114_c4_path_quiet_A + op114_c4_path_rows_A_even). -/
-- LABEL: NEW (op114_c4_path_quiet_A + op114_c4_path_rows_A_even)
theorem op114_c4_path_first2_A_even (r : Nat) (hr : 4 ≤ r) (h : r % 2 = 0) :
    op114_c4_first2 (op114_bx1_Z (op114_c4_mr r)) (r + 4) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := op114_c4_path_rows_A_even r (by omega) h
  refine ⟨?_, h4⟩
  intro q hq
  rcases Nat.lt_or_ge q r with hqr | hqr
  · exact op114_c4_path_quiet_A r (by omega) q hqr
  · have hq4 : q = r ∨ q = r + 1 ∨ q = r + 2 ∨ q = r + 3 := by omega
    rcases hq4 with e | e | e | e <;> subst e <;> simp [h0, h1, h2, h3]

/-- **THE EXACT FIRST-2 ROW ON THE B-PATH**: for `r ≥ 3`, the first digit 2 of `4 Z_(mr r)` is at row `r + 4`.
LABEL: NEW (op114_c4_path_quiet_B + op114_c4_path_rows_B_all). -/
-- LABEL: NEW (op114_c4_path_quiet_B + op114_c4_path_rows_B_all)
theorem op114_c4_path_first2_B (r : Nat) (hr : 3 ≤ r) :
    op114_c4_first2 (4 * op114_bx1_Z (op114_c4_mr r)) (r + 4) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := op114_c4_path_rows_B_all r hr
  refine ⟨?_, h4⟩
  intro q hq
  rcases Nat.lt_or_ge q r with hqr | hqr
  · exact op114_c4_path_quiet_B r (by omega) q hqr
  · have hq4 : q = r ∨ q = r + 1 ∨ q = r + 2 ∨ q = r + 3 := by omega
    rcases hq4 with e | e | e | e <;> subst e <;> simp [h0, h1, h2, h3]


/-! ## 5. The ball count: exactly `2^c` of the `3^c` classes within `3^−(R−c)` of −1/2 survive to depth R -/

/-- From the odometer form to the lift-digits form, for any family: if `X (m + t·3^q) ≡ X m + t·3^q (mod 3^(q+1))`
then rows below q are unchanged and row q advances by t.
LABEL: NEW (MY49 `my49_digit3_congr` + SZ2 `sz2_digit_add_pow(_lt)`; the abstraction of BX1 `op114_bx1_lift_digits`). -/
-- LABEL: NEW (my49_digit3_congr + sz2_digit_add_pow + sz2_digit_add_pow_lt)
theorem op114_c4_lift_digits_of (X : Nat → Nat)
    (hodo : ∀ q t m, X (m + t * 3 ^ q) % 3 ^ (q + 1) = (X m + t * 3 ^ q) % 3 ^ (q + 1)) (q t m : Nat) :
    (∀ p, p < q → digit3 (X (m + t * 3 ^ q)) p = digit3 (X m) p) ∧
      digit3 (X (m + t * 3 ^ q)) q = (digit3 (X m) q + t) % 3 := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [my49_digit3_congr (X (m + t * 3 ^ q)) (X m + t * 3 ^ q) (q + 1) p (hodo q t m) (by omega)]
    exact sz2_digit_add_pow_lt (X m) t q p hp
  · rw [my49_digit3_congr (X (m + t * 3 ^ q)) (X m + t * 3 ^ q) (q + 1) q (hodo q t m) (by omega)]
    exact sz2_digit_add_pow (X m) t q

/-- **The odometer law of the B-family**: `4 Z_(m + t·3^q) ≡ 4 Z_m + t·3^q (mod 3^(q+1))`.
LABEL: NEW (BX1 `op114_bx1_odometer` × 4). -/
-- LABEL: NEW (op114_bx1_odometer)
theorem op114_c4_odometer_B (q t m : Nat) :
    4 * op114_bx1_Z (m + t * 3 ^ q) % 3 ^ (q + 1) = (4 * op114_bx1_Z m + t * 3 ^ q) % 3 ^ (q + 1) := by
  have h := op114_bx1_odometer q t m
  have hmul : 4 * t * 3 ^ q = t * 3 ^ q + t * 3 ^ (q + 1) := by
    rw [show (4 : Nat) * t = t + 3 * t from by omega, Nat.add_mul, Nat.mul_assoc 3 t (3 ^ q),
      Nat.mul_left_comm 3 t (3 ^ q), Nat.mul_comm 3 (3 ^ q), ← Nat.pow_succ]
  calc 4 * op114_bx1_Z (m + t * 3 ^ q) % 3 ^ (q + 1)
      = 4 * (op114_bx1_Z (m + t * 3 ^ q) % 3 ^ (q + 1)) % 3 ^ (q + 1) :=
        (op114_c4_mul_mod_res 4 _ (3 ^ (q + 1))).symm
    _ = 4 * ((op114_bx1_Z m + t * 3 ^ q) % 3 ^ (q + 1)) % 3 ^ (q + 1) := by rw [h]
    _ = (4 * (op114_bx1_Z m + t * 3 ^ q)) % 3 ^ (q + 1) := op114_c4_mul_mod_res 4 _ _
    _ = (4 * op114_bx1_Z m + 4 * t * 3 ^ q) % 3 ^ (q + 1) := by rw [Nat.mul_add, ← Nat.mul_assoc]
    _ = (4 * op114_bx1_Z m + t * 3 ^ q) % 3 ^ (q + 1) := by
        rw [hmul, ← Nat.add_assoc, Nat.mul_comm t (3 ^ (q + 1)), Nat.add_mul_mod_self_left]

/-- The lift-digits law of the B-family.
LABEL: NEW (op114_c4_lift_digits_of + op114_c4_odometer_B). -/
-- LABEL: NEW (op114_c4_lift_digits_of + op114_c4_odometer_B)
theorem op114_c4_lift_digits_B (q t m : Nat) :
    (∀ p, p < q → digit3 (4 * op114_bx1_Z (m + t * 3 ^ q)) p = digit3 (4 * op114_bx1_Z m) p) ∧
      digit3 (4 * op114_bx1_Z (m + t * 3 ^ q)) q = (digit3 (4 * op114_bx1_Z m) q + t) % 3 :=
  op114_c4_lift_digits_of (fun m => 4 * op114_bx1_Z m) op114_c4_odometer_B q t m

/-- **THE SUBTREE COUNT** (both trees): above a node whose state is quiet below row r, exactly `2^c` of the `3^c`
lifts `n + t·3^r` (`t < 3^c`) have their state quiet below row `r + c`.
LABEL: NEW (the lift-digits law × SZ2 `sz2_count_three_blocks` + `sz2_count_exchange`; BX1's `op114_bx1_A_count`
relative to a node). -/
-- LABEL: NEW (lift-digits law + sz2_count_three_blocks + sz2_count_exchange)
theorem op114_c4_subtree_count (X : Nat → Nat)
    (hlift : ∀ q t m, (∀ p, p < q → digit3 (X (m + t * 3 ^ q)) p = digit3 (X m) p) ∧
      digit3 (X (m + t * 3 ^ q)) q = (digit3 (X m) q + t) % 3)
    (n r : Nat) (h : sz2Quiet (X n) r = true) :
    ∀ c, sz2Count (fun t => sz2Quiet (X (n + t * 3 ^ r)) (r + c)) (3 ^ c) = 2 ^ c := by
  intro c
  induction c with
  | zero =>
      have h1 : sz2Count (fun t => sz2Quiet (X (n + t * 3 ^ r)) (r + 0)) (3 ^ 0)
          = sz2Count (fun t => sz2Quiet (X (n + t * 3 ^ r)) (r + 0)) 0 +
            (bif sz2Quiet (X (n + 0 * 3 ^ r)) (r + 0) then 1 else 0) := by
        rw [show (3 ^ 0 : Nat) = 0 + 1 from rfl]
        exact sz2_count_succ _ 0
      have h0 : sz2Count (fun t => sz2Quiet (X (n + t * 3 ^ r)) (r + 0)) 0 = 0 := rfl
      rw [h1, h0, Nat.zero_add, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.pow_zero, h] <;> rfl
  | succ c ih =>
      rw [show r + (c + 1) = r + c + 1 from (Nat.add_assoc r c 1).symm]
      have hg : ∀ t, digit3 (X (n + t * 3 ^ r)) (r + c) < 3 := fun t => op114_pf_digit3_lt_three _ _
      have hex := sz2_count_exchange (fun t => sz2Quiet (X (n + t * 3 ^ r)) (r + c))
        (fun t => digit3 (X (n + t * 3 ^ r)) (r + c)) hg (3 ^ c)
      have hidx : ∀ t s, n + (t + s * 3 ^ c) * 3 ^ r = (n + t * 3 ^ r) + s * 3 ^ (r + c) := by
        intro t s
        rw [Nat.add_mul, Nat.mul_assoc s (3 ^ c) (3 ^ r), ← Nat.pow_add, Nat.add_comm c r, ← Nat.add_assoc]
      have hb (s : Nat) : sz2Count (fun t => sz2Quiet (X (n + (t + s * 3 ^ c) * 3 ^ r)) (r + c + 1)) (3 ^ c) =
          sz2Count (fun t => sz2Quiet (X (n + t * 3 ^ r)) (r + c) &&
            ((digit3 (X (n + t * 3 ^ r)) (r + c) + s) % 3 != 2)) (3 ^ c) := by
        apply sz2_count_congr
        intro t _
        have hd := hlift (r + c) s (n + t * 3 ^ r)
        have heq : X (n + (t + s * 3 ^ c) * 3 ^ r) = X ((n + t * 3 ^ r) + s * 3 ^ (r + c)) := by
          rw [hidx t s]
        rw [heq, sz2Quiet, hd.2, sz2_quiet_congr _ _ (r + c) hd.1, Bool.and_comm]
      have hsplit : 3 ^ (c + 1) = 3 ^ c + (3 ^ c + 3 ^ c) := by rw [Nat.pow_succ]; omega
      rw [hsplit, sz2_count_three_blocks, hb 0, hb 1, hb 2, hex, ih, Nat.pow_succ]
      omega

/-- Counting nothing: `sz2Count (fun _ => false) k = 0`.
LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem op114_c4_count_zero : ∀ k, sz2Count (fun _ : Nat => false) k = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [sz2Count, ih]; rfl

/-- Counting a single hit: `sz2Count (fun r => if r = b then q else false) k = bif q then 1 else 0` (`b < k`).
LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem op114_c4_count_hit (q : Bool) (k b : Nat) (hb : b < k) :
    sz2Count (fun r => if r = b then q else false) k = (bif q then 1 else 0) := by
  induction k generalizing b with
  | zero => omega
  | succ k ih =>
      rw [sz2Count]
      rcases Nat.lt_or_ge b k with h | h
      · rw [ih b h, if_neg (by omega : ¬ ((k : Nat) = b))]
        cases q <;> rfl
      · have hb' : b = k := by omega
        rw [hb']
        have hzero : sz2Count (fun r => if r = k then q else false) k = 0 := by
          rw [← op114_c4_count_zero k]
          apply sz2_count_congr
          intro r hr
          rw [if_neg (by omega : ¬ (r = k))]
        rw [hzero, if_pos rfl]
        cases q <;> rfl

/-- **The reindexation lemma**: the elements `m < k · n` with `m % k = b` (`b < k`) are `b + t · k`, `t < n`.
LABEL: NEW (SZ2 `sz2_count_add` + `sz2_count_congr`). -/
-- LABEL: NEW (sz2_count_add + sz2_count_congr)
theorem op114_c4_count_mod (P : Nat → Bool) (k b n : Nat) (hb : b < k) :
    sz2Count (fun m => P m && decide (m % k = b)) (k * n) = sz2Count (fun t => P (b + t * k)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hsplit : k * (n + 1) = k * n + k := by rw [Nat.mul_add, Nat.mul_one]
      rw [hsplit, sz2_count_add, ih, sz2Count]
      have hmod : ∀ r, r < k → (k * n + r) % k = r := by
        intro r hr
        rw [Nat.add_comm (k * n) r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      have hcongr : sz2Count (fun r => if r = b then P (k * n + b) else false) k =
          sz2Count (fun r => P (k * n + r) && decide ((k * n + r) % k = b)) k := by
        apply sz2_count_congr
        intro r hr
        by_cases e : r = b
        · rw [if_pos e, e, hmod b hb, decide_eq_true rfl, Bool.and_true]
        · rw [if_neg e, hmod r hr, decide_eq_false e, Bool.and_false]
      have hblock : sz2Count (fun r => P (k * n + r) && decide ((k * n + r) % k = b)) k =
          (bif P (k * n + b) then 1 else 0) := by
        rw [← hcongr, op114_c4_count_hit _ _ _ hb]
      rw [hblock, Nat.mul_comm k n, Nat.add_comm (n * k) b]

/-- **THE BALL COUNT**: at depth `r + c`, exactly `2^c` of the indices below `3^(r+c)` that survive in the A-tree lie
in the class of `mr r` modulo `3^r` — the ball of radius `3^−r` around −1/2 (which has `3^c` classes at depth `r + c`).
LABEL: NEW (op114_c4_subtree_count + op114_c4_count_mod). -/
-- LABEL: NEW (op114_c4_subtree_count + op114_c4_count_mod)
theorem op114_c4_ball_count_A (r c : Nat) (hr : 1 ≤ r) :
    sz2Count (fun m => sz2Quiet (op114_bx1_Z m) (r + c) && decide (m % 3 ^ r = op114_c4_mr r)) (3 ^ (r + c)) =
      2 ^ c := by
  rw [show 3 ^ (r + c) = 3 ^ r * 3 ^ c from by rw [← Nat.pow_add]]
  rw [op114_c4_count_mod (fun m => sz2Quiet (op114_bx1_Z m) (r + c)) (3 ^ r) (op114_c4_mr r) (3 ^ c)
    (op114_c4_mr_lt r)]
  exact op114_c4_subtree_count op114_bx1_Z op114_bx1_lift_digits (op114_c4_mr r) r
    ((sz2_quiet_iff _ _).mpr (op114_c4_path_quiet_A r hr)) c

/-- **THE BALL COUNT (B-tree)**.
LABEL: NEW (op114_c4_subtree_count + op114_c4_count_mod). -/
-- LABEL: NEW (op114_c4_subtree_count + op114_c4_count_mod)
theorem op114_c4_ball_count_B (r c : Nat) (hr : 1 ≤ r) :
    sz2Count (fun m => sz2Quiet (4 * op114_bx1_Z m) (r + c) && decide (m % 3 ^ r = op114_c4_mr r)) (3 ^ (r + c)) =
      2 ^ c := by
  rw [show 3 ^ (r + c) = 3 ^ r * 3 ^ c from by rw [← Nat.pow_add]]
  rw [op114_c4_count_mod (fun m => sz2Quiet (4 * op114_bx1_Z m) (r + c)) (3 ^ r) (op114_c4_mr r) (3 ^ c)
    (op114_c4_mr_lt r)]
  exact op114_c4_subtree_count (fun m => 4 * op114_bx1_Z m) op114_c4_lift_digits_B (op114_c4_mr r) r
    ((sz2_quiet_iff _ _).mpr (op114_c4_path_quiet_B r hr)) c

/-- A positive count exhibits an element.
LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem op114_c4_count_pos (f : Nat → Bool) : ∀ N, 0 < sz2Count f N → ∃ m, m < N ∧ f m = true := by
  intro N
  induction N with
  | zero =>
      intro h
      have h0 : sz2Count f 0 = 0 := rfl
      omega
  | succ N ih =>
      intro h
      rw [sz2Count] at h
      cases hfn : f N with
      | true => exact ⟨N, Nat.lt_succ_self N, hfn⟩
      | false =>
          have hb : (bif f N then 1 else 0) = 0 := by simp [hfn]
          have hlt : 0 < sz2Count f N := by omega
          obtain ⟨m, hm, hf⟩ := ih hlt
          exact ⟨m, Nat.lt_succ_of_lt hm, hf⟩

/-- The partition of a count by a test.
LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem op114_c4_count_partition (P Q : Nat → Bool) : ∀ N,
    sz2Count (fun m => P m && Q m) N + sz2Count (fun m => P m && !Q m) N = sz2Count P N := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [sz2Count, sz2Count, sz2Count]
      generalize hP : P N = p
      generalize hQ : Q N = q
      cases p <;> cases q <;> simp <;> omega

/-- **THE TREE IS NOT A SPIRAL AROUND −1/2 (A-tree)**: for every `r ≥ 1` and `c`, the depth-`r + c` survivors of the
A-tree number `2^(r+c)` (BX1), of which exactly `2^c` lie in the ball of radius `3^−r` around −1/2; hence at least
`2^(r+c) − 2^c ≥ 2^c` survivors lie outside the ball.
LABEL: NEW (BX1 `op114_bx1_A_count` + op114_c4_ball_count_A + the partition). -/
-- LABEL: NEW (op114_bx1_A_count + op114_c4_ball_count_A + op114_c4_count_partition)
theorem op114_c4_outside_ball_A (r c : Nat) (hr : 1 ≤ r) :
    ∃ m, m < 3 ^ (r + c) ∧ sz2QuietBelow (op114_bx1_Z m) (r + c) ∧ m % 3 ^ r ≠ op114_c4_mr r := by
  have hpart := op114_c4_count_partition (fun m => sz2Quiet (op114_bx1_Z m) (r + c))
    (fun m => decide (m % 3 ^ r = op114_c4_mr r)) (3 ^ (r + c))
  have hin := op114_c4_ball_count_A r c hr
  have htot := op114_bx1_A_count (r + c)
  rw [hin, htot] at hpart
  have hpos : 0 < sz2Count (fun m => sz2Quiet (op114_bx1_Z m) (r + c) && !decide (m % 3 ^ r = op114_c4_mr r))
      (3 ^ (r + c)) := by
    have hpow : 2 ^ (r + c) = 2 ^ r * 2 ^ c := by rw [← Nat.pow_add]
    have h2 : 2 ≤ 2 ^ r := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hr)
    have hge : 2 * 2 ^ c ≤ 2 ^ r * 2 ^ c := Nat.mul_le_mul_right _ h2
    have hc : 0 < 2 ^ c := Nat.pow_pos (by decide)
    omega
  obtain ⟨m, hm, hf⟩ := op114_c4_count_pos _ _ hpos
  refine ⟨m, hm, ?_, ?_⟩
  · exact (sz2_quiet_iff _ _).mp (Bool.and_eq_true_iff.mp hf).1
  · have hn : (!decide (m % 3 ^ r = op114_c4_mr r)) = true := (Bool.and_eq_true_iff.mp hf).2
    rw [Bool.not_eq_true'] at hn
    exact of_decide_eq_false hn

/-- **THE TREE IS NOT A SPIRAL AROUND −1/2 (B-tree)**.
LABEL: NEW (BX1 `op114_bx1_B_count` + op114_c4_ball_count_B + the partition). -/
-- LABEL: NEW (op114_bx1_B_count + op114_c4_ball_count_B + op114_c4_count_partition)
theorem op114_c4_outside_ball_B (r c : Nat) (hr : 1 ≤ r) :
    ∃ m, m < 3 ^ (r + c) ∧ sz2QuietBelow (4 * op114_bx1_Z m) (r + c) ∧ m % 3 ^ r ≠ op114_c4_mr r := by
  have hpart := op114_c4_count_partition (fun m => sz2Quiet (4 * op114_bx1_Z m) (r + c))
    (fun m => decide (m % 3 ^ r = op114_c4_mr r)) (3 ^ (r + c))
  have hin := op114_c4_ball_count_B r c hr
  have htot := op114_bx1_B_count (r + c)
  rw [hin, htot] at hpart
  have hpos : 0 < sz2Count (fun m => sz2Quiet (4 * op114_bx1_Z m) (r + c) && !decide (m % 3 ^ r = op114_c4_mr r))
      (3 ^ (r + c)) := by
    have hpow : 2 ^ (r + c) = 2 ^ r * 2 ^ c := by rw [← Nat.pow_add]
    have h2 : 2 ≤ 2 ^ r := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hr)
    have hge : 2 * 2 ^ c ≤ 2 ^ r * 2 ^ c := Nat.mul_le_mul_right _ h2
    have hc : 0 < 2 ^ c := Nat.pow_pos (by decide)
    omega
  obtain ⟨m, hm, hf⟩ := op114_c4_count_pos _ _ hpos
  refine ⟨m, hm, ?_, ?_⟩
  · exact (sz2_quiet_iff _ _).mp (Bool.and_eq_true_iff.mp hf).1
  · have hn : (!decide (m % 3 ^ r = op114_c4_mr r)) = true := (Bool.and_eq_true_iff.mp hf).2
    rw [Bool.not_eq_true'] at hn
    exact of_decide_eq_false hn


/-! ## 6. The lifts at the path node: which two of the three survive -/

/-- **The lifts at the path node (A-tree, even `r ≥ 3`)**: the lifts `mr r + t·3^r` with `Z` quiet below row `r + 1`
are exactly `t = 0` and `t = 1` — `t = 1` is `mr (r + 1)`, the lift closest to −1/2.
LABEL: NEW (op114_c4_path_rows_A_even + BX1 `op114_bx1_lift_digits`). -/
-- LABEL: NEW (op114_c4_path_rows_A_even + op114_bx1_lift_digits)
theorem op114_c4_path_lifts_A_even (r : Nat) (hr : 3 ≤ r) (h : r % 2 = 0) :
    ∀ t, t < 3 → (sz2QuietBelow (op114_bx1_Z (op114_c4_mr r + t * 3 ^ r)) (r + 1) ↔ t = 0 ∨ t = 1) := by
  intro t ht
  have hd := op114_bx1_lift_digits r t (op114_c4_mr r)
  have h0 : digit3 (op114_bx1_Z (op114_c4_mr r)) r = 0 := (op114_c4_path_rows_A_even r hr h).1
  have hdigit : digit3 (op114_bx1_Z (op114_c4_mr r + t * 3 ^ r)) r = t := by
    rw [hd.2, h0]
    omega
  constructor
  · intro hq
    have := hq r (Nat.lt_succ_self r)
    rw [hdigit] at this
    omega
  · intro ht' q hq
    rcases Nat.lt_or_ge q r with hqr | hqr
    · rw [hd.1 q hqr]
      exact op114_c4_path_quiet_A r (by omega) q hqr
    · have hqr' : q = r := by omega
      subst hqr'
      rw [hdigit]
      omega

/-- **The lifts at the path node (A-tree, odd `r ≥ 3`)**: the surviving lifts are `t = 1` (the path) and `t = 2`.
LABEL: NEW (op114_c4_path_rows_A_odd + BX1 `op114_bx1_lift_digits`). -/
-- LABEL: NEW (op114_c4_path_rows_A_odd + op114_bx1_lift_digits)
theorem op114_c4_path_lifts_A_odd (r : Nat) (hr : 3 ≤ r) (h : r % 2 = 1) :
    ∀ t, t < 3 → (sz2QuietBelow (op114_bx1_Z (op114_c4_mr r + t * 3 ^ r)) (r + 1) ↔ t = 1 ∨ t = 2) := by
  intro t ht
  have hd := op114_bx1_lift_digits r t (op114_c4_mr r)
  have h0 : digit3 (op114_bx1_Z (op114_c4_mr r)) r = 2 := (op114_c4_path_rows_A_odd r hr h).1
  have hdigit : digit3 (op114_bx1_Z (op114_c4_mr r + t * 3 ^ r)) r = (2 + t) % 3 := by
    rw [hd.2, h0]
  constructor
  · intro hq
    have := hq r (Nat.lt_succ_self r)
    rw [hdigit] at this
    omega
  · intro ht' q hq
    rcases Nat.lt_or_ge q r with hqr | hqr
    · rw [hd.1 q hqr]
      exact op114_c4_path_quiet_A r (by omega) q hqr
    · have hqr' : q = r := by omega
      subst hqr'
      rw [hdigit]
      omega

/-- **The lifts at the path node (B-tree, `r ≥ 3`)**: the surviving lifts are `t = 0` and `t = 1` (the path).
LABEL: NEW (op114_c4_path_rows_B_all + op114_c4_lift_digits_B). -/
-- LABEL: NEW (op114_c4_path_rows_B_all + op114_c4_lift_digits_B)
theorem op114_c4_path_lifts_B (r : Nat) (hr : 3 ≤ r) :
    ∀ t, t < 3 → (sz2QuietBelow (4 * op114_bx1_Z (op114_c4_mr r + t * 3 ^ r)) (r + 1) ↔ t = 0 ∨ t = 1) := by
  intro t ht
  have hd := op114_c4_lift_digits_B r t (op114_c4_mr r)
  have h0 : digit3 (4 * op114_bx1_Z (op114_c4_mr r)) r = 0 := (op114_c4_path_rows_B_all r hr).1
  have hdigit : digit3 (4 * op114_bx1_Z (op114_c4_mr r + t * 3 ^ r)) r = t := by
    rw [hd.2, h0]
    omega
  constructor
  · intro hq
    have := hq r (Nat.lt_succ_self r)
    rw [hdigit] at this
    omega
  · intro ht' q hq
    rcases Nat.lt_or_ge q r with hqr | hqr
    · rw [hd.1 q hqr]
      exact op114_c4_path_quiet_B r (by omega) q hqr
    · have hqr' : q = r := by omega
      subst hqr'
      rw [hdigit]
      omega


/-! ## Axioms of every public theorem (must be `propext`, `Classical.choice`, `Quot.sound` only). -/
#print axioms op114_c4_S_succ
#print axioms op114_c4_mr_succ
#print axioms op114_c4_S_closed
#print axioms op114_c4_mr_closed
#print axioms op114_c4_mr_lt
#print axioms op114_c4_digit_succ
#print axioms op114_c4_S_digits
#print axioms op114_c4_mr_digits
#print axioms op114_c4_mul_mod_res
#print axioms op114_c4_unit_cancel_eight
#print axioms op114_c4_odd_pow
#print axioms op114_c4_pow_two_dvd
#print axioms op114_c4_pow_eight_dvd
#print axioms op114_c4_c_closed
#print axioms op114_c4_path_identity
#print axioms op114_c4_mul_sub_one_mod
#print axioms op114_c4_path_residue
#print axioms op114_c4_path_digits_A
#print axioms op114_c4_add_mul_mod
#print axioms op114_c4_path_residue_B
#print axioms op114_c4_path_digits_B
#print axioms op114_c4_path_quiet_A
#print axioms op114_c4_path_quiet_B
#print axioms op114_c4_path_quiet
#print axioms op114_c4_path_digit_even
#print axioms op114_c4_path_digit_odd
#print axioms op114_c4_ball_A
#print axioms op114_c4_ball_B
#print axioms op114_c4_lift_trit
#print axioms op114_c4_lift_exists
#print axioms op114_c4_neighbour_B
#print axioms op114_c4_neighbour_A
#print axioms op114_c4_mr_split
#print axioms op114_c4_mr_mod
#print axioms op114_c4_ball_mod
#print axioms op114_c4_first2_B
#print axioms op114_c4_first2_A_even
#print axioms op114_c4_first2_A_odd
#print axioms op114_c4_cubic
#print axioms op114_c4_c_rec
#print axioms op114_c4_c_stable_step
#print axioms op114_c4_c_stable
#print axioms op114_c4_c_three_mod
#print axioms op114_c4_c_mod
#print axioms op114_c4_inv_eight
#print axioms op114_c4_digit_shift
#print axioms op114_c4_div_shift_mod
#print axioms op114_c4_S_div_nine
#print axioms op114_c4_S_div_nine_pow
#print axioms op114_c4_S_mod
#print axioms op114_c4_S_mod_81
#print axioms op114_c4_four_S
#print axioms op114_c4_mr_residue243
#print axioms op114_c4_mr_div
#print axioms op114_c4_path_rep_A
#print axioms op114_c4_path_rep_B
#print axioms op114_c4_rep_div
#print axioms op114_c4_digit_mod
#print axioms op114_c4_S_div_even
#print axioms op114_c4_S_div_odd
#print axioms op114_c4_S_div_even_mod
#print axioms op114_c4_S_div_odd_mod
#print axioms op114_c4_mr_div_mod
#print axioms op114_c4_c152_mod
#print axioms op114_c4_four_c152_mod
#print axioms op114_c4_path_rows_A
#print axioms op114_c4_path_rows_B
#print axioms op114_c4_path_residue_rows_A_even
#print axioms op114_c4_path_residue_rows_A_odd
#print axioms op114_c4_path_residue_rows_B
#print axioms op114_c4_path_rows_A_even
#print axioms op114_c4_path_rows_A_odd
#print axioms op114_c4_path_rows_B_all
#print axioms op114_c4_path_first2_A_odd
#print axioms op114_c4_path_first2_A_even
#print axioms op114_c4_path_first2_B
#print axioms op114_c4_lift_digits_of
#print axioms op114_c4_odometer_B
#print axioms op114_c4_lift_digits_B
#print axioms op114_c4_subtree_count
#print axioms op114_c4_count_zero
#print axioms op114_c4_count_hit
#print axioms op114_c4_count_mod
#print axioms op114_c4_ball_count_A
#print axioms op114_c4_ball_count_B
#print axioms op114_c4_count_pos
#print axioms op114_c4_count_partition
#print axioms op114_c4_outside_ball_A
#print axioms op114_c4_outside_ball_B
#print axioms op114_c4_path_lifts_A_even
#print axioms op114_c4_path_lifts_A_odd
#print axioms op114_c4_path_lifts_B
