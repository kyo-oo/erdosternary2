-- Operation 114, seat B2 (wave 20, session 3): THE SPINE OF THE Z-CHART AND ITS HIGHER TERMS.
-- Repository mathematics only (GST framework): the repunit state `Z_m` of BX1RepunitReductionLaw
-- (`Z_0 = 0`, `Z_(m+1) = 64 Z_m + 7`, `9 Z_m + 1 = 64^m`), its divisibility law `3^L ∣ Z_t ↔ 3^L ∣ t`,
-- the digit congruence `my49_digit3_congr` of MY49QuietTilingLaw, the row identifications of BX1 and the
-- monolith's `hasTernaryTwo_of_digit`.  Core tactics only (no Mathlib lemma): exact, refine, obtain, induction,
-- rw, simp only (core lemmas), omega, decide on closed numerals.  No sorry / admit / axiom / native_decide /
-- set_option.
-- Every theorem is preceded by a `-- LABEL:` line (NEW, or RESTATEMENT of the repository theorem it combines).
-- CONTENTS:
--   §1 THE MULTIPLICATIVE LAW `Z_(u·m) = u * Z_m + 9 * Z_m * Z_m * Q` (the binomial law of `64^(u·m) = (64^m)^u`)
--      and THE SPINE `Z_(u·3^j) ≡ u * Z_(3^j) (mod 3^(2j+2))`
--   §2 the unit `E_j := Z_(3^j) / 3^j` (the repository's Nat-level approximation of u* = log(4)/3:
--      `E_j = (4^(3^(j+1)) - 1) / 3^(j+2)`), the spine in u* form, the rows of the chart j:
--      rows `< j` are 0, rows `j .. 2j+1` are the trits `0 .. j+1` of `u * E_j`; THE DEATH-ROW THEOREM
--   §3 the recursion of `E` (the repository's stabilised recursion of e(s) = (4^(3^s)-1)/3^(s+1), `E_j = e(j+1)`),
--      `E_j ≡ 1 (mod 3)`, its digit stability, and the kernel numerals `E_0 = 7`, `E_1 = 9709`
--   §4 THE SPARSE-FAMILY DEATH ROWS: first2(Z_(3^j)) = j+1 (j ≥ 1), first2(Z_(2·3^j)) = j,
--      first2(Z_(5·3^j)) = j, first2(Z_(10·3^j)) = j+1 (j ≥ 1); and the instances of the target
--      `4 ^ (3·3^j)`, `4 ^ (2·3^(j+1))`, `4 ^ (5·3^(j+1))`, `4 ^ (10·3^(j+1))`
-- NOT IN THIS FILE (VERIFIED numerically in the seat report, not formalised): the second term
-- `Z_(u·3^j) = u Z_(3^j) + 9 C(u,2) Z_(3^j)^2 + 3^(3j+3) Q`, the row law for row `2j+2`, and the
-- families u = 4, 7.  The family u = 7 is NOT `2j+2 for all j ≥ 4`: it is `2j+2` for `4 ≤ j ≤ 9` only.
-- THE TARGET (every `4^K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE: the spine covers rows
-- `j .. 2j+1` of `Z_(u·3^j)` only; what happens above row `2j+2` for the surviving classes is the target.
import ErdosTernary2
import MY49QuietTilingLaw
import BX1RepunitReductionLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 1. The multiplicative law and the spine -/

/-- The quadratic binomial law: `(1 + x) ^ u = 1 + u * x + x * x * Q` for some `Q`.
LABEL: NEW (elementary, by induction on `u`; the repository's `binom_quad` of lean-tree/spine.lean). -/
-- LABEL: NEW
theorem op114_b2_binom_quad (x : Nat) : ∀ u : Nat, ∃ Q : Nat, (1 + x) ^ u = 1 + u * x + x * x * Q := by
  intro u
  induction u with
  | zero => exact ⟨0, by simp⟩
  | succ u ih =>
      obtain ⟨Q, hQ⟩ := ih
      refine ⟨Q + u + x * Q, ?_⟩
      rw [Nat.pow_succ, hQ]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm,
        Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- THE MULTIPLICATIVE LAW of the repunit state: `Z_(u·m) = u * Z_m + 9 * Z_m * Z_m * Q`
(from `64^(u·m) = (64^m)^u` and `64^m = 1 + 9 Z_m`).
LABEL: NEW (BX1 `op114_bx1_Z_pow` + `op114_b2_binom_quad`). -/
-- LABEL: NEW (BX1 op114_bx1_Z_pow + op114_b2_binom_quad)
theorem op114_b2_Z_mul (u m : Nat) :
    ∃ Q : Nat, op114_bx1_Z (u * m) = u * op114_bx1_Z m + 9 * op114_bx1_Z m * op114_bx1_Z m * Q := by
  have h1 : 64 ^ (u * m) = (64 ^ m) ^ u := by rw [Nat.mul_comm, Nat.pow_mul]
  have h2 : 64 ^ m = 1 + 9 * op114_bx1_Z m := by have := op114_bx1_Z_pow m; omega
  have h3 : 9 * op114_bx1_Z (u * m) + 1 = 64 ^ (u * m) := op114_bx1_Z_pow (u * m)
  obtain ⟨Q, hQ⟩ := op114_b2_binom_quad (9 * op114_bx1_Z m) u
  rw [h1, h2, hQ] at h3
  refine ⟨Q, ?_⟩
  have h4 : u * (9 * op114_bx1_Z m) = 9 * (u * op114_bx1_Z m) := Nat.mul_left_comm u 9 _
  have h5 : 9 * op114_bx1_Z m * (9 * op114_bx1_Z m) * Q = 9 * (9 * op114_bx1_Z m * op114_bx1_Z m * Q) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [h4, h5] at h3
  omega

/-- THE SPINE (divisibility form): if `3^j ∣ Z_m` then `Z_(u·m) ≡ u * Z_m (mod 3^(2j+2))`.
LABEL: NEW (op114_b2_Z_mul). -/
-- LABEL: NEW (op114_b2_Z_mul)
theorem op114_b2_spine_of_dvd (u m j : Nat) (h : 3 ^ j ∣ op114_bx1_Z m) :
    op114_bx1_Z (u * m) % 3 ^ (2 * j + 2) = (u * op114_bx1_Z m) % 3 ^ (2 * j + 2) := by
  obtain ⟨Q, hQ⟩ := op114_b2_Z_mul u m
  rw [hQ]
  obtain ⟨c, hc⟩ := h
  have hp : 3 ^ (2 * j + 2) = 9 * (3 ^ j * 3 ^ j) := by
    have h1 : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [show 2 * j + 2 = (j + 1) * 2 by omega, Nat.pow_mul, h1, show (9 : Nat) = 3 * 3 from rfl]
    simp only [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hdvd : 3 ^ (2 * j + 2) ∣ 9 * op114_bx1_Z m * op114_bx1_Z m * Q := by
    rw [hp, hc]
    exact ⟨c * c * Q, by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]⟩
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, Nat.add_mul_mod_self_left]

/-- THE SPINE: `Z_(u·3^j) ≡ u * Z_(3^j) (mod 3^(2j+2))`.  The second term of the chart starts at row `2j+2`.
LABEL: NEW (op114_b2_spine_of_dvd + BX1 `op114_bx1_Z_dvd_iff`). -/
-- LABEL: NEW (op114_b2_spine_of_dvd + BX1 op114_bx1_Z_dvd_iff)
theorem op114_b2_spine (u j : Nat) :
    op114_bx1_Z (u * 3 ^ j) % 3 ^ (2 * j + 2) = (u * op114_bx1_Z (3 ^ j)) % 3 ^ (2 * j + 2) :=
  op114_b2_spine_of_dvd u (3 ^ j) j ((op114_bx1_Z_dvd_iff j (3 ^ j)).2 (by exact ⟨1, (Nat.mul_one _).symm⟩))


/-! ## 2. The unit `E_j = Z_(3^j) / 3^j` (the repository's Nat-level u*) and the rows of the chart -/

/-- The repository's Nat-level approximation of `u* = log(4)/3`: `E_j := Z_(3^j) / 3^j`
(so `E_j = (4^(3^(j+1)) - 1) / 3^(j+2)`: the limit `(4^(3^t) - 1)/3^(t+1)` at `t = j + 1`). -/
-- LABEL: NEW (definitional)
def op114_b2_E (j : Nat) : Nat := op114_bx1_Z (3 ^ j) / 3 ^ j

/-- `3^j * E_j = Z_(3^j)`.
LABEL: NEW (BX1 `op114_bx1_Z_dvd_iff`). -/
-- LABEL: NEW (BX1 op114_bx1_Z_dvd_iff)
theorem op114_b2_E_mul (j : Nat) : 3 ^ j * op114_b2_E j = op114_bx1_Z (3 ^ j) := by
  unfold op114_b2_E
  exact (Nat.mul_comm _ _).trans (Nat.div_mul_cancel ((op114_bx1_Z_dvd_iff j (3 ^ j)).2 (Nat.dvd_refl _)))

/-- `E_j` is the repository's limit value: `E_j = (4^(3^(j+1)) - 1) / 3^(j+2)`.
LABEL: NEW (BX1 `op114_bx1_Z_pow` + `op114_b2_E_mul`). -/
-- LABEL: NEW (BX1 op114_bx1_Z_pow + op114_b2_E_mul)
theorem op114_b2_E_limit (j : Nat) : op114_b2_E j = (4 ^ (3 ^ (j + 1)) - 1) / 3 ^ (j + 2) := by
  have h : 9 * op114_bx1_Z (3 ^ j) + 1 = 64 ^ (3 ^ j) := op114_bx1_Z_pow (3 ^ j)
  have h64 : 64 ^ (3 ^ j) = 4 ^ (3 ^ (j + 1)) := by
    rw [show 3 ^ (j + 1) = 3 * 3 ^ j from by rw [Nat.pow_succ, Nat.mul_comm], Nat.pow_mul]
  have hZ : op114_bx1_Z (3 ^ j) = (4 ^ (3 ^ (j + 1)) - 1) / 9 := by
    rw [h64] at h
    exact (Nat.div_eq_of_eq_mul_left (show 0 < 9 by decide) (by omega)).symm
  unfold op114_b2_E
  rw [hZ, Nat.div_div_eq_div_mul]
  congr 1
  have hp : 3 ^ (j + 2) = 9 * 3 ^ j := by
    rw [show j + 2 = (j + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc,
      show (3 : Nat) * 3 = 9 from rfl, Nat.mul_comm]
  exact hp.symm

/-- THE SPINE IN u* FORM: `Z_(u·3^j) ≡ 3^j * u * E_j (mod 3^(2j+2))`.
LABEL: NEW (op114_b2_spine + op114_b2_E_mul). -/
-- LABEL: NEW (op114_b2_spine + op114_b2_E_mul)
theorem op114_b2_spine_ustar (u j : Nat) :
    op114_bx1_Z (u * 3 ^ j) % 3 ^ (2 * j + 2) = (3 ^ j * (u * op114_b2_E j)) % 3 ^ (2 * j + 2) := by
  rw [op114_b2_spine u j]
  congr 1
  rw [← op114_b2_E_mul j]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Digit shift: row `j + q` of `3^j * y` is row `q` of `y`. -/
-- LABEL: NEW (definitional)
theorem op114_b2_digit_shift (j q y : Nat) : digit3 (3 ^ j * y) (j + q) = digit3 y q := by
  unfold digit3
  have h1 : 3 ^ j * y / 3 ^ (j + q) = y / 3 ^ q := by
    rw [show j + q = q + j by omega, Nat.pow_add, Nat.mul_comm (3 ^ q) (3 ^ j), ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  rw [h1]

/-- Rows `0 .. j-1` of `Z_(u·3^j)` are zero (`3^j ∣ Z_(u·3^j)`).
LABEL: NEW (op114_b2_Z_mul + BX1 `op114_bx1_Z_dvd_iff` + MY49 `my49_digit3_congr`). -/
-- LABEL: NEW (op114_b2_Z_mul + BX1 op114_bx1_Z_dvd_iff + MY49 my49_digit3_congr)
theorem op114_b2_rows_zero (u j q : Nat) (h : q < j) : digit3 (op114_bx1_Z (u * 3 ^ j)) q = 0 := by
  have hd : 3 ^ j ∣ op114_bx1_Z (u * 3 ^ j) := by
    obtain ⟨Q, hQ⟩ := op114_b2_Z_mul u (3 ^ j)
    have hZ : 3 ^ j ∣ op114_bx1_Z (3 ^ j) := (op114_bx1_Z_dvd_iff j (3 ^ j)).2 (Nat.dvd_refl _)
    rw [hQ]
    have h3 : 3 ^ j ∣ op114_bx1_Z (3 ^ j) * (op114_bx1_Z (3 ^ j) * Q) :=
      Nat.dvd_mul_right_of_dvd hZ _
    have h4 : 3 ^ j ∣ (op114_bx1_Z (3 ^ j) * (op114_bx1_Z (3 ^ j) * Q)) * 9 :=
      Nat.dvd_mul_right_of_dvd h3 9
    have h5 : 9 * op114_bx1_Z (3 ^ j) * op114_bx1_Z (3 ^ j) * Q =
        op114_bx1_Z (3 ^ j) * (op114_bx1_Z (3 ^ j) * Q) * 9 := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [h5]
    simpa only [Nat.mul_comm] using (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd hZ u)).mp h4
  obtain ⟨k, hk⟩ := hd
  have hz : op114_bx1_Z (u * 3 ^ j) % 3 ^ (q + 1) = 0 := by
    rw [hk, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (by omega : q + 1 ≤ j)) k)]
  rw [my49_digit3_congr _ 0 (q + 1) q hz (by omega)]
  unfold digit3
  rw [Nat.zero_div, Nat.zero_mod]

/-- THE ROWS OF THE CHART j: for `q < j + 2`, row `j + q` of `Z_(u·3^j)` is trit `q` of `u * E_j`.
LABEL: NEW (op114_b2_spine_ustar + MY49 `my49_digit3_congr` + op114_b2_digit_shift). -/
-- LABEL: NEW (op114_b2_spine_ustar + MY49 my49_digit3_congr + op114_b2_digit_shift)
theorem op114_b2_spine_rows (u j q : Nat) (h : q < j + 2) :
    digit3 (op114_bx1_Z (u * 3 ^ j)) (j + q) = digit3 (u * op114_b2_E j) q := by
  rw [my49_digit3_congr _ _ (2 * j + 2) (j + q) (op114_b2_spine_ustar u j) (by omega)]
  exact op114_b2_digit_shift j q _

/-- THE DEATH-ROW THEOREM (the linear socket of the chart j, exact): if the trits `0 .. D-1` of `u * E_j`
are not 2, trit `D` is 2 and `D < j + 2`, then `Z_(u·3^j)` has no digit 2 below row `j + D` and has digit 2
AT row `j + D`.
LABEL: NEW (op114_b2_rows_zero + op114_b2_spine_rows). -/
-- LABEL: NEW (op114_b2_rows_zero + op114_b2_spine_rows)
theorem op114_b2_death_row (u j D : Nat) (hD : D < j + 2) (hq : ∀ q < D, digit3 (u * op114_b2_E j) q ≠ 2)
    (h2 : digit3 (u * op114_b2_E j) D = 2) :
    (∀ q < j + D, digit3 (op114_bx1_Z (u * 3 ^ j)) q ≠ 2) ∧
      digit3 (op114_bx1_Z (u * 3 ^ j)) (j + D) = 2 := by
  refine ⟨fun q hq' => ?_, ?_⟩
  · rcases Nat.lt_or_ge q j with hj | hj
    · rw [op114_b2_rows_zero u j q hj]; exact fun h => (by decide : (0 : Nat) ≠ 2) h
    · obtain ⟨q', rfl⟩ : ∃ q', q = j + q' := ⟨q - j, by omega⟩
      rw [op114_b2_spine_rows u j q' (by omega)]
      exact hq q' (by omega)
  · rw [op114_b2_spine_rows u j D hD]; exact h2

/-- The death row gives a digit 2, hence `hasTernaryTwo`.
LABEL: NEW (op114_b2_death_row + monolith `hasTernaryTwo_of_digit`). -/
-- LABEL: NEW (op114_b2_death_row + monolith hasTernaryTwo_of_digit)
theorem op114_b2_has_two_of_death_row (u j D : Nat) (hD : D < j + 2)
    (hq : ∀ q < D, digit3 (u * op114_b2_E j) q ≠ 2) (h2 : digit3 (u * op114_b2_E j) D = 2) :
    hasTernaryTwo (op114_bx1_Z (u * 3 ^ j)) = true :=
  hasTernaryTwo_of_digit _ (j + D) (op114_b2_death_row u j D hD hq h2).2

/-! ## 3. The recursion of `E` and its digit stability -/

/-- The square: `(1 + x)^2 = 1 + 2x + x^2`.
LABEL: NEW (elementary). -/
-- LABEL: NEW (elementary)
theorem op114_b2_sq (x : Nat) : (1 + x) * (1 + x) = 1 + 2 * x + x * x := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- The cube: `(1 + x)^3 = 1 + 3x + 3x^2 + x^3`.
LABEL: NEW (op114_b2_sq). -/
-- LABEL: NEW (op114_b2_sq)
theorem op114_b2_cube (x : Nat) : (1 + x) * (1 + x) * (1 + x) = 1 + 3 * x + 3 * (x * x) + x * x * x := by
  rw [← Nat.mul_assoc, op114_b2_sq x]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
  omega

/-- `x * x * x = x ^ 3`.
LABEL: NEW (definitional). -/
-- LABEL: NEW (definitional)
theorem op114_b2_pow_three (x : Nat) : x * x * x = x ^ 3 := by
  rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, show (2 : Nat) = 1 + 1 from rfl, Nat.pow_succ,
    Nat.pow_succ, Nat.pow_zero]
  simp only [Nat.one_mul]

/-- `(9Z)^2 = 81 Z^2`, `(9Z)^3 = 729 Z^3`, `3 * 81 = 243` (the numerics of the cubic law).
LABEL: NEW (elementary). -/
-- LABEL: NEW (elementary)
theorem op114_b2_e2 (Z : Nat) : 9 * Z * (9 * Z) = 81 * (Z * Z) :=
  calc 9 * Z * (9 * Z) = 9 * (Z * (9 * Z)) := Nat.mul_assoc 9 Z (9 * Z)
    _ = 9 * (9 * (Z * Z)) := by rw [Nat.mul_left_comm Z 9 Z]
    _ = 9 * 9 * (Z * Z) := (Nat.mul_assoc 9 9 (Z * Z)).symm
    _ = 81 * (Z * Z) := rfl

-- LABEL: NEW (elementary)
theorem op114_b2_e3 (Z : Nat) : 9 * Z * (9 * Z) * (9 * Z) = 729 * (Z * Z * Z) :=
  calc 9 * Z * (9 * Z) * (9 * Z) = 81 * (Z * Z) * (9 * Z) := by rw [op114_b2_e2]
    _ = 81 * ((Z * Z) * (9 * Z)) := Nat.mul_assoc 81 (Z * Z) (9 * Z)
    _ = 81 * (9 * ((Z * Z) * Z)) := by rw [Nat.mul_left_comm (Z * Z) 9 Z]
    _ = 81 * 9 * (Z * Z * Z) := (Nat.mul_assoc 81 9 (Z * Z * Z)).symm
    _ = 729 * (Z * Z * Z) := rfl

-- LABEL: NEW (elementary)
theorem op114_b2_e23 (Z : Nat) : 3 * (81 * (Z * Z)) = 243 * (Z * Z) := by rw [← Nat.mul_assoc]

/-- `Z_(3m) = 3 Z_m + 27 Z_m^2 + 81 Z_m^3` (the cubic law at `u = 3`).
LABEL: NEW (BX1 `op114_bx1_Z_pow` + op114_b2_cube). -/
-- LABEL: NEW (BX1 op114_bx1_Z_pow + op114_b2_cube)
theorem op114_b2_Z_three (m : Nat) :
    op114_bx1_Z (3 * m) = 3 * op114_bx1_Z m + 27 * (op114_bx1_Z m * op114_bx1_Z m) +
      81 * (op114_bx1_Z m * op114_bx1_Z m * op114_bx1_Z m) := by
  have h : 9 * op114_bx1_Z (3 * m) + 1 = 64 ^ (3 * m) := op114_bx1_Z_pow (3 * m)
  have h1 : 64 ^ (3 * m) = (64 ^ m) ^ 3 := by rw [Nat.mul_comm, Nat.pow_mul]
  have h2 : 64 ^ m = 1 + 9 * op114_bx1_Z m := by have := op114_bx1_Z_pow m; omega
  have h3 : (64 ^ m) ^ 3 = 1 + 27 * op114_bx1_Z m + 243 * (op114_bx1_Z m * op114_bx1_Z m) +
      729 * (op114_bx1_Z m * op114_bx1_Z m * op114_bx1_Z m) := by
    rw [h2, ← op114_b2_pow_three, op114_b2_cube, op114_b2_e3, op114_b2_e2, op114_b2_e23]
    omega
  rw [h1, h3] at h
  omega

/-- THE RECURSION OF `E`: `E_(j+1) = E_j + E_j^2 3^(j+2) + E_j^3 3^(2j+3)` (the repository's stabilised
recursion `e(s+1) = e(s) (1 + 3^(s+1) e(s) + 3^(2s+1) e(s)^2)` with `E_j = e(j+1)`).
LABEL: NEW (op114_b2_Z_three + op114_b2_E_mul). -/
-- LABEL: NEW (op114_b2_Z_three + op114_b2_E_mul)
theorem op114_b2_E_rec (j : Nat) :
    op114_b2_E (j + 1) = op114_b2_E j + (op114_b2_E j * op114_b2_E j) * 3 ^ (j + 2) +
      (op114_b2_E j * op114_b2_E j * op114_b2_E j) * 3 ^ (2 * j + 3) := by
  have h := op114_b2_Z_three (3 ^ j)
  rw [show 3 * 3 ^ j = 3 ^ (j + 1) from ((Nat.pow_succ 3 j).trans (Nat.mul_comm (3 ^ j) 3)).symm] at h
  rw [← op114_b2_E_mul (j + 1), ← op114_b2_E_mul j] at h
  have hp2 : 3 ^ (j + 1) * 3 ^ (j + 2) = 27 * (3 ^ j * 3 ^ j) := by
    rw [show (27 : Nat) = 3 ^ 3 from rfl, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have hp3 : 3 ^ (j + 1) * 3 ^ (2 * j + 3) = 81 * (3 ^ j * 3 ^ j * 3 ^ j) := by
    rw [show (81 : Nat) = 3 ^ 4 from rfl, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have p1 : 3 * (3 ^ j * op114_b2_E j) = 3 ^ (j + 1) * op114_b2_E j := by
    rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ j), ← Nat.pow_succ]
  have hEE : (3 ^ j * op114_b2_E j) * (3 ^ j * op114_b2_E j) = (3 ^ j * 3 ^ j) * (op114_b2_E j * op114_b2_E j) := by
    calc (3 ^ j * op114_b2_E j) * (3 ^ j * op114_b2_E j)
        = 3 ^ j * (op114_b2_E j * (3 ^ j * op114_b2_E j)) := Nat.mul_assoc _ _ _
      _ = 3 ^ j * (3 ^ j * (op114_b2_E j * op114_b2_E j)) := by
          rw [Nat.mul_left_comm (op114_b2_E j) (3 ^ j) (op114_b2_E j)]
      _ = (3 ^ j * 3 ^ j) * (op114_b2_E j * op114_b2_E j) := (Nat.mul_assoc _ _ _).symm
  have hEEE : (3 ^ j * op114_b2_E j) * (3 ^ j * op114_b2_E j) * (3 ^ j * op114_b2_E j) =
      (3 ^ j * 3 ^ j * 3 ^ j) * (op114_b2_E j * op114_b2_E j * op114_b2_E j) := by
    rw [hEE]
    have h1 : (op114_b2_E j * op114_b2_E j) * (3 ^ j * op114_b2_E j) =
        3 ^ j * (op114_b2_E j * op114_b2_E j * op114_b2_E j) := calc
      (op114_b2_E j * op114_b2_E j) * (3 ^ j * op114_b2_E j)
          = (op114_b2_E j * op114_b2_E j * 3 ^ j) * op114_b2_E j := (Nat.mul_assoc _ _ _).symm
      _ = (3 ^ j * (op114_b2_E j * op114_b2_E j)) * op114_b2_E j := by
          rw [Nat.mul_comm (op114_b2_E j * op114_b2_E j) (3 ^ j)]
      _ = 3 ^ j * (op114_b2_E j * op114_b2_E j * op114_b2_E j) := Nat.mul_assoc _ _ _
    calc (3 ^ j * 3 ^ j) * (op114_b2_E j * op114_b2_E j) * (3 ^ j * op114_b2_E j)
        = (3 ^ j * 3 ^ j) * ((op114_b2_E j * op114_b2_E j) * (3 ^ j * op114_b2_E j)) := Nat.mul_assoc _ _ _
      _ = (3 ^ j * 3 ^ j) * (3 ^ j * (op114_b2_E j * op114_b2_E j * op114_b2_E j)) := by rw [h1]
      _ = (3 ^ j * 3 ^ j * 3 ^ j) * (op114_b2_E j * op114_b2_E j * op114_b2_E j) := by rw [← Nat.mul_assoc]
  have p2 : 27 * ((3 ^ j * op114_b2_E j) * (3 ^ j * op114_b2_E j)) =
      3 ^ (j + 1) * ((op114_b2_E j * op114_b2_E j) * 3 ^ (j + 2)) := by
    rw [hEE, Nat.mul_comm (op114_b2_E j * op114_b2_E j) (3 ^ (j + 2)),
      show 3 ^ (j + 1) * (3 ^ (j + 2) * (op114_b2_E j * op114_b2_E j)) =
        (3 ^ (j + 1) * 3 ^ (j + 2)) * (op114_b2_E j * op114_b2_E j) from (Nat.mul_assoc _ _ _).symm,
      hp2, show (27 * (3 ^ j * 3 ^ j)) * (op114_b2_E j * op114_b2_E j) =
        27 * ((3 ^ j * 3 ^ j) * (op114_b2_E j * op114_b2_E j)) from Nat.mul_assoc _ _ _]
  have p3 : 81 * ((3 ^ j * op114_b2_E j) * (3 ^ j * op114_b2_E j) * (3 ^ j * op114_b2_E j)) =
      3 ^ (j + 1) * ((op114_b2_E j * op114_b2_E j * op114_b2_E j) * 3 ^ (2 * j + 3)) := by
    rw [hEEE, Nat.mul_comm (op114_b2_E j * op114_b2_E j * op114_b2_E j) (3 ^ (2 * j + 3)),
      show 3 ^ (j + 1) * (3 ^ (2 * j + 3) * (op114_b2_E j * op114_b2_E j * op114_b2_E j)) =
        (3 ^ (j + 1) * 3 ^ (2 * j + 3)) * (op114_b2_E j * op114_b2_E j * op114_b2_E j) from
        (Nat.mul_assoc _ _ _).symm,
      hp3, show (81 * (3 ^ j * 3 ^ j * 3 ^ j)) * (op114_b2_E j * op114_b2_E j * op114_b2_E j) =
        81 * ((3 ^ j * 3 ^ j * 3 ^ j) * (op114_b2_E j * op114_b2_E j * op114_b2_E j)) from Nat.mul_assoc _ _ _]
  rw [p1, p2, p3] at h
  exact Nat.mul_left_cancel (n := 3 ^ (j + 1)) (Nat.pow_pos (show 0 < 3 by decide))
    (by rw [Nat.mul_add, Nat.mul_add]; exact h)

/-- `3^(k+1) ≡ 0 (mod 3)`. -/
-- LABEL: NEW (definitional)
theorem op114_b2_pow_succ_mod_three (k : Nat) : 3 ^ (k + 1) % 3 = 0 := by
  rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_mod_right _ _

/-- `E_j ≡ 1 (mod 3)`: `E_j` is a unit.
LABEL: NEW (op114_b2_E_rec). -/
-- LABEL: NEW (op114_b2_E_rec)
theorem op114_b2_E_mod_three (j : Nat) : op114_b2_E j % 3 = 1 := by
  induction j with
  | zero => unfold op114_b2_E; decide
  | succ j ih =>
      have hq1 : (op114_b2_E j * op114_b2_E j) * 3 ^ (j + 2) % 3 = 0 := by
        rw [Nat.mul_mod, op114_b2_pow_succ_mod_three (j + 1), Nat.mul_zero, Nat.zero_mod]
      have hq2 : (op114_b2_E j * op114_b2_E j * op114_b2_E j) * 3 ^ (2 * j + 3) % 3 = 0 := by
        rw [Nat.mul_mod, op114_b2_pow_succ_mod_three (2 * j + 2), Nat.mul_zero, Nat.zero_mod]
      rw [op114_b2_E_rec j]
      omega

/-- `E_(j+1) ≡ E_j (mod 3^(j+2))`.
LABEL: NEW (op114_b2_E_rec). -/
-- LABEL: NEW (op114_b2_E_rec)
theorem op114_b2_E_stable_step (j : Nat) : op114_b2_E (j + 1) % 3 ^ (j + 2) = op114_b2_E j % 3 ^ (j + 2) := by
  rw [op114_b2_E_rec j]
  have h0 : (op114_b2_E j * op114_b2_E j * op114_b2_E j) * 3 ^ (2 * j + 3) % 3 ^ (j + 2) = 0 := by
    rw [Nat.mul_mod,
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 (by omega : j + 2 ≤ 2 * j + 3)), Nat.mul_zero, Nat.zero_mod]
  have h1 : (op114_b2_E j * op114_b2_E j) * 3 ^ (j + 2) % 3 ^ (j + 2) = 0 := Nat.mul_mod_left _ _
  rw [show op114_b2_E j + (op114_b2_E j * op114_b2_E j) * 3 ^ (j + 2) +
      (op114_b2_E j * op114_b2_E j * op114_b2_E j) * 3 ^ (2 * j + 3) =
      op114_b2_E j + ((op114_b2_E j * op114_b2_E j) * 3 ^ (j + 2) +
      (op114_b2_E j * op114_b2_E j * op114_b2_E j) * 3 ^ (2 * j + 3)) from Nat.add_assoc _ _ _]
  rw [Nat.add_mod, Nat.add_mod (op114_b2_E j * op114_b2_E j * 3 ^ (j + 2)) _ _, h0, h1]
  simp only [Nat.zero_add, Nat.add_zero, Nat.zero_mod, Nat.mod_mod]

/-- Digit stability of `E`: for `j ≤ t`, `E_t ≡ E_j (mod 3^(j+2))`, so the trits `0 .. j+1` agree.
LABEL: NEW (op114_b2_E_stable_step + MY49 `my49_digit3_congr`). -/
-- LABEL: NEW (op114_b2_E_stable_step + MY49 my49_digit3_congr)
theorem op114_b2_E_stable (j t : Nat) (h : j ≤ t) : op114_b2_E t % 3 ^ (j + 2) = op114_b2_E j % 3 ^ (j + 2) := by
  induction t with
  | zero => have h0 : j = 0 := Nat.le_zero.mp h; subst h0; rfl
  | succ t ih =>
      rcases Nat.lt_or_ge j (t + 1) with h' | h'
      · have hd : 3 ^ (j + 2) ∣ 3 ^ (t + 2) := Nat.pow_dvd_pow 3 (by omega)
        have key : ∀ x y : Nat, x % 3 ^ (t + 2) = y % 3 ^ (t + 2) → x % 3 ^ (j + 2) = y % 3 ^ (j + 2) := by
          intro x y hxy
          rw [← Nat.mod_mod_of_dvd x hd, ← Nat.mod_mod_of_dvd y hd, hxy]
        exact (key _ _ (op114_b2_E_stable_step t)).trans (ih (by omega))
      · have : j = t + 1 := by omega
        rw [this]

/-- The trits `0 .. j+1` of `E_t` are those of `E_j` whenever `j ≤ t`.
LABEL: NEW (op114_b2_E_stable + MY49 `my49_digit3_congr`). -/
-- LABEL: NEW (op114_b2_E_stable + MY49 my49_digit3_congr)
theorem op114_b2_E_digits (j t q : Nat) (h : j ≤ t) (hq : q < j + 2) :
    digit3 (op114_b2_E t) q = digit3 (op114_b2_E j) q :=
  my49_digit3_congr _ _ (j + 2) q (op114_b2_E_stable j t h) hq

/-- The first unit: `E_0 = Z_1 = 7`, `E_1 = Z_3 / 3 = 9709`.
LABEL: NEW (kernel numerals). -/
-- LABEL: NEW (kernel numerals)
theorem op114_b2_E_zero : op114_b2_E 0 = 7 := by unfold op114_b2_E; decide

-- LABEL: NEW (kernel numerals)
theorem op114_b2_E_one : op114_b2_E 1 = 9709 := by unfold op114_b2_E; decide

/-! ## 4. The sparse families: death rows proved, not searched -/

/-- For `j ≥ 1`, the trits `0, 1` of `E_j` are `1, 2` (those of `E_1 = 9709`).
LABEL: NEW (op114_b2_E_digits + kernel numerals). -/
-- LABEL: NEW (op114_b2_E_digits + kernel numerals)
theorem op114_b2_E_digits_two (j : Nat) (h : 1 ≤ j) : digit3 (op114_b2_E j) 0 = 1 ∧ digit3 (op114_b2_E j) 1 = 2 := by
  rw [op114_b2_E_digits 1 j 0 (by omega) (by omega), op114_b2_E_digits 1 j 1 (by omega) (by omega), op114_b2_E_one]
  exact ⟨by decide, by decide⟩

/-- For `j ≥ 1`, `u * E_j` for `u ∈ {1, 10}` has trits `1, 2` at rows `0, 1`, and for `u ∈ {2, 5}` trit `2` at row 0.
LABEL: NEW (op114_b2_E_digits + op114_b2_E_mod_three + kernel numerals). -/
-- LABEL: NEW (op114_b2_E_digits + op114_b2_E_mod_three + kernel numerals)
theorem op114_b2_E_residue_two (j : Nat) (h : 1 ≤ j) : op114_b2_E j % 9 = 7 := by
  have hst : op114_b2_E j % 3 ^ (1 + 2) = op114_b2_E 1 % 3 ^ (1 + 2) := op114_b2_E_stable 1 j (by omega)
  rw [show (3 : Nat) ^ (1 + 2) = 27 from by decide, op114_b2_E_one] at hst
  rw [← Nat.mod_mod_of_dvd _ (show 9 ∣ 27 from by decide), hst]
  try decide

/-- DEATH ROW, family `u = 1`: `Z_(3^j)` is quiet below row `j + 1` and has digit 2 AT row `j + 1` (`j ≥ 1`).
LABEL: NEW (op114_b2_death_row). -/
-- LABEL: NEW (op114_b2_death_row)
theorem op114_b2_death_row_one (j : Nat) (h : 1 ≤ j) :
    (∀ q < j + 1, digit3 (op114_bx1_Z (3 ^ j)) q ≠ 2) ∧ digit3 (op114_bx1_Z (3 ^ j)) (j + 1) = 2 := by
  have h2 := op114_b2_E_digits_two j h
  have hd := op114_b2_death_row 1 j 1 (by omega)
    (fun q hq => by
      rw [Nat.one_mul]
      rcases Nat.lt_or_ge q 1 with h' | h'
      · rw [show q = 0 from by omega, h2.1]; exact fun hh => absurd hh (by decide)
      · omega)
    (by rw [Nat.one_mul]; exact h2.2)
  simpa only [Nat.one_mul] using hd

/-- DEATH ROW, family `u = 2`: `Z_(2·3^j)` has digit 2 AT row `j` (every `j ≥ 0`).
LABEL: NEW (op114_b2_death_row). -/
-- LABEL: NEW (op114_b2_death_row)
theorem op114_b2_death_row_two (j : Nat) : digit3 (op114_bx1_Z (2 * 3 ^ j)) j = 2 := by
  have hm : 2 * op114_b2_E j % 3 = (2 : Nat) % 3 := by rw [Nat.mul_mod, op114_b2_E_mod_three]; try decide
  have h2 : digit3 (2 * op114_b2_E j) 0 = digit3 2 0 := my49_digit3_congr _ 2 1 0 hm (by omega)
  exact (op114_b2_death_row 2 j 0 (by omega) (fun q hq => absurd hq (by omega)) h2).2

/-- DEATH ROW, family `u = 10`: `Z_(10·3^j)` is quiet below row `j + 1` and has digit 2 AT row `j + 1` (`j ≥ 1`).
LABEL: NEW (op114_b2_death_row). -/
-- LABEL: NEW (op114_b2_death_row)
theorem op114_b2_death_row_ten (j : Nat) (h : 1 ≤ j) :
    (∀ q < j + 1, digit3 (op114_bx1_Z (10 * 3 ^ j)) q ≠ 2) ∧ digit3 (op114_bx1_Z (10 * 3 ^ j)) (j + 1) = 2 := by
  have hm : 10 * op114_b2_E j % 9 = (7 : Nat) % 9 := by
    rw [Nat.mul_mod, op114_b2_E_residue_two j h]; try decide
  have h0 := my49_digit3_congr (10 * op114_b2_E j) 7 2 0 hm (by omega)
  have h1 := my49_digit3_congr (10 * op114_b2_E j) 7 2 1 hm (by omega)
  have d0 : digit3 (10 * op114_b2_E j) 0 = 1 := by rw [h0]; rfl
  have d1 : digit3 (10 * op114_b2_E j) 1 = 2 := by rw [h1]; rfl
  exact op114_b2_death_row 10 j 1 (by omega) (fun q hq => by
    rw [show q = 0 from by omega, d0]; exact fun hh => absurd hh (by decide)) d1

/-- DEATH ROW, family `u = 5`: `Z_(5·3^j)` has digit 2 AT row `j` (every `j ≥ 0`).
LABEL: NEW (op114_b2_death_row). -/
-- LABEL: NEW (op114_b2_death_row)
theorem op114_b2_death_row_five (j : Nat) : digit3 (op114_bx1_Z (5 * 3 ^ j)) j = 2 := by
  have hm : 5 * op114_b2_E j % 3 = (2 : Nat) % 3 := by rw [Nat.mul_mod, op114_b2_E_mod_three]; try decide
  have h2 : digit3 (5 * op114_b2_E j) 0 = digit3 2 0 := my49_digit3_congr _ 2 1 0 hm (by omega)
  exact (op114_b2_death_row 5 j 0 (by omega) (fun q hq => absurd hq (by omega)) h2).2

/-- The target instances: `4 ^ (3 ^ (j+1))`, `4 ^ (2 · 3 ^ (j+1))`, `4 ^ (5 · 3 ^ (j+1))` (`j ≥ 0`) and
`4 ^ (10 · 3 ^ (j+1))` (`j ≥ 1`) have a ternary digit 2.
LABEL: NEW (death rows + BX1 `op114_bx1_has_two_zero_iff`). -/
-- LABEL: NEW (death rows + BX1 op114_bx1_has_two_zero_iff)
theorem op114_b2_target_pow_three (j : Nat) (h : 1 ≤ j) : hasTernaryTwo (4 ^ (3 * 3 ^ j)) = true :=
  (op114_bx1_has_two_zero_iff (3 ^ j)).2 (hasTernaryTwo_of_digit _ (j + 1) (op114_b2_death_row_one j h).2)

-- LABEL: NEW (death rows + BX1 op114_bx1_has_two_zero_iff)
theorem op114_b2_target_two_pow_three (j : Nat) : hasTernaryTwo (4 ^ (3 * (2 * 3 ^ j))) = true :=
  (op114_bx1_has_two_zero_iff (2 * 3 ^ j)).2 (hasTernaryTwo_of_digit _ j (op114_b2_death_row_two j))

-- LABEL: NEW (death rows + BX1 op114_bx1_has_two_zero_iff)
theorem op114_b2_target_five_pow_three (j : Nat) : hasTernaryTwo (4 ^ (3 * (5 * 3 ^ j))) = true :=
  (op114_bx1_has_two_zero_iff (5 * 3 ^ j)).2 (hasTernaryTwo_of_digit _ j (op114_b2_death_row_five j))

-- LABEL: NEW (death rows + BX1 op114_bx1_has_two_zero_iff)
theorem op114_b2_target_ten_pow_three (j : Nat) (h : 1 ≤ j) : hasTernaryTwo (4 ^ (3 * (10 * 3 ^ j))) = true :=
  (op114_bx1_has_two_zero_iff (10 * 3 ^ j)).2 (hasTernaryTwo_of_digit _ (j + 1) (op114_b2_death_row_ten j h).2)

#print axioms op114_b2_binom_quad
#print axioms op114_b2_Z_mul
#print axioms op114_b2_spine_of_dvd
#print axioms op114_b2_spine
#print axioms op114_b2_E_mul
#print axioms op114_b2_E_limit
#print axioms op114_b2_spine_ustar
#print axioms op114_b2_digit_shift
#print axioms op114_b2_rows_zero
#print axioms op114_b2_spine_rows
#print axioms op114_b2_death_row
#print axioms op114_b2_has_two_of_death_row
#print axioms op114_b2_sq
#print axioms op114_b2_cube
#print axioms op114_b2_pow_three
#print axioms op114_b2_e2
#print axioms op114_b2_e3
#print axioms op114_b2_e23
#print axioms op114_b2_Z_three
#print axioms op114_b2_E_rec
#print axioms op114_b2_pow_succ_mod_three
#print axioms op114_b2_E_mod_three
#print axioms op114_b2_E_stable_step
#print axioms op114_b2_E_stable
#print axioms op114_b2_E_digits
#print axioms op114_b2_E_zero
#print axioms op114_b2_E_one
#print axioms op114_b2_E_digits_two
#print axioms op114_b2_E_residue_two
#print axioms op114_b2_death_row_one
#print axioms op114_b2_death_row_two
#print axioms op114_b2_death_row_ten
#print axioms op114_b2_death_row_five
#print axioms op114_b2_target_pow_three
#print axioms op114_b2_target_two_pow_three
#print axioms op114_b2_target_five_pow_three
#print axioms op114_b2_target_ten_pow_three
