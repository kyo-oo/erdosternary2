-- F03_digits.lean — OPERATION 114, session 3, seat F03 (Division F, formalisation).
-- Kernel-verified port of seat F02's digit-map theorems (report F02.md §3):
--   (1) low digits of Y + 3^m * Z, (2) T2 (carry-free shift-add on quiet input),
--   (3) T2 as an iff about words, (4) T8 (a quiet integer Y with 16 * Y quiet is 0).
-- Lean 4.33.0-rc2 core only (prelude; no Mathlib). No sorry, no admit, no new axiom, no native_decide.

/-- Ternary digit `p` of `x` (LSB-indexed): `d p x = x / 3 ^ p % 3`. -/
def d (p x : Nat) : Nat := x / 3 ^ p % 3

/-- `x` is quiet: no ternary digit equals 2. -/
def Quiet (x : Nat) : Prop := ∀ q, d q x ≠ 2

/-! ### Basic facts about powers of three and digits -/

theorem one_le_three_pow (n : Nat) : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)

theorem three_pow_pos (n : Nat) : 0 < 3 ^ n := Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_three_pow n)

theorem digit_lt (p x : Nat) : d p x < 3 := by
  unfold d; omega

theorem digit_zero (x : Nat) : d 0 x = x % 3 := by
  unfold d; simp

/-- Dropping the last digit: column `p + 1` of `x` is column `p` of `x / 3`. -/
theorem digit_succ (p x : Nat) : d (p + 1) x = d p (x / 3) := by
  unfold d
  rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]

theorem digit_div_three (q x : Nat) : d q (x / 3) = d (q + 1) x := (digit_succ q x).symm

theorem digits_zero (q : Nat) : d q 0 = 0 := by
  unfold d; simp

/-! ### (1) Low digits of Y + 3 ^ m * Z -/

/-- (1) Below column `m`, the digits of `Y + 3 ^ m * Z` are those of `Y`. -/
theorem digits_low_add_shift (m Z Y : Nat) : ∀ p, p < m → d p (Y + 3 ^ m * Z) = d p Y := by
  intro p hp
  have hpow : 3 ^ m = 3 ^ p * 3 ^ (m - p) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hp)]
  have hz : 3 ^ (m - p) * Z % 3 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, m - p = k + 1 := ⟨m - p - 1, by omega⟩
    rw [hk, Nat.pow_succ]
    have hcomm : 3 ^ k * 3 * Z = 3 * (3 ^ k * Z) := by rw [Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
    rw [hcomm, Nat.mul_mod_right]
  unfold d
  rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (three_pow_pos p), Nat.add_mod, hz]
  simp

/-- The digits of `Y + 3 ^ m * Z` below column `m` avoid 2 iff those of `Y` do. -/
theorem quiet_low_add_shift (m Z Y : Nat) :
    (∀ q, q < m → d q (Y + 3 ^ m * Z) ≠ 2) ↔ (∀ q, q < m → d q Y ≠ 2) := by
  constructor
  · intro h q hq
    rw [← digits_low_add_shift m Z Y q hq]
    exact h q hq
  · intro h q hq
    rw [digits_low_add_shift m Z Y q hq]
    exact h q hq

/-! ### Digits of a number below 3 ^ n -/

/-- A number below `3 ^ n` has no digits at or above column `n`. -/
theorem digits_ge (n x : Nat) (hx : x < 3 ^ n) : ∀ q, n ≤ q → d q x = 0 := by
  intro q hq
  have hlt : x < 3 ^ q := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hq)
  unfold d
  rw [Nat.div_eq_of_lt hlt]

/-- Every number is quiet above its own size: digits at or above column `n` vanish when `x < 3 ^ n`. -/
theorem digits_ge_quiet (n x : Nat) (hx : x < 3 ^ n) : ∀ q, n ≤ q → d q x ≠ 2 := by
  intro q hq
  rw [digits_ge n x hx q hq]
  decide

/-! ### (2) Multiplication by 4 on quiet input: no carry -/

/-- `4 * Y < 3 ^ (n + 2)` when `Y < 3 ^ n`: `4 * Y` has at most `n + 2` ternary columns. -/
theorem four_mul_lt (n Y : Nat) (hY : Y < 3 ^ n) : 4 * Y < 3 ^ (n + 2) := by
  have h9 : (3 : Nat) ^ 2 = 9 := rfl
  rw [Nat.pow_add, h9, Nat.mul_comm 4 Y]
  calc Y * 4 < 3 ^ n * 4 := Nat.mul_lt_mul_of_pos_right hY (by decide)
    _ ≤ 3 ^ n * 9 := Nat.mul_le_mul_left _ (by decide)

/-- Division by 3 of `4 * b` when the last digit of `b` is at most 1. -/
theorem four_mul_div_three (b : Nat) (h : b % 3 ≤ 1) : 4 * b / 3 = 4 * (b / 3) + b % 3 := by omega

/-- Division by 3 of `a + 4 * b` when `a ≤ 1` and the last digit of `b` is at most 1: no carry
leaves the low column. -/
theorem add_four_mul_div_three (a b : Nat) (ha : a ≤ 1) (h : b % 3 ≤ 1) : (a + 4 * b) / 3 = 4 * b / 3 := by
  have key : a + 4 * b = (a + 4 * (b % 3)) + 3 * (4 * (b / 3)) := by omega
  rw [key, Nat.add_mul_div_left _ _ (by decide), four_mul_div_three b h]
  omega

/-- **(2) = F02 T2 (shift-add on quiet input).** If `Y` is quiet then `4 * Y = Y + 3 * Y` creates no
carry in any column: `d 0 (4 * Y) = d 0 Y` and, for every `p ≥ 1`, `d p (4 * Y) = d p Y + d (p - 1) Y`
(an honest sum in `{0, 1, 2}`, not a residue). This covers every column of `4 * Y`, including the top
ones (where both sides are `0`). -/
theorem digits_four_mul_quiet : ∀ n Y, Y < 3 ^ n → Quiet Y →
    d 0 (4 * Y) = d 0 Y ∧ ∀ p, 1 ≤ p → d p (4 * Y) = d p Y + d (p - 1) Y := by
  intro n
  induction n with
  | zero =>
    intro Y hY hQ
    have h0 : Y = 0 := by
      have h1 : (3 : Nat) ^ 0 = 1 := rfl
      omega
    subst h0
    exact ⟨by simp [d], fun p _ => by simp [d]⟩
  | succ n ih =>
    intro Y hY hQ
    have hpow : (3 : Nat) ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
    rw [hpow] at hY
    have hsplit : Y % 3 + 3 * (Y / 3) = Y := Nat.mod_add_div Y 3
    have hb1 : Y % 3 ≤ 1 := by
      have h := hQ 0
      rw [digit_zero] at h
      omega
    have hY'lt : Y / 3 < 3 ^ n := by omega
    have hQ' : Quiet (Y / 3) := by
      intro q
      have h := hQ (q + 1)
      rwa [← digit_div_three] at h
    obtain ⟨h0, hp⟩ := ih (Y / 3) hY'lt hQ'
    have hW0 : d 0 (Y % 3 + 4 * (Y / 3)) = Y % 3 + (Y / 3) % 3 := by
      rw [digit_zero]
      have h := hQ' 0
      rw [digit_zero] at h
      omega
    have hb1' : (Y / 3) % 3 ≤ 1 := by
      have h := hQ' 0
      rw [digit_zero] at h
      omega
    have hWdiv : (Y % 3 + 4 * (Y / 3)) / 3 = 4 * (Y / 3) / 3 :=
      add_four_mul_div_three _ _ hb1 hb1'
    have hWq : ∀ q, 1 ≤ q → d q (Y % 3 + 4 * (Y / 3)) = d q (4 * (Y / 3)) := by
      intro q hq
      have hq' : q - 1 + 1 = q := by omega
      rw [← hq', digit_succ, digit_succ, hWdiv]
    have hdiv : 4 * Y / 3 = Y % 3 + 4 * (Y / 3) := by omega
    refine ⟨?_, ?_⟩
    · rw [digit_zero, digit_zero]
      omega
    · intro p hp1
      have hp' : p - 1 + 1 = p := by omega
      rw [← hp', digit_succ, hdiv]
      by_cases hp1' : p = 1
      · subst hp1'
        have h1 : d 1 Y = (Y / 3) % 3 := by rw [← digit_div_three, digit_zero]
        rw [hW0, h1, digit_zero]
        omega
      · rw [hWq (p - 1) (by omega), hp (p - 1) (by omega), digit_div_three, digit_div_three]
        rw [show p - 1 + 1 = p by omega, show p - 1 - 1 + 1 = p - 1 by omega]

/-- (2) in the form stated in the brief: for quiet `Y < 3 ^ n`, `digit_p (4Y) = (d_p Y + d_{p-1} Y) % 3`
for `1 ≤ p < n` and `digit_0 (4Y) = d_0 Y`. -/
theorem digits_four_mul_quiet' (n Y : Nat) (hY : Y < 3 ^ n) (hQ : Quiet Y) :
    d 0 (4 * Y) = d 0 Y ∧ ∀ p, 1 ≤ p → p < n → d p (4 * Y) = (d p Y + d (p - 1) Y) % 3 := by
  obtain ⟨h0, hp⟩ := digits_four_mul_quiet n Y hY hQ
  refine ⟨h0, fun p hp1 _ => ?_⟩
  rw [hp p hp1, Nat.mod_eq_of_lt]
  have h1 := hQ p
  have h2 := hQ (p - 1)
  have h3 := digit_lt p Y
  have h4 := digit_lt (p - 1) Y
  omega

/-- The digits of `4 * Y` (quiet `Y < 3 ^ n`) are at most `2`, and equal `2` exactly where `Y` has a
factor `11` (two adjacent digits `1`). -/
theorem digit_four_mul_le_two (n Y : Nat) (hY : Y < 3 ^ n) (hQ : Quiet Y) (p : Nat) (hp : 1 ≤ p) :
    d p (4 * Y) ≤ 2 := by
  rw [(digits_four_mul_quiet n Y hY hQ).2 p hp]
  have h1 := hQ p
  have h2 := hQ (p - 1)
  have h3 := digit_lt p Y
  have h4 := digit_lt (p - 1) Y
  omega

/-! ### (3) F02 T2 as a theorem about words -/

/-- `x` is quiet below column `n`. -/
def QuietBelow (n x : Nat) : Prop := ∀ q, q < n → d q x ≠ 2

theorem lt_three_pow_self (s : Nat) : s < 3 ^ s := by
  induction s with
  | zero => exact Nat.lt_of_lt_of_le (by decide) (one_le_three_pow 0)
  | succ s ih =>
    have h1 : 1 ≤ 3 ^ s := one_le_three_pow s
    rw [Nat.pow_succ]
    omega

/-- Part (2) without the size hypothesis: every `Y` is below `3 ^ (Y + 1)`, so for quiet `Y` the
carry-free digit formula holds in every column. -/
theorem digits_four_mul_quiet_all (Y : Nat) (hQ : Quiet Y) :
    d 0 (4 * Y) = d 0 Y ∧ ∀ p, 1 ≤ p → d p (4 * Y) = d p Y + d (p - 1) Y :=
  digits_four_mul_quiet (Y + 1) Y (by
    calc Y < 3 ^ Y := lt_three_pow_self Y
      _ ≤ 3 ^ (Y + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) hQ

/-- For quiet `Y`, the digit `2` occurs in `4 * Y` exactly at the columns `p ≥ 1` where `Y` has the
factor `11` (digits `1` at `p - 1` and `p`). -/
theorem digit_four_mul_eq_two (Y : Nat) (hQ : Quiet Y) (p : Nat) (hp : 1 ≤ p) :
    d p (4 * Y) = 2 ↔ d p Y = 1 ∧ d (p - 1) Y = 1 := by
  obtain ⟨h0, hd⟩ := digits_four_mul_quiet_all Y hQ
  have h1 := hQ p
  have h2 := hQ (p - 1)
  have h3 := digit_lt p Y
  have h4 := digit_lt (p - 1) Y
  rw [hd p hp]
  constructor
  · intro h
    omega
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- Column `0` of `4 * Y` never carries a `2` when `Y` is quiet. -/
theorem digit_zero_four_mul_ne_two (Y : Nat) (hQ : Quiet Y) : d 0 (4 * Y) ≠ 2 := by
  rw [(digits_four_mul_quiet_all Y hQ).1]
  exact hQ 0

/-- **(3) = F02 T2, word form (all columns).** For a quiet integer `Y`, `4 * Y` is quiet iff the digit
word of `Y` contains no factor `11`. -/
theorem quiet_four_mul_iff (Y : Nat) (hQ : Quiet Y) :
    Quiet (4 * Y) ↔ ∀ p, 1 ≤ p → ¬ (d p Y = 1 ∧ d (p - 1) Y = 1) := by
  constructor
  · intro h p hp hpair
    exact h p ((digit_four_mul_eq_two Y hQ p hp).mpr hpair)
  · intro h q
    by_cases hq : q = 0
    · subst hq; exact digit_zero_four_mul_ne_two Y hQ
    · intro h2
      exact h q (by omega) ((digit_four_mul_eq_two Y hQ q (by omega)).mp h2)

/-- **(3) = F02 T2, word form (below column n).** For a quiet `Y < 3 ^ n`, `4 * Y` is quiet below
column `n` iff there is no `p` with `1 ≤ p < n`, `d p Y = 1` and `d (p - 1) Y = 1`. -/
theorem quiet_below_four_mul_iff (n Y : Nat) (hY : Y < 3 ^ n) (hQ : Quiet Y) :
    QuietBelow n (4 * Y) ↔ ∀ p, 1 ≤ p → p < n → ¬ (d p Y = 1 ∧ d (p - 1) Y = 1) := by
  obtain ⟨h0, hd⟩ := digits_four_mul_quiet n Y hY hQ
  constructor
  · intro h p hp1 hpn hpair
    obtain ⟨h1, h2⟩ := hpair
    have h3 := h p hpn
    rw [hd p hp1, h1, h2] at h3
    omega
  · intro h q hqn
    by_cases hq : q = 0
    · subst hq; rw [h0]; exact hQ 0
    · rw [hd q (by omega)]
      have h1 := hQ q
      have h2 := hQ (q - 1)
      have h3 := digit_lt q Y
      have h4 := digit_lt (q - 1) Y
      have h5 := h q (by omega) hqn
      by_cases hq1 : d q Y = 1
      · by_cases hq2 : d (q - 1) Y = 1
        · exact absurd ⟨hq1, hq2⟩ h5
        · omega
      · omega

/-- For quiet `Y < 3 ^ n` the columns `n` and above of `4 * Y` carry no `2` (column `n` is `d (n-1) Y`,
everything above is `0`), so "quiet below `n`" and "quiet" agree for `4 * Y`. -/
theorem quiet_below_iff_quiet_four_mul (n Y : Nat) (hY : Y < 3 ^ n) (hQ : Quiet Y) :
    QuietBelow n (4 * Y) ↔ Quiet (4 * Y) := by
  obtain ⟨h0, hd⟩ := digits_four_mul_quiet n Y hY hQ
  constructor
  · intro h q
    by_cases hqn : q < n
    · exact h q hqn
    · by_cases hq : q = 0
      · subst hq; rw [h0]; exact hQ 0
      · rw [hd q (by omega), digits_ge n Y hY q (by omega)]
        have h1 := hQ (q - 1)
        have h2 := digit_lt (q - 1) Y
        omega
  · intro h q hqn
    exact h q

/-! ### (4) F02 T8: a quiet integer `Y` with `16 * Y` quiet is `0` -/

/-- Dividing `a + 48 * Z` by 3: the `48 * Z` part is exact. -/
theorem div_three_fortyeight (a Z : Nat) : (a + 48 * Z) / 3 = a / 3 + 16 * Z := by
  have h : 48 * Z = 3 * (16 * Z) := by omega
  rw [h, Nat.add_mul_div_left _ _ (by decide)]

/-- The closed carry class for `16 * Z + k`: if `k ∈ {2, 5, 6, 7}` then `16 * Z + k` is never quiet
(for quiet `Z < 3 ^ n`). After one step the new offset `(16 * (Z % 3) + k) / 3` is again in the class
or the column-0 digit is `2`; in the class `{2, 6, 7}` the input digit is forced to be `1` at least
every two columns, which a terminating digit string cannot do. -/
theorem sixteenth_core : ∀ n Z k, Z < 3 ^ n → Quiet Z →
    (k = 2 ∨ k = 5 ∨ k = 6 ∨ k = 7) → Quiet (16 * Z + k) → False := by
  intro n
  induction n with
  | zero =>
    intro Z k hZ hQ hk hquiet
    have h0 : Z = 0 := by
      have h1 : (3 : Nat) ^ 0 = 1 := rfl
      omega
    have h0' : 16 * Z + k = k := by omega
    rw [h0'] at hquiet
    rcases hk with rfl | rfl | rfl | rfl
    · exact hquiet 0 (by decide)
    · exact hquiet 0 (by decide)
    · exact hquiet 1 (by decide)
    · exact hquiet 1 (by decide)
  | succ n ih =>
    intro Z k hZ hQ hk hquiet
    have hpow : (3 : Nat) ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
    rw [hpow] at hZ
    have hb : Z % 3 ≤ 1 := by
      have h := hQ 0
      rw [digit_zero] at h
      omega
    have hZ' : Z / 3 < 3 ^ n := by omega
    have hQ' : Quiet (Z / 3) := by
      intro q
      have h := hQ (q + 1)
      rwa [← digit_div_three] at h
    have hlow : 16 * Z + k = (16 * (Z % 3) + k) + 48 * (Z / 3) := by omega
    have hdiv : (16 * Z + k) / 3 = (16 * (Z % 3) + k) / 3 + 16 * (Z / 3) := by
      rw [hlow, div_three_fortyeight]
    have hd0 : d 0 (16 * Z + k) = (16 * (Z % 3) + k) % 3 := by
      rw [digit_zero, hlow]
      omega
    have hd0' : (16 * (Z % 3) + k) % 3 ≠ 2 := by
      rw [← hd0]; exact hquiet 0
    have hquiet' : Quiet (16 * (Z / 3) + (16 * (Z % 3) + k) / 3) := by
      intro q
      have h := hquiet (q + 1)
      rwa [digit_succ, hdiv, Nat.add_comm] at h
    have hk' : (16 * (Z % 3) + k) / 3 = 2 ∨ (16 * (Z % 3) + k) / 3 = 5
        ∨ (16 * (Z % 3) + k) / 3 = 6 ∨ (16 * (Z % 3) + k) / 3 = 7 := by
      rcases hk with rfl | rfl | rfl | rfl <;>
      · by_cases hb0 : Z % 3 = 0 <;> omega
    exact ih (Z / 3) _ hZ' hQ' hk' hquiet'

/-- **(4) = F02 T8.** A quiet integer `Y` whose sixteenfold `16 * Y` is also quiet is `0`. -/
theorem quiet_sixteenth_mul : ∀ n Y, Y < 3 ^ n → Quiet Y → Quiet (16 * Y) → Y = 0 := by
  intro n
  induction n with
  | zero =>
    intro Y hY _ _
    have h1 : (3 : Nat) ^ 0 = 1 := rfl
    omega
  | succ n ih =>
    intro Y hY hQ hquiet
    have hpow : (3 : Nat) ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
    rw [hpow] at hY
    have hb : Y % 3 ≤ 1 := by
      have h := hQ 0
      rw [digit_zero] at h
      omega
    have hY' : Y / 3 < 3 ^ n := by omega
    have hQ' : Quiet (Y / 3) := by
      intro q
      have h := hQ (q + 1)
      rwa [← digit_div_three] at h
    have hlow : 16 * Y = 16 * (Y % 3) + 48 * (Y / 3) := by omega
    have hdiv : 16 * Y / 3 = 16 * (Y % 3) / 3 + 16 * (Y / 3) := by
      rw [hlow, div_three_fortyeight]
    have hquiet' : Quiet (16 * (Y / 3) + 16 * (Y % 3) / 3) := by
      intro q
      have h := hquiet (q + 1)
      rwa [digit_succ, hdiv, Nat.add_comm] at h
    by_cases hb0 : Y % 3 = 0
    · have h0 : 16 * (Y % 3) / 3 = 0 := by omega
      rw [h0, Nat.add_zero] at hquiet'
      have h1 : Y / 3 = 0 := ih (Y / 3) hY' hQ' hquiet'
      omega
    · have h1 : 16 * (Y % 3) / 3 = 5 := by omega
      rw [h1] at hquiet'
      exact (sixteenth_core n (Y / 3) 5 hY' hQ' (Or.inr (Or.inl rfl)) hquiet').elim

/-- F02 T7 for integers (a consequence of T8): if `Y`, `4 * Y` and `16 * Y` are all quiet then `Y = 0`. -/
theorem quiet_three_levels (Y : Nat) (hQ : Quiet Y) (_ : Quiet (4 * Y)) (h16 : Quiet (16 * Y)) : Y = 0 :=
  quiet_sixteenth_mul (Y + 1) Y (by
    calc Y < 3 ^ Y := lt_three_pow_self Y
      _ ≤ 3 ^ (Y + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) hQ h16

/-- T8 without the size hypothesis. -/
theorem quiet_sixteenth_mul' (Y : Nat) (hQ : Quiet Y) (h16 : Quiet (16 * Y)) : Y = 0 :=
  quiet_sixteenth_mul (Y + 1) Y (by
    calc Y < 3 ^ Y := lt_three_pow_self Y
      _ ≤ 3 ^ (Y + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) hQ h16

/-! ### F02 T1 (arbitrary input): the carry recursion of the shift-add map -/

/-- Column `p` of `4 * Y` receives `d p Y` plus the total carry `c p := 4 * (Y % 3 ^ p) / 3 ^ p` from
the columns below `p` (this is F02's `C p + d (p-1) Y`): `4 * Y / 3 ^ p = c p + 4 * (Y / 3 ^ p)`. -/
theorem four_mul_div_pow (Y p : Nat) :
    4 * Y / 3 ^ p = 4 * (Y % 3 ^ p) / 3 ^ p + 4 * (Y / 3 ^ p) := by
  have hs : Y % 3 ^ p + 3 ^ p * (Y / 3 ^ p) = Y := Nat.mod_add_div Y (3 ^ p)
  have h : 4 * Y = 4 * (Y % 3 ^ p) + 3 ^ p * (4 * (Y / 3 ^ p)) := by
    calc 4 * Y = 4 * (Y % 3 ^ p + 3 ^ p * (Y / 3 ^ p)) := by rw [hs]
      _ = 4 * (Y % 3 ^ p) + 3 ^ p * (4 * (Y / 3 ^ p)) := by
          rw [Nat.mul_add, Nat.mul_left_comm]
  rw [h, Nat.add_mul_div_left _ _ (three_pow_pos p)]

/-- **F02 T1 (digit formula).** For every `Y` (quiet or not), `d p (4 * Y) = (c p + d p Y) % 3`. -/
theorem digits_four_mul_general (Y p : Nat) :
    d p (4 * Y) = (4 * (Y % 3 ^ p) / 3 ^ p + d p Y) % 3 := by
  unfold d
  rw [four_mul_div_pow, Nat.add_mod]
  omega

/-- **F02 T1 (carry recursion).** `c 0 = 0` and `c (p + 1) = (c p + 4 * d p Y) / 3`, i.e. the carry
into column `p + 1` is `floor((c p + d p Y) / 3) + d p Y`. -/
theorem carry_zero (Y : Nat) : 4 * (Y % 3 ^ 0) / 3 ^ 0 = 0 := by
  simp
  omega

theorem carry_succ (Y p : Nat) :
    4 * (Y % 3 ^ (p + 1)) / 3 ^ (p + 1)
      = (4 * (Y % 3 ^ p) / 3 ^ p + 4 * d p Y) / 3 := by
  have h1 : (3 : Nat) ^ (p + 1) = 3 ^ p * 3 := Nat.pow_succ 3 p
  have h2 : 4 * Y / 3 ^ (p + 1) = (4 * Y / 3 ^ p) / 3 := by
    rw [h1, ← Nat.div_div_eq_div_mul]
  rw [four_mul_div_pow Y (p + 1), four_mul_div_pow Y p] at h2
  have h3 : Y / 3 ^ p = 3 * (Y / 3 ^ (p + 1)) + d p Y := by
    unfold d
    rw [h1, ← Nat.div_div_eq_div_mul]
    omega
  rw [h3] at h2
  have h5 : 4 * (Y % 3 ^ p) / 3 ^ p + 4 * (3 * (Y / 3 ^ (p + 1)) + d p Y)
      = (4 * (Y % 3 ^ p) / 3 ^ p + 4 * d p Y) + 3 * (4 * (Y / 3 ^ (p + 1))) := by omega
  rw [h5, Nat.add_mul_div_left _ _ (by decide)] at h2
  omega

/-- The total carry of the shift-add map is at most `3` (sharp for `Y = -1` in `Z_3`). -/
theorem carry_le_three (Y : Nat) : ∀ p, 4 * (Y % 3 ^ p) / 3 ^ p ≤ 3 := by
  intro p
  induction p with
  | zero => simp; omega
  | succ p ih =>
    rw [carry_succ]
    have h := digit_lt p Y
    omega

/-! ### Sanity checks (closed numerals only) and audit -/

/-- `4 = 11_3` is a nonzero quiet number (the hypotheses of (2)-(4) are not vacuous). -/
example : d 0 4 = 1 ∧ d 1 4 = 1 ∧ d 2 4 = 0 := by decide

/-- `4 * 4 = 16 = 121_3`: column 1 of `4 * Y` is `2` because `Y = 4` has the factor `11`. -/
example : d 0 (4 * 4) = 1 ∧ d 1 (4 * 4) = 2 ∧ d 2 (4 * 4) = 1 := by decide

/-- `Y = 9 = 100_3` is quiet, has no factor `11`, and `4 * 9 = 36 = 1100_3` is quiet. -/
example : d 3 (4 * 9) = 1 ∧ d 2 (4 * 9) = 1 ∧ d 1 (4 * 9) = 0 ∧ d 0 (4 * 9) = 0 := by decide

/-- `16 = 121_3`: `16 * 4 = 64 = 2101_3` is not quiet (the integer `4` is not a 3-adic exception). -/
example : d 3 (16 * 4) = 2 := by decide

theorem quiet_zero : Quiet 0 := fun q => by rw [digits_zero]; decide

#print axioms one_le_three_pow
#print axioms three_pow_pos
#print axioms digit_lt
#print axioms digit_zero
#print axioms digit_succ
#print axioms digit_div_three
#print axioms digits_zero
#print axioms digits_low_add_shift
#print axioms quiet_low_add_shift
#print axioms digits_ge
#print axioms digits_ge_quiet
#print axioms four_mul_lt
#print axioms four_mul_div_three
#print axioms add_four_mul_div_three
#print axioms digits_four_mul_quiet
#print axioms digits_four_mul_quiet'
#print axioms digit_four_mul_le_two
#print axioms lt_three_pow_self
#print axioms digits_four_mul_quiet_all
#print axioms digit_four_mul_eq_two
#print axioms digit_zero_four_mul_ne_two
#print axioms quiet_four_mul_iff
#print axioms quiet_below_four_mul_iff
#print axioms quiet_below_iff_quiet_four_mul
#print axioms div_three_fortyeight
#print axioms sixteenth_core
#print axioms quiet_sixteenth_mul
#print axioms quiet_three_levels
#print axioms quiet_sixteenth_mul'
#print axioms quiet_zero
#print axioms four_mul_div_pow
#print axioms digits_four_mul_general
#print axioms carry_zero
#print axioms carry_succ
#print axioms carry_le_three
