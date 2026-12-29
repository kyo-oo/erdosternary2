-- F04_classification.lean — OPERATION 114, session 3, seat F04 (Division F, formalisation).
-- Base: the kernel-verified file f03_digits.lean of seat F03, copied verbatim below (lines "F03_digits.lean"
-- through its axiom audit), NOT modified. New material of seat F04 is appended after the base, in sections
-- marked "F04":
--   (1) F02 T3 for integers (classification of 4 * Y + c, c ∈ {0,1,2,3}, on quiet input):
--         c = 0 (base file), c = 1 ↔ "0N", c = 2 never, c = 3 ↔ "00N";
--   (2) C02 T2 (run theorem): for quiet N < 3^n with 4 ∣ N, N / 4 is quiet iff every maximal run of
--         consecutive 1-digits of N has even length (EvenRuns on the digit word).
-- Lean 4.33.0-rc2 core only (prelude; no Mathlib). No sorry, no admit, no new axiom, no native_decide,
-- no set_option. Axiom audit for every theorem at the end of the base and at the end of the file.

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

/-! ### F04 helpers: adding a small constant to a number, one column at a time -/

/-- Column 0 of `x + k` (`k < 3`) is `(d 0 x + k) % 3`. -/
theorem digit_zero_add (x k : Nat) : d 0 (x + k) = (d 0 x + k) % 3 := by
  rw [digit_zero, digit_zero]
  omega

/-- Adding `k` with no carry out of column 0: `d 0 x + k < 3`. -/
theorem div_add_no_carry (x k : Nat) (h : d 0 x + k < 3) : (x + k) / 3 = x / 3 := by
  rw [digit_zero] at h
  omega

/-- Adding `k` with exactly one carry out of column 0: `3 ≤ d 0 x + k < 6`. -/
theorem div_add_one_carry (x k : Nat) (h1 : 3 ≤ d 0 x + k) (h2 : d 0 x + k < 6) :
    (x + k) / 3 = x / 3 + 1 := by
  rw [digit_zero] at h1 h2
  omega

/-- No carry out of column 0: every column `q ≥ 1` of `x + k` is column `q` of `x`. -/
theorem digits_add_no_carry (x k : Nat) (h : d 0 x + k < 3) (q : Nat) (hq : 1 ≤ q) :
    d q (x + k) = d q x := by
  calc d q (x + k) = d (q - 1 + 1) (x + k) := by rw [show q - 1 + 1 = q by omega]
    _ = d (q - 1) ((x + k) / 3) := digit_succ _ _
    _ = d (q - 1) (x / 3) := by rw [div_add_no_carry x k h]
    _ = d (q - 1 + 1) x := (digit_succ _ _).symm
    _ = d q x := by rw [show q - 1 + 1 = q by omega]

/-- One carry out of column 0: every column `q ≥ 1` of `x + k` is column `q - 1` of `x / 3 + 1`. -/
theorem digits_add_one_carry (x k : Nat) (h1 : 3 ≤ d 0 x + k) (h2 : d 0 x + k < 6) (q : Nat) (hq : 1 ≤ q) :
    d q (x + k) = d (q - 1) (x / 3 + 1) := by
  calc d q (x + k) = d (q - 1 + 1) (x + k) := by rw [show q - 1 + 1 = q by omega]
    _ = d (q - 1) ((x + k) / 3) := digit_succ _ _
    _ = d (q - 1) (x / 3 + 1) := by rw [div_add_one_carry x k h1 h2]

/-- A number is quiet iff column 0 is not 2 and the number with its last digit dropped is quiet. -/
theorem quiet_iff_zero_div (x : Nat) : Quiet x ↔ (d 0 x ≠ 2 ∧ Quiet (x / 3)) := by
  constructor
  · intro h
    exact ⟨h 0, fun q => by rw [digit_div_three]; exact h (q + 1)⟩
  · intro h q
    by_cases hq : q = 0
    · subst hq; exact h.1
    · have hq' : q - 1 + 1 = q := by omega
      have h2 := h.2 (q - 1)
      rw [digit_div_three, hq'] at h2
      exact h2

/-- Column 0 of `4 * Y` for quiet `Y` is `d 0 Y`, and `4 * Y / 3 = d 0 Y + 4 * (Y / 3)`. -/
theorem four_mul_div_three_quiet (Y : Nat) (hQ : Quiet Y) : 4 * Y / 3 = d 0 Y + 4 * (Y / 3) := by
  have h : d 0 Y ≠ 2 := hQ 0
  rw [digit_zero] at h
  have hb : Y % 3 ≤ 1 := by
    have hlt : Y % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  rw [four_mul_div_three Y hb, digit_zero]
  omega

/-! ### F04 (1) = F02 T3: classification of `4 * Y + c` for quiet `Y`, `c ∈ {0, 1, 2, 3}` -/

/-- The digit word of `Y` (LSB first) contains no factor `11`. -/
def No11 (Y : Nat) : Prop := ∀ p, 1 ≤ p → ¬ (d p Y = 1 ∧ d (p - 1) Y = 1)

/-- F02 T2 in the notation of this file. -/
theorem quiet_four_mul_iff_no11 (Y : Nat) (hQ : Quiet Y) : Quiet (4 * Y) ↔ No11 Y :=
  quiet_four_mul_iff Y hQ

/-- With a zero in column 0, a factor `11` of `Y` can only sit at columns `≥ 1`, i.e. it is a factor
`11` of `Y / 3`. -/
theorem no11_div_three (Y : Nat) (hd0 : d 0 Y = 0) : No11 (Y / 3) ↔ No11 Y := by
  unfold No11
  constructor
  · intro h p hp1 hpair
    obtain ⟨h1, h2⟩ := hpair
    by_cases hp : p = 1
    · subst hp
      rw [hd0] at h2
      contradiction
    · have h3 : d (p - 1) (Y / 3) = d p Y := by
        rw [digit_div_three, show p - 1 + 1 = p by omega]
      have h4 : d (p - 1 - 1) (Y / 3) = d (p - 1) Y := by
        rw [digit_div_three, show p - 1 - 1 + 1 = p - 1 by omega]
      have h' := h (p - 1) (by omega)
      rw [h3, h4] at h'
      exact h' ⟨h1, h2⟩
  · intro h p hp1 hpair
    obtain ⟨h1, h2⟩ := hpair
    have h3 : d p (Y / 3) = d (p + 1) Y := digit_div_three p Y
    have h4 : d (p - 1) (Y / 3) = d p Y := by
      rw [digit_div_three, show p - 1 + 1 = p by omega]
    rw [h3] at h1
    rw [h4] at h2
    exact h (p + 1) (by omega) ⟨h1, h2⟩

/-- **(1) = F02 T3, `c = 1`.** For quiet `Y`, `4 * Y + 1` is quiet iff `d 0 Y = 0` and the digit word
of `Y` has no factor `11` (word in `0N`). No size hypothesis is needed. -/
theorem quiet_four_mul_add_one (Y : Nat) (hQ : Quiet Y) :
    Quiet (4 * Y + 1) ↔ (d 0 Y = 0 ∧ No11 Y) := by
  obtain ⟨h0, hd⟩ := digits_four_mul_quiet_all Y hQ
  have hq4 : Quiet (4 * Y) ↔ No11 Y := quiet_four_mul_iff Y hQ
  by_cases hd0 : d 0 Y = 0
  · have hW : d 0 (4 * Y) = 0 := by rw [h0, hd0]
    have hnc : d 0 (4 * Y) + 1 < 3 := by omega
    constructor
    · intro h
      have h1 : Quiet (4 * Y) := by
        intro q
        by_cases hq : q = 0
        · subst hq; rw [h0, hd0] <;> decide
        · rw [← digits_add_no_carry (4 * Y) 1 hnc q (by omega)]
          exact h q
      exact ⟨hd0, hq4.mp h1⟩
    · intro ⟨_, h1⟩
      have h1' : Quiet (4 * Y) := hq4.mpr h1
      intro q
      by_cases hq : q = 0
      · subst hq
        rw [digit_zero_add, h0, hd0] <;> decide
      · rw [digits_add_no_carry (4 * Y) 1 hnc q (by omega)]
        exact h1' q
  · have hd1 : d 0 Y = 1 := by
      have := hQ 0
      have := digit_lt 0 Y
      omega
    constructor
    · intro h
      exfalso
      have h2 : d 0 (4 * Y + 1) = 2 := by rw [digit_zero_add, h0, hd1] <;> decide
      exact h 0 h2
    · intro ⟨h, _⟩
      exact absurd h hd0

/-- The closed carry class `4 * Z + 2`. If `Z` is quiet with `d 0 Z = 1` then `4 * Z + 2 = 3 * (4 * (Z / 3) + 2)`,
so quietness of `4 * Z + 2` forces `d p Z = 1` for every column `p` — impossible for an integer
below `3 ^ n` (its column `n` is 0). -/
theorem four_mul_add_two_not_quiet_aux : ∀ n Y, Y < 3 ^ n → Quiet Y → Quiet (4 * Y + 2) → False := by
  intro n
  induction n with
  | zero =>
    intro Y hY hQ h
    have h0 : Y = 0 := by
      have h1 : (3 : Nat) ^ 0 = 1 := rfl
      omega
    subst h0
    have h2 : d 0 (4 * 0 + 2) = 2 := by decide
    exact h 0 h2
  | succ n ih =>
    intro Y hY hQ h
    have hpow : (3 : Nat) ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
    rw [hpow] at hY
    have h0 : d 0 (4 * Y) = d 0 Y := (digits_four_mul_quiet_all Y hQ).1
    have hd1 : d 0 Y = 1 := by
      by_cases hd0 : d 0 Y = 0
      · exfalso
        have h2 : d 0 (4 * Y + 2) = 2 := by rw [digit_zero_add, h0, hd0] <;> decide
        exact h 0 h2
      · have := hQ 0
        have := digit_lt 0 Y
        omega
    have hW : d 0 (4 * Y) = 1 := by rw [h0, hd1]
    have hc1 : 3 ≤ d 0 (4 * Y) + 2 := by omega
    have hc2 : d 0 (4 * Y) + 2 < 6 := by omega
    have hdiv : (4 * Y + 2) / 3 = 4 * (Y / 3) + 2 := by
      rw [div_add_one_carry (4 * Y) 2 hc1 hc2, four_mul_div_three_quiet Y hQ, hd1]
      omega
    have hQ' : Quiet (4 * (Y / 3) + 2) := by
      have hh := (quiet_iff_zero_div (4 * Y + 2)).mp h
      rw [hdiv] at hh
      exact hh.2
    have hY' : Y / 3 < 3 ^ n := by omega
    have hQY' : Quiet (Y / 3) := by
      intro q
      have := hQ (q + 1)
      rwa [← digit_div_three] at this
    exact ih (Y / 3) hY' hQY' hQ'

/-- **(1) = F02 T3, `c = 2`.** For every quiet integer `Y`, `4 * Y + 2` is not quiet. -/
theorem quiet_four_mul_add_two (Y : Nat) (hQ : Quiet Y) : ¬ Quiet (4 * Y + 2) :=
  four_mul_add_two_not_quiet_aux (Y + 1) Y (by
    calc Y < 3 ^ Y := lt_three_pow_self Y
      _ ≤ 3 ^ (Y + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) hQ

/-- **(1) = F02 T3, `c = 3`.** For quiet `Y`, `4 * Y + 3` is quiet iff `d 0 Y = 0`, `d 1 Y = 0` and the
digit word of `Y` has no factor `11` (word in `00N`). No size hypothesis is needed. -/
theorem quiet_four_mul_add_three (Y : Nat) (hQ : Quiet Y) :
    Quiet (4 * Y + 3) ↔ (d 0 Y = 0 ∧ d 1 Y = 0 ∧ No11 Y) := by
  obtain ⟨h0, hd⟩ := digits_four_mul_quiet_all Y hQ
  have hQ' : Quiet (Y / 3) := by
    intro q
    have := hQ (q + 1)
    rwa [← digit_div_three] at this
  have hW : d 0 (4 * Y) = d 0 Y := h0
  have hdl : d 0 Y < 3 := digit_lt 0 Y
  have hc1 : 3 ≤ d 0 (4 * Y) + 3 := by omega
  have hc2 : d 0 (4 * Y) + 3 < 6 := by omega
  have hdiv : (4 * Y + 3) / 3 = 4 * (Y / 3) + (d 0 Y + 1) := by
    rw [div_add_one_carry (4 * Y) 3 hc1 hc2, four_mul_div_three_quiet Y hQ]
    omega
  have hdig : ∀ q, 1 ≤ q → d q (4 * Y + 3) = d (q - 1) (4 * (Y / 3) + (d 0 Y + 1)) := by
    intro q hq
    rw [digits_add_one_carry (4 * Y) 3 hc1 hc2 q hq, ← div_add_one_carry (4 * Y) 3 hc1 hc2, hdiv]
  have hd0' : d 0 (4 * Y + 3) = d 0 Y := by rw [digit_zero_add, h0]; omega
  have hd1' : d 1 Y = d 0 (Y / 3) := (digit_div_three 0 Y).symm
  constructor
  · intro h
    have hq' : Quiet (4 * (Y / 3) + (d 0 Y + 1)) := by
      have hh := (quiet_iff_zero_div (4 * Y + 3)).mp h
      have h2 := hh.2
      rw [hdiv] at h2
      exact h2
    have hd0 : d 0 Y = 0 := by
      by_cases hd1 : d 0 Y = 1
      · exfalso
        have he : d 0 Y + 1 = 2 := by omega
        rw [he] at hq'
        exact quiet_four_mul_add_two (Y / 3) hQ' hq'
      · have := hQ 0
        have := digit_lt 0 Y
        omega
    rw [hd0] at hq'
    have hq1 := (quiet_four_mul_add_one (Y / 3) hQ').mp hq'
    rw [← hd1'] at hq1
    exact ⟨hd0, hq1.1, (no11_div_three Y hd0).mp hq1.2⟩
  · intro ⟨hd0, hd1, hn⟩
    have hn' : No11 (Y / 3) := (no11_div_three Y hd0).mpr hn
    have hq1 : Quiet (4 * (Y / 3) + 1) :=
      (quiet_four_mul_add_one (Y / 3) hQ').mpr ⟨by rw [← hd1']; exact hd1, hn'⟩
    have hq' : Quiet (4 * (Y / 3) + (d 0 Y + 1)) := by rw [hd0]; exact hq1
    intro q
    by_cases hq : q = 0
    · subst hq; rw [hd0']; omega
    · rw [hdig q (by omega)]
      exact hq' (q - 1)

/-! ### F04 (2) = C02 T2: the run theorem -/

/-- Every maximal run of consecutive `1`s of the list (read left to right) has even length. A digit
`2` (or anything above `1`), or a run of odd length, makes it false. -/
def EvenRuns : List Nat → Prop
  | [] => True
  | 0 :: t => EvenRuns t
  | 2 :: _ => False
  | [1] => False
  | 1 :: 1 :: t => EvenRuns t
  | 1 :: 0 :: _ => False
  | 1 :: 2 :: _ => False
  | 1 :: (_ + 3) :: _ => False
  | (_ + 3) :: _ => False

/-- The digit word of `N` of length `n`, least significant digit first. -/
def word (N : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => d 0 N :: word (N / 3) n

theorem word_succ (N n : Nat) : word N (n + 1) = d 0 N :: word (N / 3) n := rfl

theorem word_succ_succ (N n : Nat) :
    word N (n + 2) = d 0 N :: d 0 (N / 3) :: word (N / 3 / 3) n := rfl

theorem even_runs_nil : EvenRuns [] := trivial

theorem even_runs_cons_zero (t : List Nat) : EvenRuns (0 :: t) ↔ EvenRuns t := by
  simp [EvenRuns]

theorem even_runs_cons_one_one (t : List Nat) : EvenRuns (1 :: 1 :: t) ↔ EvenRuns t := by
  simp [EvenRuns]

theorem not_even_runs_singleton_one : ¬ EvenRuns [1] := by simp [EvenRuns]

theorem not_even_runs_cons_two (t : List Nat) : ¬ EvenRuns (2 :: t) := by simp [EvenRuns]

/-- A `1` followed by anything but a `1` is a run of odd length. -/
theorem not_even_runs_cons_one_ne (a : Nat) (t : List Nat) (h : a ≠ 1) : ¬ EvenRuns (1 :: a :: t) := by
  by_cases h0 : a = 0
  · subst h0; simp [EvenRuns]
  · by_cases h2 : a = 2
    · subst h2; simp [EvenRuns]
    · obtain ⟨k, hk⟩ : ∃ k, a = k + 3 := ⟨a - 3, by omega⟩
      subst hk; simp [EvenRuns]

/-- Column 0 of `3 * Z + a` (`a < 3`) is `a`. -/
theorem digit_zero_add_three_mul (a Z : Nat) (ha : a < 3) : d 0 (3 * Z + a) = a := by
  rw [digit_zero]; omega

/-- Dropping column 0 of `3 * Z + a` (`a < 3`) leaves `Z`. -/
theorem div_add_three_mul (a Z : Nat) (ha : a < 3) : (3 * Z + a) / 3 = Z := by omega

/-- Digits of `3 * Z + a` (`a < 3`): column 0 is `a`, all higher columns are those of `Z`. -/
theorem quiet_add_three_mul (a Z : Nat) (ha : a < 3) : Quiet (3 * Z + a) ↔ (a ≠ 2 ∧ Quiet Z) := by
  rw [quiet_iff_zero_div, digit_zero_add_three_mul a Z ha, div_add_three_mul a Z ha]

/-- Shifting by one column preserves quietness. -/
theorem quiet_three_mul (Y : Nat) (hQ : Quiet Y) : Quiet (3 * Y) :=
  (quiet_add_three_mul 0 Y (by decide)).mpr ⟨by decide, hQ⟩

theorem quiet_three_mul_iff (Y : Nat) : Quiet (3 * Y) ↔ Quiet Y := by
  constructor
  · intro h
    exact ((quiet_add_three_mul 0 Y (by decide)).mp h).2
  · intro h
    exact (quiet_add_three_mul 0 Y (by decide)).mpr ⟨by decide, h⟩

/-- Prepending the word `10` (columns 0 and 1: `1`, `0`) preserves quietness. -/
theorem quiet_one_add_nine_mul (Y : Nat) (hQ : Quiet Y) : Quiet (1 + 9 * Y) := by
  have h : 3 * (3 * Y) + 1 = 1 + 9 * Y := by omega
  rw [← h]
  exact (quiet_add_three_mul 1 (3 * Y) (by decide)).mpr ⟨by decide, quiet_three_mul Y hQ⟩

theorem quiet_one_add_nine_mul_iff (Y : Nat) : Quiet (1 + 9 * Y) ↔ Quiet Y := by
  have h : 3 * (3 * Y) + 1 = 1 + 9 * Y := by omega
  constructor
  · intro hh
    have h2 := ((quiet_add_three_mul 1 (3 * Y) (by decide)).mp (h ▸ hh)).2
    exact (quiet_three_mul_iff Y).mp h2
  · intro hq
    exact h ▸ (quiet_add_three_mul 1 (3 * Y) (by decide)).mpr ⟨by decide, quiet_three_mul Y hq⟩

/-! ### Lemma A: even runs force a quiet fourfold -/

/-- **Lemma A (construction half of C02 T2), two consecutive lengths at once.** The statement is proved
for lengths `n` and `n + 1` simultaneously by induction on `n`: the case `d 0 M = 1` drops two digits. -/
theorem even_runs_four_mul_aux : ∀ n, (∀ M, M < 3 ^ n → EvenRuns (word M n) → ∃ Y, Quiet Y ∧ M = 4 * Y)
    ∧ (∀ M, M < 3 ^ (n + 1) → EvenRuns (word M (n + 1)) → ∃ Y, Quiet Y ∧ M = 4 * Y) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun M hM _ => ⟨0, quiet_zero, by have h1 : (3 : Nat) ^ 0 = 1 := rfl; omega⟩, ?_⟩
    intro M hM hE
    have hE' : EvenRuns [d 0 M] := hE
    have h0lt : d 0 M < 3 := digit_lt 0 M
    rcases Nat.lt_or_ge (d 0 M) 1 with hlt1 | hge1
    · have hd0 : d 0 M = 0 := by omega
      have hm : M % 3 = 0 := by rw [← digit_zero, hd0]
      exact ⟨0, quiet_zero, by omega⟩
    · rcases Nat.lt_or_ge (d 0 M) 2 with hlt2 | hge2
      · rw [show d 0 M = 1 by omega] at hE'
        exact absurd hE' not_even_runs_singleton_one
      · rw [show d 0 M = 2 by omega] at hE'
        exact absurd hE' (not_even_runs_cons_two [])
  | succ n ih =>
    obtain ⟨ihA, ihB⟩ := ih
    refine ⟨ihB, ?_⟩
    intro M hM hE
    have hpow : (3 : Nat) ^ (n + 2) = 3 ^ (n + 1) * 3 := Nat.pow_succ 3 (n + 1)
    rw [hpow] at hM
    have hpow2 : (3 : Nat) ^ (n + 2) = 3 ^ n * 3 * 3 := by rw [Nat.pow_succ, Nat.pow_succ]
    have hM2 : M < 3 ^ n * 3 * 3 := by rw [← hpow2]; exact hM
    have hE' : EvenRuns (d 0 M :: d 0 (M / 3) :: word (M / 3 / 3) n) := by
      rw [word_succ] at hE
      exact hE
    have h0lt : d 0 M < 3 := digit_lt 0 M
    rcases Nat.lt_or_ge (d 0 M) 1 with hlt1 | hge1
    · have hd0 : d 0 M = 0 := by omega
      rw [hd0, even_runs_cons_zero] at hE'
      have hE'' : EvenRuns (word (M / 3) (n + 1)) := hE'
      obtain ⟨Y, hQY, hM'⟩ := ihB (M / 3) (by omega) hE''
      have hm : M % 3 = 0 := by rw [← digit_zero, hd0]
      exact ⟨3 * Y, quiet_three_mul Y hQY, by omega⟩
    · rcases Nat.lt_or_ge (d 0 M) 2 with hlt2 | hge2
      · have hd1 : d 0 M = 1 := by omega
        rw [hd1] at hE'
        have h1lt : d 0 (M / 3) < 3 := digit_lt 0 (M / 3)
        by_cases hd1' : d 0 (M / 3) = 1
        · rw [hd1', even_runs_cons_one_one] at hE'
          obtain ⟨Y, hQY, hM'⟩ := ihA (M / 3 / 3) (by omega) hE'
          have hm : M % 3 = 1 := by rw [← digit_zero, hd1]
          have hm' : (M / 3) % 3 = 1 := by rw [← digit_zero, hd1']
          exact ⟨1 + 9 * Y, quiet_one_add_nine_mul Y hQY, by omega⟩
        · exact absurd hE' (not_even_runs_cons_one_ne _ _ hd1')
      · have hd2 : d 0 M = 2 := by omega
        rw [hd2] at hE'
        exact absurd hE' (not_even_runs_cons_two _)

/-- **Lemma A (construction half of C02 T2).** If the length-`n` digit word of `M < 3 ^ n` has even
runs then `M = 4 * Y` for a quiet `Y` (in particular `4 ∣ M` and `M / 4` is quiet). -/
theorem even_runs_four_mul (n M : Nat) (hM : M < 3 ^ n) (hE : EvenRuns (word M n)) :
    ∃ Y, Quiet Y ∧ M = 4 * Y :=
  (even_runs_four_mul_aux n).1 M hM hE

/-! ### Lemma B: the digit word of a quiet fourfold has even runs -/

/-- **Lemma B (runs half of C02 T2), two consecutive lengths at once.** As in Lemma A, the case
`d 0 Y = 1` drops two digits, so the statement for lengths `n` and `n + 1` is proved together. -/
theorem even_runs_four_mul_quiet_aux : ∀ n, (∀ Y, Quiet Y → Quiet (4 * Y) → 4 * Y < 3 ^ n →
      EvenRuns (word (4 * Y) n))
    ∧ (∀ Y, Quiet Y → Quiet (4 * Y) → 4 * Y < 3 ^ (n + 1) → EvenRuns (word (4 * Y) (n + 1))) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun Y _ _ _ => trivial, ?_⟩
    intro Y hQ _ hlt
    have h1 : (3 : Nat) ^ 1 = 3 := rfl
    rw [h1] at hlt
    have hY0 : Y = 0 := by omega
    subst hY0
    have hz : d 0 (4 * 0) = 0 := digits_zero 0
    show EvenRuns (d 0 (4 * 0) :: word (4 * 0 / 3) 0)
    rw [hz, even_runs_cons_zero]
    trivial
  | succ n ih =>
    obtain ⟨ihA, ihB⟩ := ih
    refine ⟨ihB, ?_⟩
    intro Y hQ hQ4 hlt
    have hpow : (3 : Nat) ^ (n + 2) = 3 ^ (n + 1) * 3 := Nat.pow_succ 3 (n + 1)
    rw [hpow] at hlt
    have hpow2 : (3 : Nat) ^ (n + 2) = 3 ^ n * 3 * 3 := by rw [Nat.pow_succ, Nat.pow_succ]
    have hbound : 4 * Y < 3 ^ n * 3 * 3 := by rw [← hpow2]; exact hlt
    obtain ⟨h0, hd⟩ := digits_four_mul_quiet_all Y hQ
    have hQ' : Quiet (Y / 3) := by
      intro q
      have := hQ (q + 1)
      rwa [← digit_div_three] at this
    have hQ'' : Quiet (Y / 3 / 3) := by
      intro q
      have := hQ' (q + 1)
      rwa [← digit_div_three] at this
    have hdiv : 4 * Y / 3 = d 0 Y + 4 * (Y / 3) := four_mul_div_three_quiet Y hQ
    have h0lt : d 0 Y < 3 := digit_lt 0 Y
    have hQdiv : Quiet (4 * Y / 3) := ((quiet_iff_zero_div (4 * Y)).mp hQ4).2
    rw [word_succ, h0]
    rcases Nat.lt_or_ge (d 0 Y) 1 with hlt1 | hge1
    · have hd0 : d 0 Y = 0 := by omega
      rw [hd0, even_runs_cons_zero, hdiv, hd0]
      have hz : 0 + 4 * (Y / 3) = 4 * (Y / 3) := by omega
      rw [hz]
      rw [hdiv, hd0, hz] at hQdiv
      have hlt' : 4 * (Y / 3) < 3 ^ (n + 1) := by omega
      exact ihB (Y / 3) hQ' hQdiv hlt'
    · rcases Nat.lt_or_ge (d 0 Y) 2 with hlt2 | hge2
      · have hd1 : d 0 Y = 1 := by omega
        rw [hd1, hdiv, hd1, word_succ]
        have hdM : d 0 (1 + 4 * (Y / 3)) = (d 0 (Y / 3) + 1) % 3 := by
          rw [digit_zero, digit_zero]
          omega
        have h1lt : d 0 (Y / 3) < 3 := digit_lt 0 (Y / 3)
        rw [hdiv, hd1] at hQdiv
        by_cases hd1' : d 0 (Y / 3) = 1
        · exfalso
          rw [hd1'] at hdM
          have hdM2 : d 0 (1 + 4 * (Y / 3)) = 2 := by rw [hdM] <;> decide
          have h2 : d 1 (4 * Y) = 2 := by
            rw [← digit_div_three, hdiv, hd1]
            exact hdM2
          exact hQ4 1 h2
        · have hd0' : d 0 (Y / 3) = 0 := by
            have := hQ' 0
            omega
          rw [hd0'] at hdM
          have hdM1 : d 0 (1 + 4 * (Y / 3)) = 1 := by rw [hdM] <;> decide
          have hdMdiv : (1 + 4 * (Y / 3)) / 3 = 4 * (Y / 3 / 3) := by
            have hz : (Y / 3) % 3 = 0 := by rw [← digit_zero, hd0']
            omega
          rw [hdM1, hdMdiv, even_runs_cons_one_one]
          have hQd' : Quiet ((1 + 4 * (Y / 3)) / 3) := ((quiet_iff_zero_div (1 + 4 * (Y / 3))).mp hQdiv).2
          rw [hdMdiv] at hQd'
          have hlt' : (1 + 4 * (Y / 3)) / 3 < 3 ^ n := by omega
          rw [hdMdiv] at hlt'
          exact ihA (Y / 3 / 3) hQ'' hQd' hlt'
      · exfalso
        have hd2 : d 0 Y = 2 := by omega
        exact absurd hd2 (hQ 0)

/-- **Lemma B (runs half of C02 T2).** If `Y` and `4 * Y` are quiet and `4 * Y < 3 ^ n` then the
length-`n` digit word of `4 * Y` has even runs. -/
theorem even_runs_four_mul_quiet (n Y : Nat) (hQ : Quiet Y) (hQ4 : Quiet (4 * Y)) (hlt : 4 * Y < 3 ^ n) :
    EvenRuns (word (4 * Y) n) :=
  (even_runs_four_mul_quiet_aux n).1 Y hQ hQ4 hlt

/-! ### (2) = C02 T2: the run theorem -/

/-- **(2) = C02 T2 (run theorem).** Let `N < 3 ^ n` be quiet with `4 ∣ N`. Then `N / 4` is quiet iff
every maximal run of consecutive `1`-digits of `N` has even length, i.e. iff the length-`n` digit word
of `N` (least significant digit first) has even runs. -/
theorem run_theorem (n N : Nat) (hN : N < 3 ^ n) (hQ : Quiet N) (h4 : 4 ∣ N) :
    Quiet (N / 4) ↔ EvenRuns (word N n) := by
  constructor
  · intro h
    obtain ⟨Y, hY⟩ : ∃ Y, N = 4 * Y := ⟨N / 4, (Nat.mul_div_cancel' h4).symm⟩
    subst hY
    have hY4 : 4 * Y / 4 = Y := by omega
    rw [hY4] at h
    exact even_runs_four_mul_quiet n Y h hQ hN
  · intro h
    obtain ⟨Y, hQY, hY⟩ := even_runs_four_mul n N hN h
    have h4 : 4 * Y / 4 = Y := by omega
    rw [hY, h4]
    exact hQY

/-! ### The word of the brief, and corollaries -/

/-- Appending one more (more significant) column at the end of the word. -/
theorem word_append (N n : Nat) : word N (n + 1) = word N n ++ [d n N] := by
  induction n generalizing N with
  | zero => rfl
  | succ n ih =>
    rw [word_succ, ih (N / 3), word_succ, List.cons_append, ← digit_div_three]

/-- The recursive word is the word of the brief: `word N n = (List.range n).map (fun p => d p N)`. -/
theorem word_eq_range (N n : Nat) : word N n = (List.range n).map (fun p => d p N) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word_append, ih, List.range_succ, List.map_append, List.map_cons, List.map_nil]

/-- The head of a list with even runs is `0` or `1`. -/
theorem even_runs_cons_le_one (a : Nat) (t : List Nat) (h : EvenRuns (a :: t)) : a ≤ 1 := by
  by_cases h1 : a = 1
  · omega
  · by_cases h0 : a = 0
    · omega
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
      rcases k with _ | k
      · rw [hk] at h
        simp [EvenRuns] at h
      · rw [hk] at h
        simp [EvenRuns] at h

/-- Even runs force every digit of the word to be `0` or `1` (two consecutive lengths at once, since
the case `d 0 N = 1` drops two digits). -/
theorem even_runs_digits_le_one_aux : ∀ n, (∀ N, EvenRuns (word N n) → ∀ q, q < n → d q N ≤ 1)
    ∧ (∀ N, EvenRuns (word N (n + 1)) → ∀ q, q < n + 1 → d q N ≤ 1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun N _ q hq => by exfalso; omega, ?_⟩
    intro N hE q hq
    have hE' : EvenRuns [d 0 N] := hE
    have h0 : d 0 N ≤ 1 := even_runs_cons_le_one _ _ hE'
    have : q = 0 := by omega
    subst this
    exact h0
  | succ n ih =>
    obtain ⟨ihA, ihB⟩ := ih
    refine ⟨ihB, ?_⟩
    intro N hE q hq
    have hE' : EvenRuns (d 0 N :: word (N / 3) (n + 1)) := by rw [word_succ] at hE; exact hE
    have h0 : d 0 N ≤ 1 := even_runs_cons_le_one _ _ hE'
    by_cases hq0 : q = 0
    · subst hq0; exact h0
    · rcases Nat.lt_or_ge (d 0 N) 1 with hlt1 | hge1
      · have hd0 : d 0 N = 0 := by omega
        rw [hd0, even_runs_cons_zero] at hE'
        have h1 := ihB (N / 3) hE' (q - 1) (by omega)
        rw [digit_div_three, show q - 1 + 1 = q by omega] at h1
        exact h1
      · have hd1 : d 0 N = 1 := by omega
        rw [hd1] at hE'
        have hE'' : EvenRuns (1 :: d 0 (N / 3) :: word (N / 3 / 3) n) := by
          rw [word_succ] at hE'
          exact hE'
        have h1lt : d 0 (N / 3) < 3 := digit_lt 0 (N / 3)
        by_cases hd1' : d 0 (N / 3) = 1
        · rw [hd1', even_runs_cons_one_one] at hE''
          by_cases hq1 : q = 1
          · subst hq1
            rw [← digit_div_three]
            omega
          · have h2 := ihA (N / 3 / 3) hE'' (q - 2) (by omega)
            rw [digit_div_three, digit_div_three, show q - 2 + 1 + 1 = q by omega] at h2
            exact h2
        · exact absurd hE'' (not_even_runs_cons_one_ne _ _ hd1')

/-- Every digit of a word with even runs is `0` or `1`. -/
theorem even_runs_digits_le_one (n N : Nat) (hE : EvenRuns (word N n)) : ∀ q, q < n → d q N ≤ 1 :=
  (even_runs_digits_le_one_aux n).1 N hE

theorem quiet_below_iff_quiet (n N : Nat) (hN : N < 3 ^ n) : QuietBelow n N ↔ Quiet N := by
  constructor
  · intro h q
    by_cases hq : q < n
    · exact h q hq
    · rw [digits_ge n N hN q (by omega)]
      decide
  · intro h q hq
    exact h q

/-- Even runs in the length-`n` word of `N < 3 ^ n` force `N` to be quiet. -/
theorem even_runs_quiet (n N : Nat) (hN : N < 3 ^ n) (hE : EvenRuns (word N n)) : Quiet N := by
  have h := quiet_below_iff_quiet n N hN
  apply h.mp
  intro q hq
  have h1 := even_runs_digits_le_one n N hE q hq
  omega

/-- **(2) = C02 T2 (run theorem), in the formulation of the brief.** Let `N < 3 ^ n` be quiet with
`4 ∣ N`. Then `N / 4` is quiet iff every maximal run of consecutive `1`-digits of `N` has even length,
i.e. iff `(List.range n).map (fun p => d p N)` has even runs. -/
theorem run_theorem' (n N : Nat) (hN : N < 3 ^ n) (hQ : Quiet N) (h4 : 4 ∣ N) :
    Quiet (N / 4) ↔ EvenRuns ((List.range n).map (fun p => d p N)) := by
  rw [← word_eq_range]
  exact run_theorem n N hN hQ h4

/-- Conversely, even runs force the hypotheses: `N` is quiet and `4 ∣ N`. -/
theorem even_runs_quiet_four_dvd (n N : Nat) (hN : N < 3 ^ n) (hE : EvenRuns (word N n)) :
    Quiet N ∧ 4 ∣ N ∧ Quiet (N / 4) := by
  obtain ⟨Y, hQY, hY⟩ := even_runs_four_mul n N hN hE
  have h4 : 4 * Y / 4 = Y := by omega
  refine ⟨even_runs_quiet n N hN hE, ⟨Y, hY⟩, ?_⟩
  rw [hY, h4]
  exact hQY

/-- Combined: for `N < 3 ^ n`, the digit word of `N` has even runs iff `N` is a quiet fourfold
(`N = 4 * Y`, `Y` quiet, `N` quiet). -/
theorem even_runs_iff_quiet_four_mul (n N : Nat) (hN : N < 3 ^ n) :
    EvenRuns (word N n) ↔ Quiet N ∧ ∃ Y, Quiet Y ∧ N = 4 * Y := by
  constructor
  · intro h
    obtain ⟨Y, hQY, hY⟩ := even_runs_four_mul n N hN h
    exact ⟨even_runs_quiet n N hN h, Y, hQY, hY⟩
  · intro ⟨hQ, Y, hQY, hY⟩
    subst hY
    exact even_runs_four_mul_quiet n Y hQY hQ hN

/-! ### Sanity checks on closed numerals -/

/-- Quietness of a closed numeral from its (finitely many) digits. -/
theorem quiet_of_digits (x n : Nat) (hx : x < 3 ^ n) (h : ∀ q, q < n → d q x ≠ 2) : Quiet x := by
  intro q
  by_cases hq : q < n
  · exact h q hq
  · rw [digits_ge n x hx q (by omega)]
    decide

/-- `No11` for a closed numeral from its (finitely many) digits. -/
theorem no11_of_digits (x n : Nat) (hx : x < 3 ^ n)
    (h : ∀ p, 1 ≤ p → p < n → ¬ (d p x = 1 ∧ d (p - 1) x = 1)) : No11 x := by
  intro p _ hpair
  by_cases hpn : p < n
  · exact h p (by omega) hpn hpair
  · obtain ⟨h1, _⟩ := hpair
    rw [digits_ge n x hx p (by omega)] at h1
    contradiction

theorem quiet_one : Quiet 1 := quiet_of_digits 1 1 (by decide) (by
  intro q hq; rcases (show q = 0 by omega) with rfl; decide)

theorem quiet_three : Quiet 3 := quiet_of_digits 3 2 (by decide) (by
  intro q hq; rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> decide)

theorem quiet_four : Quiet 4 := quiet_of_digits 4 2 (by decide) (by
  intro q hq; rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> decide)

theorem quiet_nine : Quiet 9 := quiet_of_digits 9 3 (by decide) (by
  intro q hq; rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;> decide)

theorem quiet_ten : Quiet 10 := quiet_of_digits 10 3 (by decide) (by
  intro q hq; rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;> decide)

theorem no11_three : No11 3 := no11_of_digits 3 2 (by decide) (by
  intro p _ hp; rcases (show p = 1 by omega) with rfl; decide)

theorem no11_nine : No11 9 := no11_of_digits 9 3 (by decide) (by
  intro p _ hp; rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl <;> decide)

/-- `Y = 0`: `4 * Y + 1 = 1 = 1_3` and `4 * Y + 3 = 3 = 10_3` are quiet, `4 * Y + 2 = 2_3` is not. -/
example : Quiet (4 * 0 + 1) ∧ Quiet (4 * 0 + 3) ∧ ¬ Quiet (4 * 0 + 2) := by
  refine ⟨(quiet_four_mul_add_one 0 quiet_zero).mpr ⟨by decide, no11_of_digits 0 1 (by decide) ?_⟩,
    (quiet_four_mul_add_three 0 quiet_zero).mpr ⟨by decide, by decide, no11_of_digits 0 1 (by decide) ?_⟩,
    quiet_four_mul_add_two 0 quiet_zero⟩ <;>
  · intro p _ hp
    exact absurd (show (1 : Nat) ≤ p by omega) (by omega)

/-- `Y = 1`: `4 * Y + 1 = 5 = 12_3` and `4 * Y + 3 = 7 = 21_3` are not quiet (column 0 of `Y` is 1). -/
example : ¬ Quiet (4 * 1 + 1) ∧ ¬ Quiet (4 * 1 + 3) := by
  constructor
  · intro h
    exact absurd ((quiet_four_mul_add_one 1 quiet_one).mp h).1 (by decide)
  · intro h
    exact absurd ((quiet_four_mul_add_three 1 quiet_one).mp h).1 (by decide)

/-- `Y = 3 = 10_3`: `4 * Y + 1 = 13 = 111_3` is quiet, `4 * Y + 3 = 15 = 120_3` is not (column 1 is 1). -/
example : Quiet (4 * 3 + 1) ∧ ¬ Quiet (4 * 3 + 3) := by
  constructor
  · exact (quiet_four_mul_add_one 3 quiet_three).mpr ⟨by decide, no11_three⟩
  · intro h
    exact absurd ((quiet_four_mul_add_three 3 quiet_three).mp h).2.1 (by decide)

/-- `Y = 4 = 11_3` has a factor `11`: `4 * Y + 1 = 17 = 122_3` and `4 * Y + 3 = 19 = 201_3` are not quiet. -/
example : ¬ Quiet (4 * 4 + 1) ∧ ¬ Quiet (4 * 4 + 3) := by
  constructor
  · intro h
    exact absurd (((quiet_four_mul_add_one 4 quiet_four).mp h).2 1 (by decide) ⟨by decide, by decide⟩)
      (by decide)
  · intro h
    exact absurd (((quiet_four_mul_add_three 4 quiet_four).mp h).2.2 1 (by decide) ⟨by decide, by decide⟩)
      (by decide)

/-- `Y = 9 = 100_3`: `4 * Y + 1 = 37 = 1101_3` and `4 * Y + 3 = 39 = 1110_3` are quiet. -/
example : Quiet (4 * 9 + 1) ∧ Quiet (4 * 9 + 3) := by
  exact ⟨(quiet_four_mul_add_one 9 quiet_nine).mpr ⟨by decide, no11_nine⟩,
    (quiet_four_mul_add_three 9 quiet_nine).mpr ⟨by decide, by decide, no11_nine⟩⟩

/-- `EvenRuns` on the words of the brief's definition: `[1,1,0]`, `[1,1,1,1]`, `[1,1,0,1,1]` are even;
`[1]`, `[1,1,1]`, `[1,0]`, `[1,0,1,1]`, `[1,2,1]` are not (a `1` followed by a non-`1` is an odd run). -/
example : EvenRuns [1, 1, 0] ∧ EvenRuns [1, 1, 1, 1] ∧ EvenRuns [1, 1, 0, 1, 1] :=
  ⟨trivial, trivial, trivial⟩

example : ¬ EvenRuns [1] ∧ ¬ EvenRuns [1, 1, 1] ∧ ¬ EvenRuns [1, 0] ∧ ¬ EvenRuns [1, 0, 1, 1]
    ∧ ¬ EvenRuns [1, 2, 1] := by
  constructor <;> simp [EvenRuns]

/-- The words of the sanity numerals: `36 = 1100_3`, `13 = 111_3`, `37 = 1101_3`, `40 = 1111_3`. -/
example : word 36 4 = [0, 0, 1, 1] := by decide
example : word 13 3 = [1, 1, 1] := by decide
example : word 37 4 = [1, 0, 1, 1] := by decide
example : word 40 4 = [1, 1, 1, 1] := by decide
example : (List.range 4).map (fun p => d p 36) = [0, 0, 1, 1] := by decide

theorem quiet_thirtysix : Quiet 36 := quiet_of_digits 36 4 (by decide) (by
  intro q hq; rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl | rfl <;> decide)

theorem quiet_forty : Quiet 40 := quiet_of_digits 40 4 (by decide) (by
  intro q hq; rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl | rfl <;> decide)

theorem quiet_thirteen : Quiet 13 := quiet_of_digits 13 3 (by decide) (by
  intro q hq; rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;> decide)

/-- Run theorem, `N = 36 = 1100_3 = 4 * 9`: `36 / 4 = 9 = 100_3` is quiet and `word 36 4` has even runs. -/
example : Quiet (36 / 4) ∧ EvenRuns (word 36 4) := by
  have rt := run_theorem 4 36 (by decide) quiet_thirtysix ⟨9, by decide⟩
  have hd : 36 / 4 = 9 := by decide
  rw [hd] at rt
  exact ⟨hd ▸ quiet_nine, rt.mp quiet_nine⟩

/-- Run theorem, `N = 40 = 1111_3 = 4 * 10`: `40 / 4 = 10 = 101_3` is quiet and `word 40 4` has even runs. -/
example : Quiet (40 / 4) ∧ EvenRuns (word 40 4) := by
  have rt := run_theorem 4 40 (by decide) quiet_forty ⟨10, by decide⟩
  have hd : 40 / 4 = 10 := by decide
  rw [hd] at rt
  exact ⟨hd ▸ quiet_ten, rt.mp quiet_ten⟩

/-- Run theorem, `N = 13 = 111_3` is quiet with `4 ∤ 13`; `13 / 4 = 3` is quiet but `word 13 3` has odd
runs (the divisibility hypothesis is needed). -/
example : Quiet 13 ∧ Quiet (13 / 4) ∧ ¬ EvenRuns (word 13 3) := by
  refine ⟨quiet_thirteen, ?_, ?_⟩
  · rw [show 13 / 4 = 3 by decide]
    exact quiet_three
  · rw [show word 13 3 = [1, 1, 1] from by decide]
    simp [EvenRuns]

/-- Run theorem, `N = 16 = 121_3`: `16 / 4 = 4 = 11_3` is quiet but `16` is not quiet (its word has a `2`),
so the quietness hypothesis is needed. -/
example : ¬ Quiet 16 ∧ Quiet (16 / 4) := by
  refine ⟨fun h => h 1 (by decide), ?_⟩
  rw [show 16 / 4 = 4 by decide]
  exact quiet_four

/-- Run theorem, `N = 37 = 1101_3`: quiet, `37 / 4 = 9` quiet, but `4 ∤ 37` and `word 37 4 = [1,0,1,1]`
has a run of length 1. -/
example : Quiet 37 ∧ Quiet (37 / 4) ∧ ¬ EvenRuns (word 37 4) := by
  refine ⟨quiet_of_digits 37 4 (by decide) (by
      intro q hq; rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl | rfl <;> decide),
    ?_, ?_⟩
  · rw [show 37 / 4 = 9 by decide]
    exact quiet_nine
  · rw [show word 37 4 = [1, 0, 1, 1] from by decide]
    simp [EvenRuns]

/-! ### F04 axiom audit -/

#print axioms digit_zero_add
#print axioms div_add_no_carry
#print axioms div_add_one_carry
#print axioms digits_add_no_carry
#print axioms digits_add_one_carry
#print axioms quiet_iff_zero_div
#print axioms four_mul_div_three_quiet
#print axioms quiet_four_mul_iff_no11
#print axioms no11_div_three
#print axioms quiet_four_mul_add_one
#print axioms four_mul_add_two_not_quiet_aux
#print axioms quiet_four_mul_add_two
#print axioms quiet_four_mul_add_three
#print axioms word_succ
#print axioms word_succ_succ
#print axioms even_runs_nil
#print axioms even_runs_cons_zero
#print axioms even_runs_cons_one_one
#print axioms not_even_runs_singleton_one
#print axioms not_even_runs_cons_two
#print axioms not_even_runs_cons_one_ne
#print axioms digit_zero_add_three_mul
#print axioms div_add_three_mul
#print axioms quiet_add_three_mul
#print axioms quiet_three_mul
#print axioms quiet_three_mul_iff
#print axioms quiet_one_add_nine_mul
#print axioms quiet_one_add_nine_mul_iff
#print axioms even_runs_four_mul_aux
#print axioms even_runs_four_mul
#print axioms even_runs_four_mul_quiet_aux
#print axioms even_runs_four_mul_quiet
#print axioms run_theorem
#print axioms word_append
#print axioms word_eq_range
#print axioms even_runs_cons_le_one
#print axioms even_runs_digits_le_one_aux
#print axioms even_runs_digits_le_one
#print axioms quiet_below_iff_quiet
#print axioms even_runs_quiet
#print axioms run_theorem'
#print axioms even_runs_quiet_four_dvd
#print axioms even_runs_iff_quiet_four_mul
#print axioms quiet_of_digits
#print axioms no11_of_digits
#print axioms quiet_one
#print axioms quiet_three
#print axioms quiet_four
#print axioms quiet_nine
#print axioms quiet_ten
#print axioms no11_three
#print axioms no11_nine
#print axioms quiet_thirtysix
#print axioms quiet_forty
#print axioms quiet_thirteen
