
/-! ### C01 Theorem S (squares), wave 8: a quiet integer with a quiet square is `0` or a power of `3`

Port of Theorem S of `reports/C01.md` (upheld by `reports/I06.md`). Route: strong induction through the
size bound `Y < 3 ^ n`, peeling one ternary digit per step. `Y ≡ 0 (mod 3)`: reduce to `Y / 3`.
`Y ≡ 2 (mod 3)`: not quiet. `Y ≡ 1 (mod 3)`: if `Y = 1` done; otherwise `Y = 3 ^ 0 * (1 + 3 ^ (b+1) * W)`
with `W ≡ 1 (mod 3)` (`lowest_one`) and the key lemma `square_digit_two` exhibits a digit `2` in `Y * Y`. -/

/-- **Shift lemma.** Column `q + k` of `3 ^ k * W` is column `q` of `W`. -/
theorem digit_shift (k q W : Nat) : d (q + k) (3 ^ k * W) = d q W := by
  unfold d
  rw [Nat.pow_add, Nat.mul_comm (3 ^ q) (3 ^ k), ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ (three_pow_pos k)]

/-- Column `a` of `3 ^ a * W` is `W % 3`. -/
theorem digit_shift_zero (a W : Nat) : d a (3 ^ a * W) = W % 3 := by
  have h := digit_shift a 0 W
  rw [Nat.zero_add, digit_zero] at h
  exact h

/-- Quietness of `3 ^ k * W` implies quietness of `W`. -/
theorem quiet_of_quiet_shift (k W : Nat) (h : Quiet (3 ^ k * W)) : Quiet W := by
  intro q
  have h' := h (q + k)
  rwa [digit_shift] at h'

/-- Every nonzero quiet `Z < 3 ^ n` is `3 ^ b * W` with `W % 3 = 1`: the lowest nonzero digit of a
quiet number is a `1`, and factoring out the powers of three below it leaves a unit `≡ 1 (mod 3)`. -/
theorem lowest_one : ∀ n Z, Z < 3 ^ n → Quiet Z → Z ≠ 0 → ∃ b W, Z = 3 ^ b * W ∧ W % 3 = 1 := by
  intro n
  induction n with
  | zero =>
    intro Z hZ _ hne
    have h1 : (3 : Nat) ^ 0 = 1 := rfl
    omega
  | succ n ih =>
    intro Z hZ hQ hne
    have hpow : (3 : Nat) ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
    rw [hpow] at hZ
    have hmod : Z % 3 = 0 ∨ Z % 3 = 1 := by
      have h := hQ 0
      rw [digit_zero] at h
      omega
    rcases hmod with h0 | h1
    · have hZ' : Z / 3 < 3 ^ n := by omega
      have hQ' : Quiet (Z / 3) := by
        intro q
        have h := hQ (q + 1)
        rwa [← digit_div_three] at h
      have hne' : Z / 3 ≠ 0 := by omega
      obtain ⟨b, W, hb, hW⟩ := ih (Z / 3) hZ' hQ' hne'
      refine ⟨b + 1, W, ?_, hW⟩
      have hZ3 : Z = 3 * (Z / 3) := by omega
      have hp1 : 3 ^ (b + 1) = 3 * 3 ^ b := Nat.pow_succ' (m := 3) (n := b)
      rw [hZ3, hb, hp1, Nat.mul_assoc]
    · exact ⟨0, Z, by simp, h1⟩

/-- **Core computation.** If `W ≡ 1 (mod 3)` and `1 ≤ m`, then `1 + 2 * 3 ^ m * W + 3 ^ (m + 1) * T`
has digit `2` in column `m`: column `m` receives `2 * W ≡ 2`, nothing carries into it from below
(only the unit `1`) and the `T`-term starts at column `m + 1`. -/
theorem digit_two_core (m W T : Nat) (hm : 1 ≤ m) (hW : W % 3 = 1) :
    d m (1 + 2 * 3 ^ m * W + 3 ^ (m + 1) * T) = 2 := by
  have hu : 3 ≤ 3 ^ m := by
    have h := Nat.pow_le_pow_right (n := 3) (by decide) hm
    simpa using h
  have hv : 3 ^ (m + 1) = 3 ^ m * 3 := Nat.pow_succ 3 m
  have hsum : 1 + 2 * 3 ^ m * W + 3 ^ (m + 1) * T = 1 + 3 ^ m * (2 * W + 3 * T) := by
    simp only [hv, Nat.mul_comm 2 (3 ^ m), Nat.mul_assoc, Nat.mul_add, Nat.add_assoc]
  unfold d
  rw [hsum, Nat.add_mul_div_left _ _ (three_pow_pos m)]
  have h1 : 1 / 3 ^ m = 0 := Nat.div_eq_of_lt (by omega)
  rw [h1, Nat.zero_add, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.mul_mod, hW]

/-- **Key lemma (C01 Theorem S, combinatorial core: digit `2` at `a + b`).** Let
`Y = 3 ^ a * (1 + 3 ^ b * Z)` be quiet with `Z % 3 = 1`. Then the two lowest `1`-digits of `Y` are
at columns `a` and `a + b` (quietness forces `b ≥ 1`), and `Y * Y` has digit `2` in column
`a + (a + b) = 2 * a + b`. -/
theorem square_digit_two (a b Z : Nat) (hQ : Quiet (3 ^ a * (1 + 3 ^ b * Z))) (hZ : Z % 3 = 1) :
    d (2 * a + b) ((3 ^ a * (1 + 3 ^ b * Z)) * (3 ^ a * (1 + 3 ^ b * Z))) = 2 := by
  by_cases hb : 1 ≤ b
  · have hmul : (3 ^ a * (1 + 3 ^ b * Z)) * (3 ^ a * (1 + 3 ^ b * Z))
        = 3 ^ (a + a) * ((1 + 3 ^ b * Z) * (1 + 3 ^ b * Z)) := by
      rw [Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hpos : 2 * a + b = b + (a + a) := by omega
    rw [hmul, hpos, digit_shift]
    have hzz : 3 ^ b * Z * (3 ^ b * Z) = 3 ^ (b + b) * (Z * Z) := by
      rw [Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hbb : b + b = (b + 1) + (b - 1) := by omega
    have hzz' : 3 ^ b * Z * (3 ^ b * Z) = 3 ^ (b + 1) * (3 ^ (b - 1) * (Z * Z)) := by
      rw [hzz, hbb, Nat.pow_add, Nat.mul_assoc]
    have h2 : 2 * 3 ^ b * Z = 2 * (3 ^ b * Z) := Nat.mul_assoc 2 (3 ^ b) Z
    have hsq : (1 + 3 ^ b * Z) * (1 + 3 ^ b * Z)
        = 1 + 2 * 3 ^ b * Z + 3 ^ (b + 1) * (3 ^ (b - 1) * (Z * Z)) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, hzz', h2]
      omega
    rw [hsq]
    exact digit_two_core b Z (3 ^ (b - 1) * (Z * Z)) hb hZ
  · exfalso
    have hb0 : b = 0 := by omega
    have e : 3 ^ a * (1 + 3 ^ b * Z) = 3 ^ a * (1 + Z) := by simp [hb0]
    rw [e] at hQ
    have h : d a (3 ^ a * (1 + Z)) = 2 := by
      rw [digit_shift_zero]
      omega
    exact hQ a h

/-- **C01 Theorem S**, by induction on the size bound `Y < 3 ^ n`. -/
theorem main_aux : ∀ n Y, Y < 3 ^ n → Quiet Y → Quiet (Y * Y) → Y = 0 ∨ ∃ a : Nat, Y = 3 ^ a := by
  intro n
  induction n with
  | zero =>
    intro Y hY _ _
    have h1 : (3 : Nat) ^ 0 = 1 := rfl
    omega
  | succ n ih =>
    intro Y hY hQ hQQ
    have hpow : (3 : Nat) ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
    rw [hpow] at hY
    have hmod : Y % 3 = 0 ∨ Y % 3 = 1 := by
      have h := hQ 0
      rw [digit_zero] at h
      omega
    have hZ' : Y / 3 < 3 ^ n := by omega
    have hQZ : Quiet (Y / 3) := by
      intro q
      have h := hQ (q + 1)
      rwa [← digit_div_three] at h
    rcases hmod with h0 | h1
    · have hYz : Y = 3 * (Y / 3) := by omega
      have hsq : Y * Y = 3 ^ 2 * ((Y / 3) * (Y / 3)) := by
        rw [congrArg (fun y : Nat => y * y) hYz, Nat.pow_two]
        simp only [Nat.mul_comm, Nat.mul_left_comm]
      have hQQZ : Quiet ((Y / 3) * (Y / 3)) :=
        quiet_of_quiet_shift 2 _ (by rw [← hsq]; exact hQQ)
      rcases ih (Y / 3) hZ' hQZ hQQZ with h | ⟨a, ha⟩
      · exact Or.inl (by omega)
      · refine Or.inr ⟨a + 1, ?_⟩
        have hp1 : 3 ^ (a + 1) = 3 * 3 ^ a := Nat.pow_succ' (m := 3) (n := a)
        rw [hYz, ha, hp1]
    · by_cases hZ0 : Y / 3 = 0
      · refine Or.inr ⟨0, ?_⟩
        have hY1 : Y = 1 + 3 * (Y / 3) := by omega
        rw [hY1, hZ0]
      · exfalso
        obtain ⟨b, W, hb, hW⟩ := lowest_one n (Y / 3) hZ' hQZ hZ0
        have hYw : Y = 3 ^ 0 * (1 + 3 ^ (b + 1) * W) := by
          have hY1 : Y = 1 + 3 * (Y / 3) := by omega
          have hp1 : 3 ^ (b + 1) = 3 * 3 ^ b := Nat.pow_succ' (m := 3) (n := b)
          rw [hY1, hb, ← Nat.mul_assoc, ← hp1]
          simp
        rw [hYw] at hQ
        have h := square_digit_two 0 (b + 1) W hQ hW
        rw [← hYw] at h
        exact (hQQ _ h).elim

/-- **C01 Theorem S (integer form).** A quiet integer whose square is quiet is `0` or a power of `3`. -/
theorem main : ∀ Y : Nat, Quiet Y → Quiet (Y * Y) → Y = 0 ∨ ∃ a : Nat, Y = 3 ^ a := by
  intro Y hQ hQQ
  exact main_aux (Y + 1) Y (by
    calc Y < 3 ^ Y := lt_three_pow_self Y
      _ ≤ 3 ^ (Y + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) hQ hQQ

/-- The powers of `3` are quiet. -/
theorem quiet_three_pow : ∀ a : Nat, Quiet (3 ^ a) := by
  intro a
  induction a with
  | zero =>
    intro q
    cases q with
    | zero => unfold d; decide
    | succ q =>
      unfold d
      rw [Nat.pow_zero]
      have h2 : 3 ^ (q + 1) = 3 ^ q * 3 := Nat.pow_succ 3 q
      have h3 : 1 < 3 ^ q * 3 := by
        have h1 : 1 ≤ 3 ^ q := one_le_three_pow q
        omega
      rw [h2, Nat.div_eq_of_lt h3]
      decide
  | succ a ih =>
    intro q
    cases q with
    | zero =>
      rw [digit_zero, Nat.pow_succ, Nat.mul_mod_left]
      decide
    | succ q =>
      rw [digit_succ, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
      exact ih q

/-- The square of a power of `3` is quiet. -/
theorem quiet_three_pow_sq (a : Nat) : Quiet (3 ^ a * 3 ^ a) := by
  rw [← Nat.pow_add]
  exact quiet_three_pow (a + a)

/-- **C01 Theorem S (iff form).** For a quiet integer `Y`: `Y * Y` is quiet iff `Y = 0` or `Y = 3 ^ a`. -/
theorem main_iff (Y : Nat) (hQ : Quiet Y) : Quiet (Y * Y) ↔ (Y = 0 ∨ ∃ a : Nat, Y = 3 ^ a) := by
  constructor
  · exact main Y hQ
  · intro h
    rcases h with rfl | ⟨a, rfl⟩
    · show Quiet (0 * 0)
      rw [Nat.zero_mul]
      exact quiet_zero
    · exact quiet_three_pow_sq a

/-- The digits of `3 ^ a`: a single `1` in column `a`, zeros elsewhere. -/
theorem digits_three_pow (a : Nat) : ∀ q, d q (3 ^ a) = if q = a then 1 else 0 := by
  induction a with
  | zero =>
    intro q
    cases q with
    | zero => unfold d; decide
    | succ q =>
      unfold d
      rw [Nat.pow_zero, if_neg (by omega)]
      have h2 : 3 ^ (q + 1) = 3 ^ q * 3 := Nat.pow_succ 3 q
      have h3 : 1 < 3 ^ q * 3 := by
        have h1 : 1 ≤ 3 ^ q := one_le_three_pow q
        omega
      rw [h2, Nat.div_eq_of_lt h3]
  | succ a ih =>
    intro q
    cases q with
    | zero =>
      rw [digit_zero, Nat.pow_succ, Nat.mul_mod_left, if_neg (by omega)]
    | succ q =>
      rw [digit_succ, Nat.pow_succ, Nat.mul_div_cancel _ (by decide), ih q]
      simp only [Nat.add_right_cancel_iff]

/-- **Contrapositive of Theorem S (digit form).** A quiet integer with two `1`-digits (in distinct
columns `p < q`) has a loud square. -/
theorem square_loud_of_two_ones (Y : Nat) (hQ : Quiet Y) (p q : Nat) (hpq : p < q) (hp : d p Y = 1)
    (hq : d q Y = 1) : ¬ Quiet (Y * Y) := by
  intro hQQ
  rcases main Y hQ hQQ with h0 | ⟨a, ha⟩
  · rw [h0, digits_zero] at hp
    omega
  · rw [ha, digits_three_pow] at hp hq
    split at hp
    · rename_i hpa
      split at hq
      · rename_i hqa
        omega
      · omega
    · omega

/-- `4 ^ K` is never a power of `3` for `K ≥ 1`: it is `≡ 1 (mod 3)`, while `3 ^ a ≡ 0 (mod 3)`
unless `a = 0`, and `4 ^ K ≥ 4 > 1`. -/
theorem four_pow_ne_three_pow (K a : Nat) (hK : 1 ≤ K) : 4 ^ K ≠ 3 ^ a := by
  intro h
  by_cases ha : a = 0
  · rw [ha, Nat.pow_zero] at h
    have h4 : 4 ≤ 4 ^ K := Nat.pow_le_pow_right (n := 4) (by decide) hK
    omega
  · obtain ⟨a', ha'⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [ha', Nat.pow_succ] at h
    have hm : 4 ^ K % 3 = 1 := by
      rw [Nat.pow_mod]
      simp
    rw [h, Nat.mul_mod_left] at hm
    omega

/-- **C01's corollary for powers of 4.** If `4 ^ K` is quiet and `K ≥ 1`, then `4 ^ K * 4 ^ K` is loud. -/
theorem loud_square_four_pow (K : Nat) (hK : 1 ≤ K) (hQ : Quiet (4 ^ K)) :
    ¬ Quiet (4 ^ K * 4 ^ K) := by
  intro hQQ
  rcases main (4 ^ K) hQ hQQ with h0 | ⟨a, ha⟩
  · exact absurd h0 (by
      have hpos : 0 < 4 ^ K := (Nat.pow_pos_iff).2 (Or.inl (by decide))
      omega)
  · exact four_pow_ne_three_pow K a hK ha

/-- The same statement for `4 ^ (K + K)`. -/
theorem loud_square_four_pow' (K : Nat) (hK : 1 ≤ K) (hQ : Quiet (4 ^ K)) :
    ¬ Quiet (4 ^ (K + K)) := by
  have e : 4 ^ (K + K) = 4 ^ K * 4 ^ K := Nat.pow_add 4 K K
  rw [e]
  exact loud_square_four_pow K hK hQ

/-- To check quietness of a number below `3 ^ n` it suffices to check the columns below `n`. -/
theorem quiet_of_below (n x : Nat) (hx : x < 3 ^ n) (h : ∀ q, q < n → d q x ≠ 2) : Quiet x := by
  intro q
  by_cases hq : q < n
  · exact h q hq
  · exact digits_ge_quiet n x hx q (by omega)

/-! ### Sanity checks on closed numerals -/

/-- Closed-numeral helper: `x < 27` with the three low digits in `{0, 1}` is quiet. -/
theorem quiet_below_three (x : Nat) (hx : x < 27) (h0 : d 0 x ≠ 2) (h1 : d 1 x ≠ 2) (h2 : d 2 x ≠ 2) :
    Quiet x := by
  refine quiet_of_below 3 x ?_ ?_
  · have h9 : (3 : Nat) ^ 2 = 9 := rfl
    omega
  · intro q hq
    have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2

/-- `4 = 11_3` is quiet with two `1`-digits at `0` and `1`; `4 * 4 = 16 = 121_3` has digit `2` in column `0 + 1`. -/
example : Quiet 4 ∧ d 1 (4 * 4) = 2 := ⟨quiet_below_three 4 (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- `12 = 110_3` is quiet with `1`-digits at `1` and `2`; `144 = 12100_3` has digit `2` in column `1 + 2`. -/
example : Quiet 12 ∧ d 3 (12 * 12) = 2 := ⟨quiet_below_three 12 (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- `13 = 111_3` is quiet; `169 = 20021_3` has digit `2` in column `0 + 1`. -/
example : Quiet 13 ∧ d 1 (13 * 13) = 2 := ⟨quiet_below_three 13 (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- `9 = 100_3` and `81 = 10000_3` are quiet: a single `1`-digit gives a quiet square. -/
example : Quiet 9 ∧ Quiet (9 * 9) := by
  refine ⟨quiet_below_three 9 (by decide) (by decide) (by decide) (by decide), ?_⟩
  refine quiet_of_below 5 (9 * 9) (by decide) ?_
  intro q hq
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The key lemma instantiates: `12 = 3 ^ 1 * (1 + 3 ^ 1 * 1)`, digit `2` at `2 * 1 + 1 = 3`. -/
example : d (2 * 1 + 1) ((3 ^ 1 * (1 + 3 ^ 1 * 1)) * (3 ^ 1 * (1 + 3 ^ 1 * 1))) = 2 :=
  square_digit_two 1 1 1 (quiet_below_three 12 (by decide) (by decide) (by decide) (by decide)) (by decide)
