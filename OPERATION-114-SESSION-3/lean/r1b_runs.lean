import spine

/-
r1b_runs.lean — SELECTOR ROUND r1b — THE DIGIT LAWS OF MULTIPLICATION AND DIVISION BY 4 ON QUIET
NUMBERS (BRIDGE B OF THE BYPASS PLAN: REVERSE TRANSPORT)

Lean 4.33.0-rc2 core only (imports `spine`). Every statement is universal; the only hypotheses are the
mathematical ones of the statement. No placeholders, no new axioms, no kernel-bypass tactics, no options.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed ternary digit.
`quiet x` : no ternary digit of x equals 2 (all digits lie in {0, 1}).

Contents.
  1. Multiplication law. For quiet y the number 4 * y = y + 3 * y is added without carries:
     d 0 (4 y) = d 0 y and d (i + 1) (4 y) = d (i + 1) y + d i y.  Hence 4 y is quiet exactly when y has
     no two adjacent digits 1.  First application: 4 ^ 5 is loud, read off from the digits of 4 ^ 4.
  2. Division law, alternating form. `alt x k` is the alternating state of the digits of x
     (alt x 0 = 0, alt x (k + 1) = d k x - alt x k).  For x = 4 y: y is quiet iff every state is 0 or 1.
     The states are the digits of y (alt x (k + 1) = d k y) when y is quiet, and the first state
     outside {0, 1} forces a digit 2 in y, in the column of the last state inside {0, 1}.

Every statement was checked with an exact Python script before it was proved (see the comments).
-/

/-- All ternary digits of x lie in {0, 1}. -/
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

/-! ### 0. Small digit lemmas -/

/-- Every digit is below 3. -/
theorem digit_lt (p x : Nat) : d p x < 3 := by
  unfold d
  exact Nat.mod_lt _ (by decide)

/-- Column 0 is the residue modulo 3. -/
theorem digit_zero (x : Nat) : d 0 x = x % 3 := by
  unfold d
  rw [Nat.pow_zero, Nat.div_one]

/-- Residue decomposition: x % 3 ^ (i + 1) = 3 ^ i * d i x + x % 3 ^ i. -/
theorem mod_split (x i : Nat) : x % 3 ^ (i + 1) = 3 ^ i * d i x + x % 3 ^ i := by
  have hp : 3 ^ (i + 1) = 3 ^ i * 3 := Nat.pow_succ 3 i
  have hdm2 : 3 * (x / 3 ^ i / 3) + x / 3 ^ i % 3 = x / 3 ^ i := Nat.div_add_mod _ 3
  rw [Nat.div_div_eq_div_mul, ← hp] at hdm2
  have hdm : 3 ^ i * (x / 3 ^ i) + x % 3 ^ i = x := Nat.div_add_mod x (3 ^ i)
  rw [← hdm2] at hdm
  have hd : x / 3 ^ i % 3 = d i x := rfl
  rw [hd] at hdm
  have hsplit : x = 3 ^ (i + 1) * (x / 3 ^ (i + 1)) + (3 ^ i * d i x + x % 3 ^ i) :=
    calc x = 3 ^ i * (3 * (x / 3 ^ (i + 1)) + d i x) + x % 3 ^ i := hdm.symm
      _ = 3 ^ (i + 1) * (x / 3 ^ (i + 1)) + (3 ^ i * d i x + x % 3 ^ i) := by rw [hp]; nring
  have hlt : 3 ^ i * d i x + x % 3 ^ i < 3 ^ (i + 1) := by
    have hmul : 3 ^ i * d i x ≤ 3 ^ i * 2 := Nat.mul_le_mul_left _ (show d i x ≤ 2 by omega)
    have hr : x % 3 ^ i < 3 ^ i := Nat.mod_lt _ (three_pow_pos i)
    rw [hp]
    omega
  calc x % 3 ^ (i + 1)
      = (3 ^ (i + 1) * (x / 3 ^ (i + 1)) + (3 ^ i * d i x + x % 3 ^ i)) % 3 ^ (i + 1) := by rw [← hsplit]
    _ = (3 ^ i * d i x + x % 3 ^ i) % 3 ^ (i + 1) := Nat.add_mul_mod_self_left _ _ _
    _ = 3 ^ i * d i x + x % 3 ^ i := Nat.mod_eq_of_lt hlt

/-- The quiet bound: the residue of a quiet number below column i is at most (3 ^ i - 1) / 2. -/
theorem quiet_mod_bound : ∀ (i x : Nat), quiet x → 2 * (x % 3 ^ i) + 1 ≤ 3 ^ i := by
  intro i
  induction i with
  | zero =>
    intro x _
    rw [Nat.pow_zero, Nat.mod_one]
    omega
  | succ i ih =>
    intro x hq
    have h := ih x hq
    have hd : d i x ≤ 1 := by
      have hne := hq i
      have hlt := digit_lt i x
      omega
    have hmul : 3 ^ i * d i x ≤ 3 ^ i * 1 := Nat.mul_le_mul_left _ hd
    have hp : 3 ^ (i + 1) = 3 ^ i * 3 := Nat.pow_succ 3 i
    rw [mod_split x i, hp]
    omega

/-! ### 1. The multiplication law -/

/-- Column 0: 4 * y = y + 3 * y has no carry into column 0. -/
theorem digit_mul_four_zero (y : Nat) : d 0 (4 * y) = d 0 y := by
  rw [digit_zero, digit_zero, show 4 * y = y + 3 * y by omega, Nat.add_mul_mod_self_left]

/-- THE MULTIPLICATION LAW. For quiet y the number 4 * y = y + 3 * y has no carries:
the digit of 4 * y in column i + 1 is the sum of the digits of y in columns i and i + 1. -/
theorem digit_mul_four (y : Nat) (hy : quiet y) (i : Nat) :
    d (i + 1) (4 * y) = d (i + 1) y + d i y := by
  have hb1 : 2 * (y % 3 ^ (i + 1)) + 1 ≤ 3 ^ (i + 1) := quiet_mod_bound (i + 1) y hy
  have hb0 : 2 * (y % 3 ^ i) + 1 ≤ 3 ^ i := quiet_mod_bound i y hy
  have hd1 : d (i + 1) y ≤ 1 := by
    have hne := hy (i + 1)
    have hlt := digit_lt (i + 1) y
    omega
  have hd0 : d i y ≤ 1 := by
    have hne := hy i
    have hlt := digit_lt i y
    omega
  have hp2 : 3 ^ (i + 2) = 3 ^ (i + 1) * 3 := Nat.pow_succ 3 (i + 1)
  have hp1 : 3 ^ (i + 1) = 3 ^ i * 3 := Nat.pow_succ 3 i
  -- (1) 4 * (y / 3 ^ (i + 1)) ≡ d (i + 1) y (mod 3)
  have hq : 4 * (y / 3 ^ (i + 1)) % 3 = d (i + 1) y := by
    show 4 * (y / 3 ^ (i + 1)) % 3 = y / 3 ^ (i + 1) % 3
    rw [Nat.mul_mod]
    simp
  -- (2) the residue of 4 * y below column i + 2, without reduction
  have hY1 : 4 * (y % 3 ^ (i + 1)) < 3 ^ (i + 2) := by
    rw [hp2]
    omega
  have hmod : 3 ^ (i + 1) * (4 * (y / 3 ^ (i + 1))) % 3 ^ (i + 2) = 3 ^ (i + 1) * d (i + 1) y := by
    rw [hp2, Nat.mul_mod_mul_left, hq]
  have hlt : 4 * (y % 3 ^ (i + 1)) + 3 ^ (i + 1) * d (i + 1) y < 3 ^ (i + 2) := by
    have hmul : 3 ^ (i + 1) * d (i + 1) y ≤ 3 ^ (i + 1) * 1 := Nat.mul_le_mul_left _ hd1
    rw [hp2]
    omega
  have h1 : 4 * y % 3 ^ (i + 2) = 4 * (y % 3 ^ (i + 1)) + 3 ^ (i + 1) * d (i + 1) y := by
    have hdm : 3 ^ (i + 1) * (y / 3 ^ (i + 1)) + y % 3 ^ (i + 1) = y := Nat.div_add_mod y _
    have hA : 4 * y = 4 * (y % 3 ^ (i + 1)) + 3 ^ (i + 1) * (4 * (y / 3 ^ (i + 1))) := by
      calc 4 * y = 4 * (3 ^ (i + 1) * (y / 3 ^ (i + 1)) + y % 3 ^ (i + 1)) := by rw [hdm]
        _ = 4 * (y % 3 ^ (i + 1)) + 3 ^ (i + 1) * (4 * (y / 3 ^ (i + 1))) := by nring
    calc 4 * y % 3 ^ (i + 2)
        = (4 * (y % 3 ^ (i + 1)) + 3 ^ (i + 1) * (4 * (y / 3 ^ (i + 1)))) % 3 ^ (i + 2) := by rw [hA]
      _ = (4 * (y % 3 ^ (i + 1)) % 3 ^ (i + 2)
            + 3 ^ (i + 1) * (4 * (y / 3 ^ (i + 1))) % 3 ^ (i + 2)) % 3 ^ (i + 2) := Nat.add_mod _ _ _
      _ = (4 * (y % 3 ^ (i + 1)) + 3 ^ (i + 1) * d (i + 1) y) % 3 ^ (i + 2) := by
          rw [hmod, Nat.mod_eq_of_lt hY1]
      _ = 4 * (y % 3 ^ (i + 1)) + 3 ^ (i + 1) * d (i + 1) y := Nat.mod_eq_of_lt hlt
  -- (3) divide by 3 ^ (i + 1)
  have h2 : (4 * y % 3 ^ (i + 2)) / 3 ^ (i + 1) = 4 * (y % 3 ^ (i + 1)) / 3 ^ (i + 1) + d (i + 1) y := by
    rw [h1, Nat.add_mul_div_left _ _ (three_pow_pos (i + 1))]
  -- (4) the low block: 4 * (y % 3 ^ (i + 1)) / 3 ^ (i + 1) = d i y
  have hs : y % 3 ^ (i + 1) = 3 ^ i * d i y + y % 3 ^ i := mod_split y i
  have hd01 : d i y = 0 ∨ d i y = 1 := by omega
  have hlo : d i y * 3 ^ (i + 1) ≤ 4 * (y % 3 ^ (i + 1)) := by
    rcases hd01 with hd0' | hd0'
    · rw [hs, hd0', hp1]; omega
    · rw [hs, hd0', hp1]; omega
  have hhi : 4 * (y % 3 ^ (i + 1)) < (d i y + 1) * 3 ^ (i + 1) := by
    rcases hd01 with hd0' | hd0'
    · rw [hs, hd0', hp1]; omega
    · rw [hs, hd0', hp1]; omega
  have h3 : 4 * (y % 3 ^ (i + 1)) / 3 ^ (i + 1) = d i y := Nat.div_eq_of_lt_le hlo hhi
  -- (5) read the digit
  have h4 : d (i + 1) (4 * y) = (4 * y % 3 ^ (i + 2)) / 3 ^ (i + 1) := by
    unfold d
    rw [hp2, ← Nat.mod_mul_right_div_self]
  rw [h4, h2, h3]
  omega

/-- Every digit of 4 * y is at most 2: column 0 carries the digit of y, column i + 1 a sum of two
digits that are not both 1. -/
theorem digit_mul_four_le (y : Nat) (hy : quiet y) (i : Nat) : d i (4 * y) ≤ 2 := by
  cases i with
  | zero =>
    rw [digit_mul_four_zero]
    have hne := hy 0
    have hlt := digit_lt 0 y
    omega
  | succ i =>
    rw [digit_mul_four y hy i]
    have hne0 := hy i
    have hne1 := hy (i + 1)
    have hlt0 := digit_lt i y
    have hlt1 := digit_lt (i + 1) y
    omega

/-- For quiet y the number 4 * y is quiet exactly when y has no two adjacent digits 1. -/
theorem quiet_mul_four_iff (y : Nat) (hy : quiet y) :
    quiet (4 * y) ↔ ∀ i, ¬ (d i y = 1 ∧ d (i + 1) y = 1) := by
  constructor
  · intro h i hi
    obtain ⟨ha, hb⟩ := hi
    have h1 := h (i + 1)
    rw [digit_mul_four y hy i, ha, hb] at h1
    omega
  · intro h p
    cases p with
    | zero =>
      rw [digit_mul_four_zero]
      exact hy 0
    | succ i =>
      rw [digit_mul_four y hy i]
      have hne0 := hy i
      have hne1 := hy (i + 1)
      have hlt0 := digit_lt i y
      have hlt1 := digit_lt (i + 1) y
      have hn := h i
      by_cases h1 : d i y = 1
      · have h2 : d (i + 1) y ≠ 1 := fun hc => hn ⟨h1, hc⟩
        omega
      · omega

/-- 4 ^ 4 = 100111₃ is quiet (digits in columns 0..5 by kernel evaluation, columns ≥ 6 vanish). -/
theorem quiet_four_four : quiet (4 ^ 4) := by
  intro p
  by_cases h : p < 6
  · have h6 : ∀ q, q < 6 → d q (4 ^ 4) ≠ 2 := by decide
    exact h6 p h
  · have hlt : 4 ^ 4 < 3 ^ 6 := by decide
    have h3 : 3 ^ 6 ≤ 3 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    have hz : d p (4 ^ 4) = 0 := by
      unfold d
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt h3), Nat.zero_mod]
    rw [hz]
    omega

/-- FIRST APPLICATION: 4 ^ 5 is loud. The digits of 4 ^ 4 from column 0 are 1, 1, 1, 0, 0, 1, so the
multiplication law gives d 1 (4 * 4 ^ 4) = d 1 (4 ^ 4) + d 0 (4 ^ 4) = 1 + 1 = 2. -/
theorem loud_five : ¬ quiet (4 ^ 5) := by
  intro h
  have hq : quiet (4 ^ 4) := quiet_four_four
  have hp : 4 ^ 5 = 4 * 4 ^ 4 := (Nat.pow_succ 4 4).trans (Nat.mul_comm (4 ^ 4) 4)
  have h1 : d 1 (4 ^ 5) = d 1 (4 ^ 4) + d 0 (4 ^ 4) := by
    rw [hp]
    exact digit_mul_four (4 ^ 4) hq 0
  have hd0 : d 0 (4 ^ 4) = 1 := by
    rw [digit_zero, pow4_mod_three]
  have hd1 : d 1 (4 ^ 4) = 1 := by decide
  have h2 := h 1
  rw [h1, hd1, hd0] at h2
  omega

/-! ### 2. The alternating states -/

/-- The alternating state of the digits of x: alt x 0 = 0 and alt x (k + 1) = d k x - alt x k. -/
def alt (x : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => (d k x : Int) - alt x k

/-- The number whose digits in columns 0..n-1 are the states alt x 1, ..., alt x n:
B x n = Σ_{k < n} alt x (k + 1) · 3 ^ k. -/
def B (x : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => B x n + alt x (n + 1) * (3 ^ n : Int)

theorem B_succ (x n : Nat) : B x (n + 1) = B x n + alt x (n + 1) * (3 ^ n : Int) := rfl

/-- The states satisfy the alternating recurrence alt x (k + 1) + alt x k = d k x. -/
theorem alt_rec (x k : Nat) : alt x (k + 1) + alt x k = (d k x : Int) := by
  simp only [alt]
  omega

/-! ### Casting helpers -/

theorem three_pow_cast (n : Nat) : ((3 ^ (n + 1) : Nat) : Int) = (3 ^ n : Int) * 3 := by
  simp only [Nat.pow_succ, Int.natCast_mul, Int.natCast_ofNat]

theorem three_pow_pos_int (n : Nat) : 0 < (3 ^ n : Int) := Int.ofNat_lt.mpr (three_pow_pos n)

/-- The residue decomposition in ℤ. -/
theorem mod_split_int (x n : Nat) :
    (x % 3 ^ (n + 1) : Int) = (3 ^ n : Int) * (d n x : Int) + (x % 3 ^ n : Int) := by
  simp only [mod_split, Int.natCast_add, Int.natCast_mul]

theorem mul_pow_succ (n : Nat) (z : Int) :
    z * ((3 ^ (n + 1) : Nat) : Int) = 3 * (z * (3 ^ n : Int)) := by
  rw [three_pow_cast n, Int.mul_comm (3 ^ n : Int) 3, Int.mul_left_comm z 3 (3 ^ n : Int)]

theorem pow_succ_mul (n : Nat) (z : Int) :
    ((3 ^ (n + 1) : Nat) : Int) * z = 3 * ((3 ^ n : Int) * z) := by
  rw [three_pow_cast n, Int.mul_assoc, Int.mul_left_comm ((3 ^ n : Int)) 3 z]

/-- Division after division: if 4 · u = 3 ^ n · v in ℤ, then u = 3 ^ n · w with 4 · w = v. -/
theorem int_cancel_four : ∀ (n : Nat) (u v : Int), 4 * u = (3 ^ n : Int) * v →
    ∃ w, u = (3 ^ n : Int) * w ∧ 4 * w = v := by
  intro n
  induction n with
  | zero =>
    intro u v h
    refine ⟨u, ?_, ?_⟩
    · simp
    · simp at h
      exact h
  | succ n ih =>
    intro u v h
    have hp : ((3 ^ (n + 1) : Nat) : Int) = (3 ^ n : Int) * 3 := three_pow_cast n
    rw [hp] at h
    obtain ⟨w, hw1, hw2⟩ := ih u (3 * v) (by rw [← Int.mul_assoc]; exact h)
    obtain ⟨w', hw'⟩ : ∃ w', 3 * w' = w := ⟨w / 3, by omega⟩
    refine ⟨w', ?_, ?_⟩
    · rw [hw1, ← hw', hp, Int.mul_assoc]
    · rw [← hw'] at hw2
      omega

/-- KEY CONGRUENCE. 4 · B x n = (x % 3 ^ n) + alt x n · 3 ^ n in ℤ. -/
theorem four_B (x : Nat) : ∀ n, 4 * B x n = (x % 3 ^ n : Int) + alt x n * (3 ^ n : Int) := by
  intro n
  induction n with
  | zero => simp [B, alt, Nat.mod_one]
  | succ n ih =>
    have hrec := alt_rec x n
    have hsplit := mod_split_int x n
    have hsplit' : (x % 3 ^ (n + 1) : Int) = (d n x : Int) * (3 ^ n : Int) + (x % 3 ^ n : Int) := by
      rw [hsplit, Int.mul_comm (3 ^ n : Int) (d n x : Int)]
    have hrec' : alt x (n + 1) * (3 ^ n : Int) + alt x n * (3 ^ n : Int)
        = (d n x : Int) * (3 ^ n : Int) := by
      rw [← Int.add_mul, hrec]
    have h2 := mul_pow_succ n (alt x (n + 1))
    rw [B_succ x n]
    have h1 : 4 * (B x n + alt x (n + 1) * (3 ^ n : Int))
        = 4 * B x n + 4 * (alt x (n + 1) * (3 ^ n : Int)) := by
      rw [Int.mul_add]
    rw [hsplit', h2, h1, ih]
    omega

/-! ### Audit: axioms of every theorem in this file -/
#print axioms digit_lt
#print axioms digit_zero
#print axioms mod_split
#print axioms quiet_mod_bound
#print axioms digit_mul_four_zero
#print axioms digit_mul_four
#print axioms digit_mul_four_le
#print axioms quiet_mul_four_iff
#print axioms quiet_four_four
#print axioms loud_five
#print axioms alt_rec
#print axioms three_pow_cast
#print axioms three_pow_pos_int
#print axioms mod_split_int
#print axioms mul_pow_succ
#print axioms pow_succ_mul
#print axioms int_cancel_four
#print axioms four_B
