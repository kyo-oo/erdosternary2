import spine

namespace R1B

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
    _ = ((3 ^ i * d i x + x % 3 ^ i) + 3 ^ (i + 1) * (x / 3 ^ (i + 1))) % 3 ^ (i + 1) := by
        rw [Nat.add_comm]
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
  | n + 1 => B x n + alt x (n + 1) * ((3 ^ n : Nat) : Int)

theorem B_succ (x n : Nat) : B x (n + 1) = B x n + alt x (n + 1) * ((3 ^ n : Nat) : Int) := rfl

/-- The states satisfy the alternating recurrence alt x (k + 1) + alt x k = d k x. -/
theorem alt_rec (x k : Nat) : alt x (k + 1) + alt x k = (d k x : Int) := by
  simp only [alt]
  omega

/-! ### Casting helpers -/

theorem three_pow_cast (n : Nat) : ((3 ^ (n + 1) : Nat) : Int) = ((3 ^ n : Nat) : Int) * 3 := by
  simp only [Nat.pow_succ, Int.natCast_mul, Int.cast_ofNat_Int]

theorem three_pow_pos_int (n : Nat) : 0 < ((3 ^ n : Nat) : Int) := Int.ofNat_lt.mpr (three_pow_pos n)

/-- The residue decomposition in ℤ. -/
theorem mod_split_int (x n : Nat) :
    ((x % 3 ^ (n + 1) : Nat) : Int) = ((3 ^ n : Nat) : Int) * (d n x : Int) + ((x % 3 ^ n : Nat) : Int) := by
  simp only [mod_split, Int.natCast_add, Int.natCast_mul]

theorem mul_pow_succ (n : Nat) (z : Int) :
    z * ((3 ^ (n + 1) : Nat) : Int) = 3 * (z * ((3 ^ n : Nat) : Int)) := by
  rw [three_pow_cast n, Int.mul_comm ((3 ^ n : Nat) : Int) 3, Int.mul_left_comm z 3 ((3 ^ n : Nat) : Int)]

theorem pow_succ_mul (n : Nat) (z : Int) :
    ((3 ^ (n + 1) : Nat) : Int) * z = 3 * (((3 ^ n : Nat) : Int) * z) := by
  rw [three_pow_cast n, Int.mul_assoc, Int.mul_left_comm (((3 ^ n : Nat) : Int)) 3 z]

/-- Division after division: if 4 · u = 3 ^ n · v in ℤ, then u = 3 ^ n · w with 4 · w = v. -/
theorem int_cancel_four : ∀ (n : Nat) (u v : Int), 4 * u = ((3 ^ n : Nat) : Int) * v →
    ∃ w, u = ((3 ^ n : Nat) : Int) * w ∧ 4 * w = v := by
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
    have hp : ((3 ^ (n + 1) : Nat) : Int) = ((3 ^ n : Nat) : Int) * 3 := three_pow_cast n
    rw [hp] at h
    obtain ⟨w, hw1, hw2⟩ := ih u (3 * v) (by rw [← Int.mul_assoc]; exact h)
    obtain ⟨w', hw'⟩ : ∃ w', 3 * w' = w := ⟨w / 3, by omega⟩
    refine ⟨w', ?_, ?_⟩
    · rw [hw1, ← hw', hp, Int.mul_assoc]
    · rw [← hw'] at hw2
      omega

/-- KEY CONGRUENCE. 4 · B x n = (x % 3 ^ n) + alt x n · 3 ^ n in ℤ. -/
theorem four_B (x : Nat) : ∀ n, 4 * B x n = ((x % 3 ^ n : Nat) : Int) + alt x n * ((3 ^ n : Nat) : Int) := by
  intro n
  induction n with
  | zero => simp [B, alt, Nat.mod_one]
  | succ n ih =>
    have hrec := alt_rec x n
    have hsplit := mod_split_int x n
    have hsplit' : ((x % 3 ^ (n + 1) : Nat) : Int) = (d n x : Int) * ((3 ^ n : Nat) : Int) + ((x % 3 ^ n : Nat) : Int) := by
      rw [hsplit, Int.mul_comm ((3 ^ n : Nat) : Int) (d n x : Int)]
    have hrec' : alt x (n + 1) * ((3 ^ n : Nat) : Int) + alt x n * ((3 ^ n : Nat) : Int)
        = (d n x : Int) * ((3 ^ n : Nat) : Int) := by
      rw [← Int.add_mul, hrec]
    have h2 := mul_pow_succ n (alt x (n + 1))
    rw [B_succ x n]
    have h1 : 4 * (B x n + alt x (n + 1) * ((3 ^ n : Nat) : Int))
        = 4 * B x n + 4 * (alt x (n + 1) * ((3 ^ n : Nat) : Int)) := by
      rw [Int.mul_add]
    rw [hsplit', h2, h1, ih]
    omega

/-! ### The division law -/

/-- MASTER DECOMPOSITION. x = 4 · B x n + 3 ^ n · (alt x (n + 1) + 3 · (x / 3 ^ (n + 1))) in ℤ:
x is the number with digits alt x 1, ..., alt x n (shifted by the factor 4) above column n. -/
theorem master (x n : Nat) :
    (x : Int) = 4 * B x n + ((3 ^ n : Nat) : Int) * (alt x (n + 1) + 3 * ((x / 3 ^ (n + 1) : Nat) : Int)) := by
  have h := four_B x (n + 1)
  have hcast : ((3 ^ (n + 1) * (x / 3 ^ (n + 1)) + x % 3 ^ (n + 1) : Nat) : Int) = (x : Int) :=
    congrArg (fun z : Nat => (z : Int)) (Nat.div_add_mod x (3 ^ (n + 1)))
  rw [Int.natCast_add, Int.natCast_mul] at hcast
  have hmod : ((x % 3 ^ (n + 1) : Nat) : Int)
      = (x : Int) - ((3 ^ (n + 1) : Nat) : Int) * ((x / 3 ^ (n + 1) : Nat) : Int) := by
    omega
  rw [B_succ x n, mul_pow_succ n (alt x (n + 1)), hmod, pow_succ_mul n _] at h
  have hdist : ((3 ^ n : Nat) : Int) * (alt x (n + 1) + 3 * ((x / 3 ^ (n + 1) : Nat) : Int))
      = alt x (n + 1) * ((3 ^ n : Nat) : Int) + 3 * (((3 ^ n : Nat) : Int) * ((x / 3 ^ (n + 1) : Nat) : Int)) := by
    rw [Int.mul_add, Int.mul_comm (((3 ^ n : Nat) : Int)) (alt x (n + 1)), Int.mul_left_comm (((3 ^ n : Nat) : Int)) 3 _]
  rw [hdist]
  omega

/-- For x = 4 · y: y = B x n + 3 ^ n · w with 4 · w = alt x (n + 1) + 3 · (x / 3 ^ (n + 1)). -/
theorem y_decomp (x y n : Nat) (hx : x = 4 * y) :
    ∃ w, (y : Int) = B x n + ((3 ^ n : Nat) : Int) * w
      ∧ 4 * w = alt x (n + 1) + 3 * ((x / 3 ^ (n + 1) : Nat) : Int) := by
  have hm := master x n
  have hxInt : (x : Int) = ((4 * y : Nat) : Int) := congrArg (fun z : Nat => (z : Int)) hx
  have h : 4 * ((y : Int) - B x n)
      = ((3 ^ n : Nat) : Int) * (alt x (n + 1) + 3 * ((x / 3 ^ (n + 1) : Nat) : Int)) := by
    omega
  obtain ⟨w, hw1, hw2⟩ := int_cancel_four n _ _ h
  exact ⟨w, by omega, hw2⟩

/-- Under the good hypothesis the digit sum B x n lies in [0, 3 ^ n). -/
theorem B_bound (x : Nat) : ∀ n, (∀ j, j ≤ n → alt x j = 0 ∨ alt x j = 1) →
    0 ≤ B x n ∧ B x n < ((3 ^ n : Nat) : Int) := by
  intro n
  induction n with
  | zero => intro _; simp [B]
  | succ n ih =>
    intro h
    obtain ⟨h0, h1⟩ := ih (fun j hj => h j (show j ≤ n + 1 by omega))
    have ha := h (n + 1) (show n + 1 ≤ n + 1 by omega)
    have hmul : alt x (n + 1) * ((3 ^ n : Nat) : Int) = 0 ∨ alt x (n + 1) * ((3 ^ n : Nat) : Int) = ((3 ^ n : Nat) : Int) := by
      rcases ha with hz | ho
      · left; rw [hz]; simp
      · right; rw [ho]; exact Int.one_mul _
    have hpos : 0 < ((3 ^ n : Nat) : Int) := three_pow_pos_int n
    rw [B_succ x n, three_pow_cast n]
    constructor <;> omega

/-- THE DIGIT OF y BELOW A GOOD BLOCK. If the states alt x 0, ..., alt x n are 0 or 1, then
y = B x n + 3 ^ n · W (W ≥ 0), the digit of y in column n is W % 3, and 4 · W is the state
alt x (n + 1) above 3 · (x / 3 ^ (n + 1)). -/
theorem state_residue (x y n : Nat) (hx : x = 4 * y) (h : ∀ j ≤ n, alt x j = 0 ∨ alt x j = 1) :
    ∃ W : Nat, (y : Int) = B x n + ((3 ^ n : Nat) : Int) * W ∧ d n y = W % 3
      ∧ 4 * (W : Int) = alt x (n + 1) + 3 * ((x / 3 ^ (n + 1) : Nat) : Int) := by
  obtain ⟨w, hw1, hw2⟩ := y_decomp x y n hx
  have hrec := alt_rec x n
  have hn := h n (Nat.le_refl n)
  have hdlt := digit_lt n x
  have hd0 : (0 : Int) ≤ (d n x : Int) := Int.natCast_nonneg _
  have hQ : (0 : Int) ≤ ((x / 3 ^ (n + 1) : Nat) : Int) := Int.natCast_nonneg _
  have hwpos : 0 ≤ w := by omega
  obtain ⟨hB0, hB1⟩ := B_bound x n h
  refine ⟨w.toNat, ?_, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hwpos]
    exact hw1
  · have hE : ((B x n).toNat : Int) = B x n := Int.toNat_of_nonneg hB0
    have hElt : (B x n).toNat < 3 ^ n := (Int.toNat_lt hB0).mpr hB1
    have hnat : y = (B x n).toNat + 3 ^ n * w.toNat := by
      apply Int.ofNat_inj.mp
      rw [hw1, Int.natCast_add, Int.natCast_mul, hE, Int.toNat_of_nonneg hwpos]
    have hdiv : y / 3 ^ n = w.toNat := by
      rw [hnat, Nat.add_mul_div_left _ _ (three_pow_pos n), Nat.div_eq_of_lt hElt, Nat.zero_add]
    show y / 3 ^ n % 3 = w.toNat % 3
    rw [hdiv]
  · rw [Int.toNat_of_nonneg hwpos]
    exact hw2

/-- RESIDUE FORM. Under the good hypothesis the residue of y below column n + 1 is the number with
digits alt x 1, ..., alt x n followed by the digit d n y:
y % 3 ^ (n + 1) = B x n + 3 ^ n · d n y, and B x n lies in [0, 3 ^ n). -/
theorem state_residue_mod (x y n : Nat) (hx : x = 4 * y) (h : ∀ j ≤ n, alt x j = 0 ∨ alt x j = 1) :
    ((y % 3 ^ (n + 1) : Nat) : Int) = B x n + ((3 ^ n : Nat) : Int) * (d n y : Int)
      ∧ 0 ≤ B x n ∧ B x n < ((3 ^ n : Nat) : Int) := by
  obtain ⟨W, hw1, hw2, _⟩ := state_residue x y n hx h
  obtain ⟨hB0, hB1⟩ := B_bound x n h
  have hE : ((B x n).toNat : Int) = B x n := Int.toNat_of_nonneg hB0
  have hElt : (B x n).toNat < 3 ^ n := (Int.toNat_lt hB0).mpr hB1
  have hnat : y = (B x n).toNat + 3 ^ n * W := by
    apply Int.ofNat_inj.mp
    rw [hw1, Int.natCast_add, Int.natCast_mul, hE]
  have hW : W = 3 * (W / 3) + W % 3 := (Nat.div_add_mod W 3).symm
  have hp : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
  have hstep : 3 ^ n * (3 * (W / 3) + W % 3) = 3 ^ n * (W % 3) + 3 ^ (n + 1) * (W / 3) := by
    nringh hp
  have hfull : 3 ^ n * W = 3 ^ n * (W % 3) + 3 ^ (n + 1) * (W / 3) :=
    (congrArg (fun z : Nat => 3 ^ n * z) hW).trans hstep
  have hmul : 3 ^ n * (W % 3) ≤ 3 ^ n * 2 := by
    have hr : W % 3 < 3 := Nat.mod_lt W (by decide)
    exact Nat.mul_le_mul_left _ (by omega)
  have hlt : (B x n).toNat + 3 ^ n * (W % 3) < 3 ^ (n + 1) := by
    rw [hp]; omega
  have hres : y % 3 ^ (n + 1) = (B x n).toNat + 3 ^ n * (W % 3) := by
    calc y % 3 ^ (n + 1)
        = ((B x n).toNat + (3 ^ n * (W % 3) + 3 ^ (n + 1) * (W / 3))) % 3 ^ (n + 1) := by
          rw [hnat, hfull]
      _ = ((B x n).toNat + 3 ^ n * (W % 3) + 3 ^ (n + 1) * (W / 3)) % 3 ^ (n + 1) := by
          rw [Nat.add_assoc]
      _ = ((B x n).toNat + 3 ^ n * (W % 3)) % 3 ^ (n + 1) := Nat.add_mul_mod_self_left _ _ _
      _ = (B x n).toNat + 3 ^ n * (W % 3) := Nat.mod_eq_of_lt hlt
  refine ⟨?_, hB0, hB1⟩
  rw [hres, hw2]
  simp only [Int.natCast_add, Int.natCast_mul, hE]

/-- DOWNWARD TRANSPORT (a). If every alternating state of x = 4 · y is 0 or 1, then y is quiet:
the digits of y are the states alt x 1, alt x 2, .... -/
theorem alt_digits (x y : Nat) (hx : x = 4 * y) (h : ∀ k, alt x k = 0 ∨ alt x k = 1) : quiet y := by
  intro p
  obtain ⟨W, _, hd, hw⟩ := state_residue x y p hx (fun j _ => h j)
  have ha := h (p + 1)
  have hmod : ((W % 3 : Nat) : Int) = ((W : Nat) : Int) % 3 := Int.natCast_emod W 3
  rw [hd]
  omega

/-- FORWARD TRANSPORT. For quiet y the states of 4 · y are the digits of y:
alt (4 · y) (k + 1) = d k y. -/
theorem alt_mul_four (y k : Nat) (hy : quiet y) : alt (4 * y) (k + 1) = (d k y : Int) := by
  induction k with
  | zero =>
    simp only [alt]
    rw [digit_mul_four_zero y, Int.sub_zero]
  | succ k ih =>
    have h1 := alt_rec (4 * y) (k + 1)
    rw [ih, digit_mul_four y hy k] at h1
    omega

/-- The two residues of 4 · W modulo 3 that force W ≡ 2 (mod 3). -/
theorem mod_two_of_four_mul (W Q : Nat) (h : 4 * W = 3 * Q + 2) : W % 3 = 2 := by
  have h4 : 4 * W % 3 = W % 3 := by
    rw [Nat.mul_mod]
    simp
  calc W % 3 = 4 * W % 3 := h4.symm
    _ = (3 * Q + 2) % 3 := by rw [h]
    _ = 2 % 3 := Nat.mul_add_mod_self_left 3 Q 2
    _ = 2 := Nat.mod_eq_of_lt (by decide)

theorem mod_two_of_four_mul_add_one (W Q : Nat) (h : 4 * W + 1 = 3 * Q) : W % 3 = 2 := by
  have hQ : 1 ≤ Q := by omega
  exact mod_two_of_four_mul W (Q - 1) (by omega)

/-- LOUDNESS AT THE FIRST NEGATIVE STATE (b). If the states alt x 0, ..., alt x k are 0 or 1 and the
next state alt x (k + 1) is negative, then column k of y carries the digit 2. -/
theorem alt_neg_loud (x y : Nat) (hx : x = 4 * y) (k : Nat)
    (h : ∀ j ≤ k, alt x j = 0 ∨ alt x j = 1) (h1 : alt x (k + 1) < 0) : d k y = 2 := by
  obtain ⟨W, _, hd, hw⟩ := state_residue x y k hx h
  have hrec := alt_rec x k
  have hk := h k (Nat.le_refl k)
  have hd0 : (0 : Int) ≤ (d k x : Int) := Int.natCast_nonneg _
  have ha : alt x (k + 1) = -1 := by omega
  rw [ha] at hw
  have hnat : 4 * W + 1 = 3 * (x / 3 ^ (k + 1)) := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add, Int.natCast_mul]
    omega
  rw [hd]
  exact mod_two_of_four_mul_add_one W _ hnat

/-- LOUDNESS AT THE FIRST STATE OUTSIDE {0, 1}. If the states alt x 0, ..., alt x k are 0 or 1 and
the next state alt x (k + 1) is neither 0 nor 1, then column k of y carries the digit 2. -/
theorem alt_bad_loud (x y : Nat) (hx : x = 4 * y) (k : Nat)
    (h : ∀ j ≤ k, alt x j = 0 ∨ alt x j = 1) (h0 : alt x (k + 1) ≠ 0) (h1 : alt x (k + 1) ≠ 1) :
    d k y = 2 := by
  obtain ⟨W, _, hd, hw⟩ := state_residue x y k hx h
  have hrec := alt_rec x k
  have hk := h k (Nat.le_refl k)
  have hdlt := digit_lt k x
  have hd0 : (0 : Int) ≤ (d k x : Int) := Int.natCast_nonneg _
  have ha : alt x (k + 1) = -1 ∨ alt x (k + 1) = 2 := by omega
  rcases ha with ha | ha
  · rw [ha] at hw
    have hnat : 4 * W + 1 = 3 * (x / 3 ^ (k + 1)) := by
      apply Int.ofNat_inj.mp
      simp only [Int.natCast_add, Int.natCast_mul]
      omega
    rw [hd]
    exact mod_two_of_four_mul_add_one W _ hnat
  · rw [ha] at hw
    have hnat : 4 * W = 3 * (x / 3 ^ (k + 1)) + 2 := by
      apply Int.ofNat_inj.mp
      simp only [Int.natCast_add, Int.natCast_mul]
      omega
    rw [hd]
    exact mod_two_of_four_mul W _ hnat

/-- THE DIVISION LAW (c). For x = 4 · y: y is quiet exactly when every alternating state of x is 0 or 1. -/
theorem div_four_iff (x y : Nat) (hx : x = 4 * y) : quiet y ↔ ∀ k, alt x k = 0 ∨ alt x k = 1 := by
  subst hx
  constructor
  · intro hq k
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      rw [alt_mul_four y k hq]
      have hne := hq k
      have hlt := digit_lt k y
      omega
  · exact fun h => alt_digits (4 * y) y rfl h

/-! ### 3. A run formulation -/

/-- The digits of x in columns k, ..., k + m - 1. -/
def digitsFrom (x k : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => d k x :: digitsFrom x (k + 1) m

/- Admissibility of a maximal block of nonzero digits.  A block ends (at a digit 0 or at the end of
the list) only after an even number of digits 1, and every digit 2 of the block is preceded, inside
the block, by an odd number of digits 1; `ones` is the number of digits 1 seen so far in the block. -/
mutual
  /-- `inBlock L ones`: the block continues with the digits L. -/
  def inBlock : List Nat → Nat → Prop
    | [], ones => ones % 2 = 0
    | 0 :: t, ones => ones % 2 = 0 ∧ afterZero t
    | 1 :: t, ones => inBlock t (ones + 1)
    | 2 :: t, ones => ones % 2 = 1 ∧ inBlock t ones
    | _ :: _, _ => False

  /-- `afterZero L`: the digits L start at a block boundary. -/
  def afterZero : List Nat → Prop
    | [] => True
    | 0 :: t => afterZero t
    | 1 :: t => inBlock t 1
    | 2 :: _ => False
    | _ :: _ => False
end

/-- Every maximal block of nonzero digits of L is admissible. -/
def runsOK (L : List Nat) : Prop := afterZero L

/-- The states of x in columns k, ..., k + m lie in {0, 1} and the last one is 0. -/
def Good (x k m : Nat) : Prop :=
  (∀ j, j ≤ m → (alt x (k + j) = 0 ∨ alt x (k + j) = 1)) ∧ alt x (k + m) = 0

theorem good_succ (x k m : Nat) :
    Good x k (m + 1) ↔ ((alt x k = 0 ∨ alt x k = 1) ∧ Good x (k + 1) m) := by
  unfold Good
  constructor
  · rintro ⟨hall, hfin⟩
    refine ⟨hall 0 (Nat.zero_le _), ⟨fun j hj => ?_, ?_⟩⟩
    · have h := hall (j + 1) (by omega)
      rw [show k + 1 + j = k + (j + 1) by omega]
      exact h
    · rw [show k + 1 + m = k + (m + 1) by omega]
      exact hfin
  · rintro ⟨hk, hall, hfin⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · by_cases hj0 : j = 0
      · rw [hj0, Nat.add_zero]
        exact hk
      · have h := hall (j - 1) (by omega)
        rw [show k + 1 + (j - 1) = k + j by omega] at h
        exact h
    · rw [show k + (m + 1) = k + 1 + m by omega]
      exact hfin

/-- The parity of the number of digits 1 flips when one more digit 1 is counted. -/
theorem cast_succ_mod_two (ones : Nat) :
    (((ones + 1) % 2 : Nat) : Int) = 1 - ((ones % 2 : Nat) : Int) := by
  have hp : ones % 2 = 0 ∨ ones % 2 = 1 := by omega
  rcases hp with hp | hp
  · have hq : (ones + 1) % 2 = 1 := by omega
    simp [hp, hq]
  · have hq : (ones + 1) % 2 = 0 := by omega
    simp [hp, hq]

/-- The block conditions are the state conditions: entering a block with state ones % 2, the block is
admissible exactly when the states along the digits lie in {0, 1} and end at 0; the same holds at a
block boundary (state 0). -/
theorem runs_iff_aux : ∀ m,
    (∀ (x k ones : Nat), alt x k = ((ones % 2 : Nat) : Int) →
      (inBlock (digitsFrom x k m) ones ↔ Good x k m))
    ∧ (∀ (x k : Nat), alt x k = 0 → (afterZero (digitsFrom x k m) ↔ Good x k m)) := by
  intro m
  induction m with
  | zero =>
    constructor
    · intro x k ones h0
      rw [digitsFrom, inBlock]
      unfold Good
      constructor
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have hj0 : j = 0 := by omega
          rw [hj0, Nat.add_zero]
          exact Or.inl (by omega)
        · rw [Nat.add_zero]
          omega
      · rintro ⟨hall, hfin⟩
        rw [Nat.add_zero] at hfin
        omega
    · intro x k h0
      rw [digitsFrom, afterZero]
      unfold Good
      constructor
      · intro _
        refine ⟨fun j hj => ?_, ?_⟩
        · have hj0 : j = 0 := by omega
          rw [hj0, Nat.add_zero]
          exact Or.inl h0
        · rw [Nat.add_zero]
          exact h0
      · intro _
        trivial
  | succ m ih =>
    have hik := ih.1
    have hia := ih.2
    constructor
    · intro x k ones h0
      have hrec := alt_rec x k
      have hd3 : d k x = 0 ∨ d k x = 1 ∨ d k x = 2 := by
        have := digit_lt k x
        omega
      rcases hd3 with hd | hd | hd
      · rw [digitsFrom, hd, inBlock, good_succ]
        constructor
        · rintro ⟨hpar, hrest⟩
          have h1 : alt x (k + 1) = 0 := by omega
          exact ⟨by omega, (hia x (k + 1) h1).mp hrest⟩
        · rintro ⟨hk, hg⟩
          obtain ⟨hall1, hfin1⟩ := hg
          have hstep := hall1 0 (Nat.zero_le m)
          rw [Nat.add_zero] at hstep
          have hpar : ones % 2 = 0 := by omega
          have h1 : alt x (k + 1) = 0 := by omega
          exact ⟨hpar, (hia x (k + 1) h1).mpr ⟨hall1, hfin1⟩⟩
      · rw [digitsFrom, hd, inBlock, good_succ]
        have hpar := cast_succ_mod_two ones
        constructor
        · intro hrest
          have h1 : alt x (k + 1) = (((ones + 1) % 2 : Nat) : Int) := by omega
          exact ⟨by omega, (hik x (k + 1) (ones + 1) h1).mp hrest⟩
        · rintro ⟨_, hg⟩
          have h1 : alt x (k + 1) = (((ones + 1) % 2 : Nat) : Int) := by omega
          exact (hik x (k + 1) (ones + 1) h1).mpr hg
      · rw [digitsFrom, hd, inBlock, good_succ]
        constructor
        · rintro ⟨hpar, hrest⟩
          rw [hpar] at h0
          have h1 : alt x (k + 1) = ((ones % 2 : Nat) : Int) := by rw [hpar]; omega
          exact ⟨by omega, (hik x (k + 1) ones h1).mp hrest⟩
        · rintro ⟨hk, hg⟩
          obtain ⟨hall1, hfin1⟩ := hg
          have hstep := hall1 0 (Nat.zero_le m)
          rw [Nat.add_zero] at hstep
          have hpar : ones % 2 = 1 := by omega
          rw [hpar] at h0
          have h1 : alt x (k + 1) = ((ones % 2 : Nat) : Int) := by rw [hpar]; omega
          exact ⟨hpar, (hik x (k + 1) ones h1).mpr ⟨hall1, hfin1⟩⟩
    · intro x k h0
      have hrec := alt_rec x k
      have hd3 : d k x = 0 ∨ d k x = 1 ∨ d k x = 2 := by
        have := digit_lt k x
        omega
      rcases hd3 with hd | hd | hd
      · rw [digitsFrom, hd, afterZero, good_succ]
        constructor
        · intro hrest
          have h1 : alt x (k + 1) = 0 := by omega
          exact ⟨by omega, (hia x (k + 1) h1).mp hrest⟩
        · rintro ⟨_, hg⟩
          have h1 : alt x (k + 1) = 0 := by omega
          exact (hia x (k + 1) h1).mpr hg
      · rw [digitsFrom, hd, afterZero, good_succ]
        have h1 : alt x (k + 1) = ((1 % 2 : Nat) : Int) := by omega
        constructor
        · intro hrest
          exact ⟨by omega, (hik x (k + 1) 1 h1).mp hrest⟩
        · rintro ⟨_, hg⟩
          exact (hik x (k + 1) 1 h1).mpr hg
      · rw [digitsFrom, hd, afterZero]
        constructor
        · intro h
          exact h.elim
        · intro hg
          obtain ⟨hall, _⟩ := hg
          have h1 := hall 1 (by omega)
          omega

/-- Digits at or above the size of a number vanish. -/
theorem digit_zero_of_lt {x n i : Nat} (h : x < 3 ^ n) (hi : n ≤ i) : d i x = 0 := by
  unfold d
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi)), Nat.zero_mod]

/-- The state stays 0 while the digits are 0. -/
theorem alt_stays_zero (x k : Nat) (h0 : alt x k = 0) (hd : ∀ i, d (k + i) x = 0) :
    ∀ i, alt x (k + i) = 0 := by
  intro i
  induction i with
  | zero => rw [Nat.add_zero]; exact h0
  | succ i ih =>
    have hrec := alt_rec x (k + i)
    rw [ih, hd i] at hrec
    rw [show k + (i + 1) = k + i + 1 by omega]
    omega

/-- RUN FORMULATION. Let x = 4 · y with x < 3 ^ n. Then y is quiet exactly when every maximal block of
nonzero digits of x (in columns 0..n-1) contains an even number of digits 1 and every digit 2 of a
block is preceded, inside the block, by an odd number of digits 1. -/
theorem quiet_iff_runs (x y n : Nat) (hx : x = 4 * y) (hxn : x < 3 ^ n) :
    quiet y ↔ runsOK (digitsFrom x 0 n) := by
  rw [div_four_iff x y hx, runsOK]
  constructor
  · intro h
    have hfin : alt x (0 + n) = 0 := by
      rw [Nat.zero_add]
      have hrec := alt_rec x n
      have hn := h n
      have hn1 := h (n + 1)
      have hdn : d n x = 0 := digit_zero_of_lt hxn (Nat.le_refl n)
      omega
    have hgood : Good x 0 n := ⟨fun j _ => h j, hfin⟩
    exact (runs_iff_aux n).2 x 0 rfl |>.mpr hgood
  · intro h
    have hgood : Good x 0 n := (runs_iff_aux n).2 x 0 rfl |>.mp h
    obtain ⟨hall, hfin⟩ := hgood
    rw [Nat.zero_add] at hfin
    intro j
    by_cases hj : j ≤ n
    · have hj' := hall j hj
      rw [Nat.zero_add] at hj'
      exact hj'
    · have hz := alt_stays_zero x n hfin (fun i => digit_zero_of_lt hxn (show n ≤ n + i by omega)) (j - n)
      rw [show n + (j - n) = j by omega] at hz
      exact Or.inl hz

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
#print axioms master
#print axioms y_decomp
#print axioms B_bound
#print axioms state_residue
#print axioms state_residue_mod
#print axioms alt_digits
#print axioms alt_mul_four
#print axioms mod_two_of_four_mul
#print axioms mod_two_of_four_mul_add_one
#print axioms alt_neg_loud
#print axioms alt_bad_loud
#print axioms div_four_iff
#print axioms good_succ
#print axioms cast_succ_mod_two
#print axioms runs_iff_aux
#print axioms digit_zero_of_lt
#print axioms alt_stays_zero
#print axioms quiet_iff_runs

end R1B
