import spine
import quiet_tree
import r1a_roof
import r1b_runs
import r2a_guarded
import r2b_least
import r3a_descent

namespace R4C

/-
r4c_transducers.lean — SELECTOR ROUND r4c — MULTIPLICATION BY 16 AND BY 64 AS DIGIT TRANSDUCERS,
AND THE ADJACENCY LAWS OF CONSECUTIVE POWERS OF 4 (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1a_roof`, `r1b_runs`, `r2a_guarded`,
`r2b_least`, `r3a_descent`).  Every statement is unconditional; the only hypotheses are the
mathematical ones written in each statement.  No placeholders, no new axioms, no kernel-bypass
tactics, no options; kernel evaluation only on fixed constants.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed ternary digit.
`quiet x` : no ternary digit of x equals 2.

Contents.
  1. A generic column transducer.  A multiplier m with ternary digits w 0, ..., w (L-1) gives, in
     column j of m * y, the raw sum col y j = Σ_k w k · d (j - k) y (digits below column 0 are 0).
     The carry into column 0 is 0; the carry into column j + 1 is (col y j + carry into j) / 3; the
     digit of m * y in column j is (col y j + carry into j) % 3.
  2. Multiplication by 16 = 121₃: the exact digit law (`digit_mul_sixteen`, `digit_mul_sixteen_two`),
     the carry law, the carry bound for quiet y, and THE RIGIDITY THEOREM: for quiet y, 16 * y is
     quiet exactly when y = 0 (`sixteen_quiet_iff_zero`).
  3. Multiplication by 64 = 2101₃: the exact digit law (`digit_mul_sixty_four`), the carry bound,
     and the forced pattern: a quiet y whose digits start with 1, 0 makes 64 * y loud
     (`sixty_four_loud_of_ten`).
  4. Adjacency laws: no two quiet powers of 4 at distance 2 (`no_gap_two_powers`), hence no three
     consecutive quiet powers; a quiet 4 ^ K with K ≡ 0 (mod 3) is followed by a loud 4 ^ (K + 3)
     (`loud_succ_three`).
  5. The survivor tree: no level holds three consecutive survivors (`no_three_survivors`); two
     survivors r, r + 2 of level n + 3 force the digit 1 into column n + 1 or n + 2 of 4 ^ r
     (`surv_gap_two`).
  6. Receipts by kernel evaluation.

Refuted forms (exact arithmetic, script `../scripts/r4c_check.py`).
  * "For quiet y the digit of 16 * y in column i + 3 is a function of the four digits
    d i y, d (i+1) y, d (i+2) y, d (i+3) y": false.  Smallest counterexample: y = 27 = 1000₃ and
    y' = 31 = 1011₃ share the window (d 2, d 3, d 4, d 5) = (0, 1, 0, 0), but 16 · 27 = 121000₃
    has digit 1 and 16 · 31 = 200101₃ has digit 2 in column 5.  The carry entering a column can
    depend on digits arbitrarily far below it (it is refreshed by a raw column sum 3 and survives
    through every raw column sum 2; the alternating digits 1, 0, 1, 0, ... of y give raw sum 2 in
    every column).  Consequently no four-digit condition P16 with
    "quiet (16 * y) ↔ ∀ i, P16 (d i y, d (i+1) y, d (i+2) y, d (i+3) y))" expresses the column law.
    The exact statement is `sixteen_quiet_iff_zero`; `sixteen_window_iff` is the four-digit form it
    implies (the only windows it forbids are 1 followed by three zeros, which says y = 0).
  * "quiet (64 * y) ↔ ∀ i, P64 (d i y, d (i+1) y, d (i+2) y, d (i+3) y)) for some P64, for quiet y":
    false for every choice of P64 — and for windows of every length.  Smallest counterexample:
    y = 1 (64 = 2101₃ is loud) and y' = 12 = 110₃ (768 = 1001110₃ is quiet); every block of digits
    of 1 (zero-padded) also occurs in 12, so the right-hand side cannot separate them.
  * "quiet (64 * y) → 64 * y loud for every y with d 0 y = 1, d 1 y = 0 (without quietness of y)":
    false; smallest counterexample y = 46 = 1201₃ (64 · 46 = 2944 = 11001001₃ is quiet).
-/

/-- All ternary digits of x lie in {0, 1}. -/
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

/-! ### 1. A generic column transducer -/

/-- The carry into column j from the raw column sums `col y j`: none into column 0; the carry
into column j + 1 is the raw sum of column j plus the incoming carry, divided by 3. -/
def trCar (col : Nat → Nat → Nat) (y : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => (col y j + trCar col y j) / 3

/-- The output digit of column j: raw sum plus carry, modulo 3. -/
def trDig (col : Nat → Nat → Nat) (y : Nat) (j : Nat) : Nat := (col y j + trCar col y j) % 3

/-- The number whose ternary digits in columns 0 .. n-1 are the output digits. -/
def trAcc (col : Nat → Nat → Nat) (y : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => trAcc col y n + 3 ^ n * trDig col y n

/-- The carry law, by definition. -/
theorem trCar_succ (col : Nat → Nat → Nat) (y j : Nat) :
    trCar col y (j + 1) = (col y j + trCar col y j) / 3 := rfl

/-- The accumulator law, by definition. -/
theorem trAcc_succ (col : Nat → Nat → Nat) (y n : Nat) :
    trAcc col y (n + 1) = trAcc col y n + 3 ^ n * trDig col y n := rfl

/-- Every output digit is below 3. -/
theorem trDig_lt (col : Nat → Nat → Nat) (y j : Nat) : trDig col y j < 3 := by
  show (col y j + trCar col y j) % 3 < 3
  exact Nat.mod_lt _ (by decide)

/-- The accumulator with n digits lies below 3 ^ n. -/
theorem trAcc_lt (col : Nat → Nat → Nat) (y : Nat) : ∀ n, trAcc col y n < 3 ^ n := by
  intro n
  induction n with
  | zero => exact three_pow_pos 0
  | succ n ih =>
    rw [trAcc_succ, Nat.pow_succ]
    have hlt := trDig_lt col y n
    have hm : 3 ^ n * trDig col y n ≤ 3 ^ n * 2 := Nat.mul_le_mul_left _ (by omega)
    omega

/-- Column j of the accumulator (with j + 1 digits) is the output digit j. -/
theorem trDig_trAcc (col : Nat → Nat → Nat) (y j : Nat) : d j (trAcc col y (j + 1)) = trDig col y j := by
  have hlt : trAcc col y j < 3 ^ j := trAcc_lt col y j
  unfold d
  rw [trAcc_succ, Nat.add_mul_div_left _ _ (three_pow_pos j), Nat.div_eq_of_lt hlt, Nat.zero_add,
    Nat.mod_eq_of_lt (trDig_lt col y j)]

/-- Shifting the accumulator: trAcc y (n + k) = trAcc y n + 3 ^ n · W for some W. -/
theorem trAcc_shift (col : Nat → Nat → Nat) (y : Nat) : ∀ (k n : Nat), ∃ W,
    trAcc col y (n + k) = trAcc col y n + 3 ^ n * W := by
  intro k
  induction k with
  | zero => intro n; exact ⟨0, by simp⟩
  | succ k ih =>
    intro n
    obtain ⟨W, hW⟩ := ih n
    refine ⟨W + 3 ^ k * trDig col y (n + k), ?_⟩
    rw [show n + (k + 1) = (n + k) + 1 from by omega, trAcc_succ, hW, Nat.pow_add]
    nring

/-- DIGIT LAW, GENERIC FORM.  If m * y = trAcc y n + 3 ^ n · Z, then every digit of m * y below
column n is the corresponding output digit. -/
theorem digit_of_decomp (col : Nat → Nat → Nat) (y m n Z : Nat) (h : m * y = trAcc col y n + 3 ^ n * Z)
    (j : Nat) (hj : j + 1 ≤ n) : d j (m * y) = trDig col y j := by
  obtain ⟨k, hk⟩ : ∃ k, n = j + 1 + k := ⟨n - (j + 1), by omega⟩
  subst hk
  obtain ⟨W, hW⟩ := trAcc_shift col y k (j + 1)
  have h1 : d j (trAcc col y (j + 1 + k) + 3 ^ (j + 1 + k) * Z) = d j (trAcc col y (j + 1 + k)) := by
    have hd := digit_add_multiple (trAcc col y (j + 1 + k)) Z ((j + 1 + k) - 1) j (by omega)
    rw [show (j + 1 + k) - 1 + 1 = j + 1 + k from by omega] at hd
    exact hd
  have h2 : d j (trAcc col y (j + 1) + 3 ^ (j + 1) * W) = d j (trAcc col y (j + 1)) :=
    digit_add_multiple _ _ j j (Nat.le_refl (j + 1))
  rw [h, h1, hW, h2, trDig_trAcc]

/-- CARRY BOUND.  If the raw sums of the columns below n are at most 4, the carry into column n
is at most 1 (the carry into column 0 is 0, and (4 + 1) / 3 = 1). -/
theorem trCar_le_one (col : Nat → Nat → Nat) (y : Nat) : ∀ n, (∀ j, j < n → col y j ≤ 4) →
    trCar col y n ≤ 1 := by
  intro n
  induction n with
  | zero => intro _; exact Nat.zero_le 1
  | succ n ih =>
    intro h
    rw [trCar_succ]
    have hn := h n (Nat.lt_succ_self n)
    have hi := ih (fun j hj => h j (Nat.lt_of_lt_of_le hj (Nat.le_succ n)))
    omega

/-! ### 2. Multiplication by 16 = 121₃ -/

/-- Raw sum of column j of 16 * y before carrying: the digits of y in columns j, j-1, j-2 with
weights 1, 2, 1 (digits below column 0 count as 0). -/
def col16 (y : Nat) : Nat → Nat
  | 0 => d 0 y
  | 1 => d 1 y + 2 * d 0 y
  | j + 2 => d (j + 2) y + 2 * d (j + 1) y + d j y

/-- The carry into column j of 16 * y. -/
def c16 (y : Nat) : Nat → Nat := trCar col16 y

/-- The digit of 16 * y in column j as produced by the transducer. -/
def e16 (y : Nat) (j : Nat) : Nat := trDig col16 y j

/-- The number with digits e16 y 0, ..., e16 y (n-1). -/
def E16 (y : Nat) (n : Nat) : Nat := trAcc col16 y n

theorem E16_zero (y : Nat) : E16 y 0 = 0 := rfl

theorem c16_succ (y j : Nat) : c16 y (j + 1) = (col16 y j + c16 y j) / 3 := rfl

theorem e16_def (y j : Nat) : e16 y j = (col16 y j + c16 y j) % 3 := rfl

theorem E16_succ (y n : Nat) : E16 y (n + 1) = E16 y n + 3 ^ n * e16 y n := rfl

theorem col16_two (y j : Nat) : col16 y (j + 2) = d (j + 2) y + 2 * d (j + 1) y + d j y := rfl

/-- The carry law of 16 in digits of y: the carry into column i + 3 is the raw sum of column i + 2
plus the carry into column i + 2, divided by 3. -/
theorem c16_succ_two (y : Nat) (i : Nat) :
    c16 y (i + 3) = (d (i + 2) y + 2 * d (i + 1) y + d i y + c16 y (i + 2)) / 3 := rfl

/-- EXACT DECOMPOSITION.  16 · (y mod 3 ^ (i + 2)) is the transducer number E16 y (i + 2) plus
3 ^ (i + 2) times (carry into column i + 2) + 5 · d (i+1) y + d i y: the part of the digits of y in
columns i and i + 1 that the columns below i + 2 have not consumed. -/
theorem sixteen_decomp (y : Nat) : ∀ i, 16 * (y % 3 ^ (i + 2))
    = E16 y (i + 2) + 3 ^ (i + 2) * (c16 y (i + 2) + 5 * d (i + 1) y + d i y) := by
  intro i
  induction i with
  | zero =>
    rw [show 0 + 2 = 2 from rfl, show 0 + 1 = 1 from rfl, show (3 : Nat) ^ 2 = 9 from rfl]
    have hA : y % 9 = d 0 y + 3 * d 1 y := by
      rw [R1B.digit_zero]
      have h1 : d 1 y = y / 3 % 3 := rfl
      rw [h1]
      omega
    have hE1 : E16 y 1 = e16 y 0 := by
      rw [show (1 : Nat) = 0 + 1 from rfl, E16_succ, E16_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    have hE2 : E16 y 2 = e16 y 0 + 3 * e16 y 1 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, E16_succ, hE1, show (3 : Nat) ^ 1 = 3 from rfl]
    have he0 : e16 y 0 = (d 0 y + 0) % 3 := rfl
    have he1 : e16 y 1 = (d 1 y + 2 * d 0 y + (d 0 y + 0) / 3) % 3 := rfl
    have hc2 : c16 y 2 = (d 1 y + 2 * d 0 y + (d 0 y + 0) / 3) / 3 := rfl
    have hd0 : d 0 y < 3 := R1B.digit_lt 0 y
    have hd1 : d 1 y < 3 := R1B.digit_lt 1 y
    rw [hA, hE2, he0, he1, hc2]
    omega
  | succ i ih =>
    have hmod : y % 3 ^ (i + 3) = y % 3 ^ (i + 2) + 3 ^ (i + 2) * d (i + 2) y := by
      have h := R1B.mod_split y (i + 2)
      rw [show i + 2 + 1 = i + 3 from by omega] at h
      rw [h]; nring
    have hkey : 16 * d (i + 2) y + (c16 y (i + 2) + 5 * d (i + 1) y + d i y)
        = e16 y (i + 2) + 3 * (c16 y (i + 3) + 5 * d (i + 2) y + d (i + 1) y) := by
      have he := e16_def y (i + 2)
      have hc := c16_succ_two y i
      have hcol := col16_two y i
      rw [← hcol] at hc
      rw [he, hc]
      obtain ⟨S, hS⟩ : ∃ S, col16 y (i + 2) + c16 y (i + 2) = S := ⟨_, rfl⟩
      have hdm : 3 * (S / 3) + S % 3 = S := by
        have h := Nat.div_add_mod (col16 y (i + 2) + c16 y (i + 2)) 3
        rw [hS] at h
        exact h
      rw [hS]
      omega
    calc 16 * (y % 3 ^ (i + 3))
        = 16 * (y % 3 ^ (i + 2)) + 3 ^ (i + 2) * (16 * d (i + 2) y) := by rw [hmod]; nring
      _ = E16 y (i + 2) + 3 ^ (i + 2) * (16 * d (i + 2) y
          + (c16 y (i + 2) + 5 * d (i + 1) y + d i y)) := by rw [ih]; nring
      _ = E16 y (i + 2) + 3 ^ (i + 2) * (e16 y (i + 2)
          + 3 * (c16 y (i + 3) + 5 * d (i + 2) y + d (i + 1) y)) := by rw [hkey]
      _ = E16 y (i + 3) + 3 ^ (i + 3) * (c16 y (i + 3) + 5 * d (i + 2) y + d (i + 1) y) := by
        rw [show i + 3 = i + 2 + 1 from by omega, E16_succ y (i + 2), Nat.pow_succ 3 (i + 2)]; nring

/-- DECOMPOSITION OF 16 * y.  16 * y = E16 y (i + 2) + 3 ^ (i + 2) · Z for some Z. -/
theorem sixteen_split (y : Nat) (i : Nat) : ∃ Z, 16 * y = E16 y (i + 2) + 3 ^ (i + 2) * Z := by
  refine ⟨16 * (y / 3 ^ (i + 2)) + (c16 y (i + 2) + 5 * d (i + 1) y + d i y), ?_⟩
  have h := sixteen_decomp y i
  have hdm : 3 ^ (i + 2) * (y / 3 ^ (i + 2)) + y % 3 ^ (i + 2) = y := Nat.div_add_mod y _
  calc 16 * y = 16 * (3 ^ (i + 2) * (y / 3 ^ (i + 2)) + y % 3 ^ (i + 2)) := by rw [hdm]
    _ = 3 ^ (i + 2) * (16 * (y / 3 ^ (i + 2))) + 16 * (y % 3 ^ (i + 2)) := by nring
    _ = 3 ^ (i + 2) * (16 * (y / 3 ^ (i + 2)))
        + (E16 y (i + 2) + 3 ^ (i + 2) * (c16 y (i + 2) + 5 * d (i + 1) y + d i y)) := by rw [h]
    _ = E16 y (i + 2) + 3 ^ (i + 2) * (16 * (y / 3 ^ (i + 2))
        + (c16 y (i + 2) + 5 * d (i + 1) y + d i y)) := by nring

/-- THE MULTIPLICATION LAW OF 16.  For every y (no hypothesis) the digit of 16 * y in column j
is the raw sum of column j plus the carry into column j, modulo 3. -/
theorem digit_mul_sixteen (y : Nat) (j : Nat) : d j (16 * y) = (col16 y j + c16 y j) % 3 := by
  obtain ⟨Z, hZ⟩ := sixteen_split y j
  exact digit_of_decomp col16 y 16 (j + 2) Z hZ j (by omega)

/-- Column 0 of 16 * y carries the digit of y. -/
theorem digit_mul_sixteen_zero (y : Nat) : d 0 (16 * y) = d 0 y := by
  have h : d 0 (16 * y) = (d 0 y + 0) % 3 := digit_mul_sixteen y 0
  have hlt : d 0 y < 3 := R1B.digit_lt 0 y
  rw [h]; omega

/-- Column 1 of 16 * y: digit 1 of y plus twice digit 0, modulo 3 (no carry enters column 1). -/
theorem digit_mul_sixteen_one (y : Nat) : d 1 (16 * y) = (d 1 y + 2 * d 0 y) % 3 := by
  have h : d 1 (16 * y) = (d 1 y + 2 * d 0 y + (d 0 y + 0) / 3) % 3 := digit_mul_sixteen y 1
  have hlt : d 0 y < 3 := R1B.digit_lt 0 y
  rw [h]; omega

/-- THE MULTIPLICATION LAW OF 16, IN DIGITS OF y.  Column i + 2 of 16 * y carries the digits of y
in columns i + 2, i + 1, i with weights 1, 2, 1 plus the carry, modulo 3. -/
theorem digit_mul_sixteen_two (y : Nat) (i : Nat) :
    d (i + 2) (16 * y) = (d (i + 2) y + 2 * d (i + 1) y + d i y + c16 y (i + 2)) % 3 :=
  digit_mul_sixteen y (i + 2)

/-- No carry enters column 1 of 16 * y. -/
theorem c16_one (y : Nat) : c16 y 1 = 0 := by
  have h : c16 y 1 = (d 0 y + 0) / 3 := rfl
  have hlt : d 0 y < 3 := R1B.digit_lt 0 y
  omega

/-- The carry into column 2 of 16 * y. -/
theorem c16_two (y : Nat) : c16 y 2 = (d 1 y + 2 * d 0 y) / 3 := by
  have h : c16 y 2 = (d 1 y + 2 * d 0 y + c16 y 1) / 3 := rfl
  rw [c16_one] at h
  exact h

/-- The raw sums of the columns of a quiet window are at most 4 (the digits 1, 1, 1 in three
consecutive columns give 1 + 2 + 1). -/
theorem col16_le_four_window (y m j : Nat) (hy : ∀ k, k ≤ m → d k y ≠ 2) (hj : j ≤ m) :
    col16 y j ≤ 4 := by
  have hl : ∀ k, k ≤ m → d k y ≤ 1 := by
    intro k hk
    have := hy k hk
    have := R1B.digit_lt k y
    omega
  cases j with
  | zero =>
    show d 0 y ≤ 4
    have := hl 0 (by omega)
    omega
  | succ j =>
    cases j with
    | zero =>
      show d 1 y + 2 * d 0 y ≤ 4
      have := hl 1 (by omega)
      have := hl 0 (by omega)
      omega
    | succ j =>
      rw [show j + 1 + 1 = j + 2 from by omega, col16_two]
      have := hl (j + 2) (by omega)
      have := hl (j + 1) (by omega)
      have := hl j (by omega)
      omega

/-- CARRY BOUND.  For quiet y every carry of 16 * y is 0 or 1. -/
theorem c16_le_one (y : Nat) (hy : quiet y) (j : Nat) : c16 y j ≤ 1 :=
  trCar_le_one col16 y j (fun k hk => col16_le_four_window y j k (fun k' _ => hy k') (by omega))

/-- LOUDNESS ABOVE A LONE DIGIT 1.  If the digits of y up to column t avoid 2, column t carries
1, columns t + 1 and t + 2 carry 0 and the carry into column t + 2 is at most 1, then 16 * y
carries the digit 2 in column t + 1 or in column t + 2. -/
theorem loud_above_lone_one (y t : Nat) (hquiet : ∀ j, j ≤ t → d j y ≠ 2)
    (hcarry : c16 y (t + 2) ≤ 1) (h1 : d t y = 1) (h2 : d (t + 1) y = 0) (h3 : d (t + 2) y = 0) :
    d (t + 1) (16 * y) = 2 ∨ d (t + 2) (16 * y) = 2 := by
  cases t with
  | zero =>
    left
    have h2' : d 1 y = 0 := h2
    have h := digit_mul_sixteen_one y
    rw [h2', h1] at h
    show d 1 (16 * y) = 2
    omega
  | succ t =>
    have hu : d t y ≤ 1 := by
      have := hquiet t (by omega)
      have := R1B.digit_lt t y
      omega
    have hA := digit_mul_sixteen_two y t
    have hB := digit_mul_sixteen_two y (t + 1)
    have hC := c16_succ_two y t
    rw [show t + 3 = t + 1 + 2 from by omega, show t + 2 = t + 1 + 1 from by omega] at hC
    rw [show t + 2 = t + 1 + 1 from by omega] at hA
    rw [h1, h2] at hA hC
    rw [h1, h2, h3] at hB
    omega

/-- y is below 3 ^ y. -/
theorem lt_three_pow_self (y : Nat) : y < 3 ^ y := by
  induction y with
  | zero => exact three_pow_pos 0
  | succ y ih =>
    have hp := three_pow_pos y
    rw [Nat.pow_succ]
    omega

/-- A nonzero residue below 3 ^ n has a nonzero digit below column n. -/
theorem exists_digit : ∀ (n x : Nat), x % 3 ^ n ≠ 0 → ∃ j, j < n ∧ d j x ≠ 0 := by
  intro n
  induction n with
  | zero => intro x h; exact absurd (Nat.mod_one x) h
  | succ n ih =>
    intro x h
    have hs := R1B.mod_split x n
    by_cases hd : d n x = 0
    · rw [hd, Nat.mul_zero, Nat.zero_add] at hs
      obtain ⟨j, hj, hne⟩ := ih x (by rw [← hs]; exact h)
      exact ⟨j, by omega, hne⟩
    · exact ⟨n, by omega, hd⟩

/-- TOP COLUMN.  A nonzero quiet number has a highest column carrying the digit 1; every column
above it carries 0. -/
theorem top_column (y : Nat) (hy : quiet y) (hpos : 0 < y) :
    ∃ t, d t y = 1 ∧ ∀ j, t < j → d j y = 0 := by
  have hvan : ∀ j, y ≤ j → d j y = 0 := fun j hj => R1A.digits_above_of_lt (lt_three_pow_self y) hj
  obtain ⟨N, hN, hmin⟩ := R1A.nat_least_witness (p := fun N => ∀ j, N ≤ j → d j y = 0) ⟨y, hvan⟩
  have hmod : y % 3 ^ (y + 1) = y := by
    apply Nat.mod_eq_of_lt
    have h1 := lt_three_pow_self y
    have h2 := R1A.three_pow_le (Nat.le_succ y)
    omega
  have hN0 : N ≠ 0 := by
    intro h0
    subst h0
    obtain ⟨j, _, hne⟩ := exists_digit (y + 1) y (by rw [hmod]; omega)
    exact hne (hN j (Nat.zero_le j))
  obtain ⟨t, rfl⟩ : ∃ t, N = t + 1 := Nat.exists_eq_succ_of_ne_zero hN0
  have hfail : ¬ (∀ j, t ≤ j → d j y = 0) := by
    intro hc
    have := hmin t hc
    omega
  have hex : ∃ j, t ≤ j ∧ d j y ≠ 0 := by
    apply Classical.byContradiction
    intro hc
    refine hfail (fun j hj => ?_)
    by_cases hdj : d j y = 0
    · exact hdj
    · exact absurd ⟨j, hj, hdj⟩ hc
  obtain ⟨j, hj, hne⟩ := hex
  have hjlt : ¬ (t + 1 ≤ j) := fun hle => hne (hN j hle)
  have hjt : j = t := by omega
  have ht1 : d t y = 1 := by
    have hne' : d t y ≠ 0 := hjt ▸ hne
    have hlt : d t y < 3 := R1B.digit_lt t y
    have hq : d t y ≠ 2 := hy t
    omega
  exact ⟨t, ht1, fun j hj => hN j (by omega)⟩

/-- 0 is quiet. -/
theorem quiet_zero : quiet 0 := by
  intro p
  show (0 : Nat) / 3 ^ p % 3 ≠ 2
  simp

/-- THE RIGIDITY THEOREM OF 16.  For quiet y the number 16 * y is quiet exactly when y = 0. -/
theorem sixteen_quiet_iff_zero (y : Nat) (hy : quiet y) : quiet (16 * y) ↔ y = 0 := by
  constructor
  · intro hq
    apply Classical.byContradiction
    intro hne
    have hpos : 0 < y := by omega
    obtain ⟨t, ht1, htvan⟩ := top_column y hy hpos
    have hc : c16 y (t + 2) ≤ 1 := c16_le_one y hy (t + 2)
    rcases loud_above_lone_one y t (fun j _ => hy j) hc ht1 (htvan (t + 1) (by omega))
      (htvan (t + 2) (by omega)) with h | h
    · exact hq (t + 1) h
    · exact hq (t + 2) h
  · rintro rfl
    rw [Nat.mul_zero]
    exact quiet_zero

/-- FOUR-DIGIT FORM of the rigidity theorem: for quiet y, 16 * y is quiet exactly when no column
carries the digit 1 followed by three digits 0 — which, for a nonzero y, its top column does. -/
theorem sixteen_window_iff (y : Nat) (hy : quiet y) :
    quiet (16 * y) ↔ ∀ i, ¬ (d i y = 1 ∧ d (i + 1) y = 0 ∧ d (i + 2) y = 0 ∧ d (i + 3) y = 0) := by
  rw [sixteen_quiet_iff_zero y hy]
  constructor
  · intro h i
    rw [h]
    simp [d]
  · intro h
    apply Classical.byContradiction
    intro hne
    have hpos : 0 < y := by omega
    obtain ⟨t, ht1, htvan⟩ := top_column y hy hpos
    exact h t ⟨ht1, htvan (t + 1) (by omega), htvan (t + 2) (by omega), htvan (t + 3) (by omega)⟩

/-- ADJACENCY LAW AT DISTANCE 2.  No exponent K gives two quiet powers 4 ^ K and 4 ^ (K + 2). -/
theorem no_gap_two_powers (K : Nat) : ¬ (quiet (4 ^ K) ∧ quiet (4 ^ (K + 2))) := by
  rintro ⟨hq, hq2⟩
  have hp : 4 ^ (K + 2) = 16 * 4 ^ K := by
    rw [Nat.pow_add, show (4 : Nat) ^ 2 = 16 from rfl]
    nring
  rw [hp] at hq2
  have h0 : 4 ^ K = 0 := (sixteen_quiet_iff_zero (4 ^ K) hq).mp hq2
  have hpos : 0 < 4 ^ K := Nat.pow_pos (by decide)
  omega

/-- No exponent K gives three consecutive quiet powers of 4. -/
theorem three_powers_false (K : Nat) :
    ¬ (quiet (4 ^ K) ∧ quiet (4 ^ (K + 1)) ∧ quiet (4 ^ (K + 2))) :=
  fun ⟨h1, _, h3⟩ => no_gap_two_powers K ⟨h1, h3⟩

/-! ### 3. Multiplication by 64 = 2101₃ -/

/-- Raw sum of column j of 64 * y before carrying: the digits of y in columns j, j-2, j-3 with
weights 1, 1, 2 (digits below column 0 count as 0). -/
def col64 (y : Nat) : Nat → Nat
  | 0 => d 0 y
  | 1 => d 1 y
  | 2 => d 2 y + d 0 y
  | j + 3 => d (j + 3) y + d (j + 1) y + 2 * d j y

/-- The carry into column j of 64 * y. -/
def c64 (y : Nat) : Nat → Nat := trCar col64 y

/-- The digit of 64 * y in column j as produced by the transducer. -/
def e64 (y : Nat) (j : Nat) : Nat := trDig col64 y j

/-- The number with digits e64 y 0, ..., e64 y (n-1). -/
def E64 (y : Nat) (n : Nat) : Nat := trAcc col64 y n

theorem E64_zero (y : Nat) : E64 y 0 = 0 := rfl

theorem c64_succ (y j : Nat) : c64 y (j + 1) = (col64 y j + c64 y j) / 3 := rfl

theorem e64_def (y j : Nat) : e64 y j = (col64 y j + c64 y j) % 3 := rfl

theorem E64_succ (y n : Nat) : E64 y (n + 1) = E64 y n + 3 ^ n * e64 y n := rfl

theorem col64_two (y : Nat) : col64 y 2 = d 2 y + d 0 y := rfl

theorem col64_succ (y j : Nat) : col64 y (j + 3) = d (j + 3) y + d (j + 1) y + 2 * d j y := rfl

/-- The carry law of 64 in digits of y. -/
theorem c64_succ_three (y : Nat) (i : Nat) :
    c64 y (i + 4) = (d (i + 3) y + d (i + 1) y + 2 * d i y + c64 y (i + 3)) / 3 := rfl

/-- EXACT DECOMPOSITION for 64: 64 · (y mod 3 ^ (i + 3)) is the transducer number E64 y (i + 3)
plus 3 ^ (i + 3) times (carry into column i + 3) + 21 · d (i+2) y + 7 · d (i+1) y + 2 · d i y. -/
theorem sixty_four_decomp (y : Nat) : ∀ i, 64 * (y % 3 ^ (i + 3))
    = E64 y (i + 3) + 3 ^ (i + 3) * (c64 y (i + 3) + 21 * d (i + 2) y + 7 * d (i + 1) y + 2 * d i y) := by
  intro i
  induction i with
  | zero =>
    rw [show 0 + 3 = 3 from rfl, show 0 + 2 = 2 from rfl, show 0 + 1 = 1 from rfl,
      show (3 : Nat) ^ 3 = 27 from rfl]
    have hA : y % 27 = d 0 y + 3 * d 1 y + 9 * d 2 y := by
      rw [R1B.digit_zero]
      have h1 : d 1 y = y / 3 % 3 := rfl
      have h2 : d 2 y = y / 9 % 3 := rfl
      rw [h1, h2]
      omega
    have hE1 : E64 y 1 = e64 y 0 := by
      rw [show (1 : Nat) = 0 + 1 from rfl, E64_succ, E64_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    have hE2 : E64 y 2 = e64 y 0 + 3 * e64 y 1 := by
      rw [show (2 : Nat) = 1 + 1 from rfl, E64_succ, hE1, show (3 : Nat) ^ 1 = 3 from rfl]
    have hE3 : E64 y 3 = e64 y 0 + 3 * e64 y 1 + 9 * e64 y 2 := by
      rw [show (3 : Nat) = 2 + 1 from rfl, E64_succ, hE2, show (3 : Nat) ^ 2 = 9 from rfl]
    have he0 : e64 y 0 = (d 0 y + 0) % 3 := rfl
    have he1 : e64 y 1 = (d 1 y + (d 0 y + 0) / 3) % 3 := rfl
    have he2 : e64 y 2 = (d 2 y + d 0 y + (d 1 y + (d 0 y + 0) / 3) / 3) % 3 := rfl
    have hc3 : c64 y 3 = (d 2 y + d 0 y + (d 1 y + (d 0 y + 0) / 3) / 3) / 3 := rfl
    have hd0 : d 0 y < 3 := R1B.digit_lt 0 y
    have hd1 : d 1 y < 3 := R1B.digit_lt 1 y
    have hd2 : d 2 y < 3 := R1B.digit_lt 2 y
    rw [hA, hE3, he0, he1, he2, hc3]
    omega
  | succ i ih =>
    have hmod : y % 3 ^ (i + 4) = y % 3 ^ (i + 3) + 3 ^ (i + 3) * d (i + 3) y := by
      have h := R1B.mod_split y (i + 3)
      rw [show i + 3 + 1 = i + 4 from by omega] at h
      rw [h]; nring
    have hkey : 64 * d (i + 3) y + (c64 y (i + 3) + 21 * d (i + 2) y + 7 * d (i + 1) y + 2 * d i y)
        = e64 y (i + 3) + 3 * (c64 y (i + 4) + 21 * d (i + 3) y + 7 * d (i + 2) y + 2 * d (i + 1) y) := by
      have he := e64_def y (i + 3)
      have hc := c64_succ_three y i
      have hcol := col64_succ y i
      rw [← hcol] at hc
      rw [he, hc]
      obtain ⟨S, hS⟩ : ∃ S, col64 y (i + 3) + c64 y (i + 3) = S := ⟨_, rfl⟩
      have hdm : 3 * (S / 3) + S % 3 = S := by
        have h := Nat.div_add_mod (col64 y (i + 3) + c64 y (i + 3)) 3
        rw [hS] at h
        exact h
      rw [hS]
      omega
    calc 64 * (y % 3 ^ (i + 4))
        = 64 * (y % 3 ^ (i + 3)) + 3 ^ (i + 3) * (64 * d (i + 3) y) := by rw [hmod]; nring
      _ = E64 y (i + 3) + 3 ^ (i + 3) * (64 * d (i + 3) y
          + (c64 y (i + 3) + 21 * d (i + 2) y + 7 * d (i + 1) y + 2 * d i y)) := by rw [ih]; nring
      _ = E64 y (i + 3) + 3 ^ (i + 3) * (e64 y (i + 3)
          + 3 * (c64 y (i + 4) + 21 * d (i + 3) y + 7 * d (i + 2) y + 2 * d (i + 1) y)) := by rw [hkey]
      _ = E64 y (i + 4) + 3 ^ (i + 4) * (c64 y (i + 4) + 21 * d (i + 3) y + 7 * d (i + 2) y
          + 2 * d (i + 1) y) := by
        rw [show i + 4 = i + 3 + 1 from by omega, E64_succ y (i + 3), Nat.pow_succ 3 (i + 3)]; nring

/-- DECOMPOSITION OF 64 * y.  64 * y = E64 y (i + 3) + 3 ^ (i + 3) · Z for some Z. -/
theorem sixty_four_split (y : Nat) (i : Nat) : ∃ Z, 64 * y = E64 y (i + 3) + 3 ^ (i + 3) * Z := by
  refine ⟨64 * (y / 3 ^ (i + 3)) + (c64 y (i + 3) + 21 * d (i + 2) y + 7 * d (i + 1) y + 2 * d i y), ?_⟩
  have h := sixty_four_decomp y i
  have hdm : 3 ^ (i + 3) * (y / 3 ^ (i + 3)) + y % 3 ^ (i + 3) = y := Nat.div_add_mod y _
  calc 64 * y = 64 * (3 ^ (i + 3) * (y / 3 ^ (i + 3)) + y % 3 ^ (i + 3)) := by rw [hdm]
    _ = 3 ^ (i + 3) * (64 * (y / 3 ^ (i + 3))) + 64 * (y % 3 ^ (i + 3)) := by nring
    _ = 3 ^ (i + 3) * (64 * (y / 3 ^ (i + 3)))
        + (E64 y (i + 3) + 3 ^ (i + 3) * (c64 y (i + 3) + 21 * d (i + 2) y + 7 * d (i + 1) y + 2 * d i y)) := by
      rw [h]
    _ = E64 y (i + 3) + 3 ^ (i + 3) * (64 * (y / 3 ^ (i + 3))
        + (c64 y (i + 3) + 21 * d (i + 2) y + 7 * d (i + 1) y + 2 * d i y)) := by nring

/-- THE MULTIPLICATION LAW OF 64.  For every y (no hypothesis) the digit of 64 * y in column j
is the raw sum of column j plus the carry into column j, modulo 3. -/
theorem digit_mul_sixty_four (y : Nat) (j : Nat) : d j (64 * y) = (col64 y j + c64 y j) % 3 := by
  obtain ⟨Z, hZ⟩ := sixty_four_split y j
  exact digit_of_decomp col64 y 64 (j + 3) Z hZ j (by omega)

/-- Column 0 of 64 * y carries the digit of y. -/
theorem digit_mul_sixty_four_zero (y : Nat) : d 0 (64 * y) = d 0 y := by
  have h : d 0 (64 * y) = (d 0 y + 0) % 3 := digit_mul_sixty_four y 0
  have hlt : d 0 y < 3 := R1B.digit_lt 0 y
  rw [h]; omega

/-- No carry enters column 1 of 64 * y. -/
theorem c64_one (y : Nat) : c64 y 1 = 0 := by
  have h : c64 y 1 = (d 0 y + 0) / 3 := rfl
  have hlt : d 0 y < 3 := R1B.digit_lt 0 y
  omega

/-- No carry enters column 2 of 64 * y. -/
theorem c64_two (y : Nat) : c64 y 2 = 0 := by
  have h : c64 y 2 = (d 1 y + c64 y 1) / 3 := rfl
  rw [c64_one] at h
  have hlt : d 1 y < 3 := R1B.digit_lt 1 y
  omega

/-- Column 1 of 64 * y carries the digit 1 of y. -/
theorem digit_mul_sixty_four_one (y : Nat) : d 1 (64 * y) = d 1 y := by
  have h : d 1 (64 * y) = (d 1 y + c64 y 1) % 3 := digit_mul_sixty_four y 1
  rw [c64_one] at h
  have hlt : d 1 y < 3 := R1B.digit_lt 1 y
  rw [h]; omega

/-- Column 2 of 64 * y: digit 2 of y plus digit 0 of y, modulo 3. -/
theorem digit_mul_sixty_four_two (y : Nat) : d 2 (64 * y) = (d 2 y + d 0 y) % 3 := by
  have h : d 2 (64 * y) = (d 2 y + d 0 y + c64 y 2) % 3 := digit_mul_sixty_four y 2
  rw [c64_two] at h
  rw [h]; omega

/-- The carry into column 3 of 64 * y. -/
theorem c64_three (y : Nat) : c64 y 3 = (d 2 y + d 0 y) / 3 := by
  have h : c64 y 3 = (d 2 y + d 0 y + c64 y 2) / 3 := rfl
  rw [c64_two] at h
  exact h

/-- THE MULTIPLICATION LAW OF 64, IN DIGITS OF y.  Column i + 3 of 64 * y carries the digits of y
in columns i + 3, i + 1, i with weights 1, 1, 2 plus the carry, modulo 3. -/
theorem digit_mul_sixty_four_succ (y : Nat) (i : Nat) :
    d (i + 3) (64 * y) = (d (i + 3) y + d (i + 1) y + 2 * d i y + c64 y (i + 3)) % 3 :=
  digit_mul_sixty_four y (i + 3)

/-- The raw sums of the columns of a quiet window are at most 4. -/
theorem col64_le_four_window (y m j : Nat) (hy : ∀ k, k ≤ m → d k y ≠ 2) (hj : j ≤ m) :
    col64 y j ≤ 4 := by
  have hl : ∀ k, k ≤ m → d k y ≤ 1 := by
    intro k hk
    have := hy k hk
    have := R1B.digit_lt k y
    omega
  cases j with
  | zero =>
    show d 0 y ≤ 4
    have := hl 0 (by omega)
    omega
  | succ j =>
    cases j with
    | zero =>
      show d 1 y ≤ 4
      have := hl 1 (by omega)
      omega
    | succ j =>
      cases j with
      | zero =>
        show d 2 y + d 0 y ≤ 4
        have := hl 2 (by omega)
        have := hl 0 (by omega)
        omega
      | succ j =>
        rw [show j + 1 + 1 + 1 = j + 3 from by omega, col64_succ]
        have := hl (j + 3) (by omega)
        have := hl (j + 1) (by omega)
        have := hl j (by omega)
        omega

/-- CARRY BOUND.  For quiet y every carry of 64 * y is 0 or 1. -/
theorem c64_le_one (y : Nat) (hy : quiet y) (j : Nat) : c64 y j ≤ 1 :=
  trCar_le_one col64 y j (fun k hk => col64_le_four_window y j k (fun k' _ => hy k') (by omega))

/-- THE FORCED PATTERN, FIRST BLOCK.  If y and 64 * y are quiet and the digits of y start with
1, 0, then the digits of y continue with 0, 1, 0 and the carries are forced. -/
theorem force64_zero (y : Nat) (hy : quiet y) (hY : quiet (64 * y)) (h0 : d 0 y = 1) (h1 : d 1 y = 0) :
    d 0 y = 1 ∧ d 1 y = 0 ∧ d 2 y = 0 ∧ c64 y 2 = 0 ∧ d 3 y = 1 ∧ c64 y 4 = 1 ∧ d 4 y = 0 ∧
      c64 y 5 = 0 := by
  have hl : ∀ k, k ≤ 4 → d k y ≤ 1 := by
    intro k hk
    have := hy k
    have := R1B.digit_lt k y
    omega
  have hu3 : col64 y 3 = d 3 y + d 1 y + 2 * d 0 y := by
    have h := col64_succ y 0
    simp only [Nat.zero_add] at h
    exact h
  have hu4 : col64 y 4 = d 4 y + d 2 y + 2 * d 1 y := by
    have h := col64_succ y 1
    rw [show 1 + 3 = 4 from rfl, show 1 + 1 = 2 from rfl] at h
    exact h
  have hc3 : c64 y 3 = (col64 y 2 + c64 y 2) / 3 := by
    have h := c64_succ y 2
    rw [show 2 + 1 = 3 from rfl] at h
    exact h
  have hc4 : c64 y 4 = (col64 y 3 + c64 y 3) / 3 := by
    have h := c64_succ y 3
    rw [show 3 + 1 = 4 from rfl] at h
    exact h
  have hc5 : c64 y 5 = (col64 y 4 + c64 y 4) / 3 := by
    have h := c64_succ y 4
    rw [show 4 + 1 = 5 from rfl] at h
    exact h
  have hu2 : col64 y 2 = d 2 y + d 0 y := col64_two y
  have hc2 : c64 y 2 = 0 := c64_two y
  have hd2 := digit_mul_sixty_four_two y
  have hd3 := digit_mul_sixty_four_succ y 0
  have hd4 := digit_mul_sixty_four_succ y 1
  simp only [Nat.zero_add] at hd3
  rw [show 1 + 3 = 4 from rfl, show 1 + 1 = 2 from rfl] at hd4
  have hY2 : d 2 (64 * y) ≠ 2 := hY 2
  have hY3 : d 3 (64 * y) ≠ 2 := hY 3
  have hY4 : d 4 (64 * y) ≠ 2 := hY 4
  have hl2 : d 2 y ≤ 1 := hl 2 (by omega)
  have hl3 : d 3 y ≤ 1 := hl 3 (by omega)
  have hl4 : d 4 y ≤ 1 := hl 4 (by omega)
  omega

/-- THE FORCED PATTERN, INDUCTION STEP.  If y and 64 * y are quiet and the block of digits
(n, n+1, n+2, n+3, n+4) = (1, 0, 0, 1, 0) comes with the carries 0 into column n + 2 and n + 5
and 1 into column n + 4, then the next block (n+3, ..., n+7) = (1, 0, 0, 1, 0) comes with the
carries 0 into column n + 5 and n + 8 and 1 into column n + 7. -/
theorem force64_step (y n : Nat) (hy : quiet y) (hY : quiet (64 * y))
    (_h0 : d n y = 1) (_h1 : d (n + 1) y = 0) (h2 : d (n + 2) y = 0) (_hc2 : c64 y (n + 2) = 0)
    (h3 : d (n + 3) y = 1) (_hc4 : c64 y (n + 4) = 1) (h4 : d (n + 4) y = 0) (hc5 : c64 y (n + 5) = 0) :
    d (n + 3) y = 1 ∧ d (n + 4) y = 0 ∧ d (n + 5) y = 0 ∧ c64 y (n + 5) = 0 ∧
      d (n + 6) y = 1 ∧ c64 y (n + 7) = 1 ∧ d (n + 7) y = 0 ∧ c64 y (n + 8) = 0 := by
  have hl : ∀ k, d k y ≤ 1 := by
    intro k
    have := hy k
    have := R1B.digit_lt k y
    omega
  have hu5 : col64 y (n + 5) = d (n + 5) y + d (n + 3) y + 2 * d (n + 2) y := by
    have h := col64_succ y (n + 2)
    rw [show n + 2 + 3 = n + 5 from by omega, show n + 2 + 1 = n + 3 from by omega] at h
    exact h
  have hu6 : col64 y (n + 6) = d (n + 6) y + d (n + 4) y + 2 * d (n + 3) y := by
    have h := col64_succ y (n + 3)
    rw [show n + 3 + 3 = n + 6 from by omega, show n + 3 + 1 = n + 4 from by omega] at h
    exact h
  have hu7 : col64 y (n + 7) = d (n + 7) y + d (n + 5) y + 2 * d (n + 4) y := by
    have h := col64_succ y (n + 4)
    rw [show n + 4 + 3 = n + 7 from by omega, show n + 4 + 1 = n + 5 from by omega] at h
    exact h
  have hc6 : c64 y (n + 6) = (col64 y (n + 5) + c64 y (n + 5)) / 3 := by
    have h := c64_succ y (n + 5)
    rw [show n + 5 + 1 = n + 6 from by omega] at h
    exact h
  have hc7 : c64 y (n + 7) = (col64 y (n + 6) + c64 y (n + 6)) / 3 := by
    have h := c64_succ y (n + 6)
    rw [show n + 6 + 1 = n + 7 from by omega] at h
    exact h
  have hc8 : c64 y (n + 8) = (col64 y (n + 7) + c64 y (n + 7)) / 3 := by
    have h := c64_succ y (n + 7)
    rw [show n + 7 + 1 = n + 8 from by omega] at h
    exact h
  have hd5 : d (n + 5) (64 * y) = (d (n + 5) y + d (n + 3) y + 2 * d (n + 2) y + c64 y (n + 5)) % 3 := by
    have h := digit_mul_sixty_four_succ y (n + 2)
    rw [show n + 2 + 3 = n + 5 from by omega, show n + 2 + 1 = n + 3 from by omega] at h
    exact h
  have hd6 : d (n + 6) (64 * y) = (d (n + 6) y + d (n + 4) y + 2 * d (n + 3) y + c64 y (n + 6)) % 3 := by
    have h := digit_mul_sixty_four_succ y (n + 3)
    rw [show n + 3 + 3 = n + 6 from by omega, show n + 3 + 1 = n + 4 from by omega] at h
    exact h
  have hd7 : d (n + 7) (64 * y) = (d (n + 7) y + d (n + 5) y + 2 * d (n + 4) y + c64 y (n + 7)) % 3 := by
    have h := digit_mul_sixty_four_succ y (n + 4)
    rw [show n + 4 + 3 = n + 7 from by omega, show n + 4 + 1 = n + 5 from by omega] at h
    exact h
  have hY5 : d (n + 5) (64 * y) ≠ 2 := hY (n + 5)
  have hY6 : d (n + 6) (64 * y) ≠ 2 := hY (n + 6)
  have hY7 : d (n + 7) (64 * y) ≠ 2 := hY (n + 7)
  have hl5 : d (n + 5) y ≤ 1 := hl (n + 5)
  have hl6 : d (n + 6) y ≤ 1 := hl (n + 6)
  have hl7 : d (n + 7) y ≤ 1 := hl (n + 7)
  omega

/-- THE FORCED PATTERN.  If y and 64 * y are quiet and the digits of y start with 1, 0, then
every column 3 k carries 1 and the columns 3 k + 1, 3 k + 2 carry 0. -/
theorem force64_all (y : Nat) (hy : quiet y) (hY : quiet (64 * y)) (h0 : d 0 y = 1) (h1 : d 1 y = 0) :
    ∀ k, d (3 * k) y = 1 ∧ d (3 * k + 1) y = 0 ∧ d (3 * k + 2) y = 0 ∧ c64 y (3 * k + 2) = 0 ∧
      d (3 * k + 3) y = 1 ∧ c64 y (3 * k + 4) = 1 ∧ d (3 * k + 4) y = 0 ∧ c64 y (3 * k + 5) = 0 := by
  intro k
  induction k with
  | zero => exact force64_zero y hy hY h0 h1
  | succ k ih =>
    obtain ⟨h0, h1, h2, hc2, h3, hc4, h4, hc5⟩ := ih
    exact force64_step y (3 * k) hy hY h0 h1 h2 hc2 h3 hc4 h4 hc5

/-- THE FORCED PATTERN MAKES 64 * y LOUD.  For quiet y whose digits start with 1, 0, the number
64 * y carries a digit 2. -/
theorem sixty_four_loud_of_ten (y : Nat) (hy : quiet y) (h0 : d 0 y = 1) (h1 : d 1 y = 0) :
    ¬ quiet (64 * y) := by
  intro hY
  have hall := force64_all y hy hY h0 h1
  have hm : y % 3 = 1 := by
    rw [← R1B.digit_zero]
    exact h0
  have hpos : 0 < y := by omega
  obtain ⟨t, ht1, htvan⟩ := top_column y hy hpos
  have h := (hall (t + 1)).1
  rw [htvan (3 * (t + 1)) (by omega)] at h
  omega

/-- DISTANCE-3 LAW.  If 4 ^ K is quiet and K ≡ 0 (mod 3), then 4 ^ (K + 3) is loud. -/
theorem loud_succ_three (K : Nat) (hK : K % 3 = 0) (hq : quiet (4 ^ K)) : ¬ quiet (4 ^ (K + 3)) := by
  have hp : 4 ^ (K + 3) = 64 * 4 ^ K := by
    rw [Nat.pow_add, show (4 : Nat) ^ 3 = 64 from rfl]
    nring
  rw [hp]
  have hm : 4 ^ K % 9 = 1 := by
    rw [show K = 3 * (K / 3) from by omega]
    exact R2B.four_pow_3q_mod9 (K / 3)
  have h1 : d 1 (4 ^ K) = 0 := by
    have hd : d 1 (4 ^ K) = 4 ^ K / 3 % 3 := rfl
    rw [hd]
    omega
  exact sixty_four_loud_of_ten (4 ^ K) hq (digit_zero_pow4 K) h1

/-! ### 4. Consequences for the survivor tree -/

/-- No level n + 3 of the survivor tree holds three consecutive integers: one of them is
≡ 2 (mod 3), and for such an exponent column 1 of 4 ^ r carries the digit 2 (`rung_two`). -/
theorem no_three_survivors (n r : Nat) :
    ¬ (r ∈ surv (n + 3) ∧ r + 1 ∈ surv (n + 3) ∧ r + 2 ∈ surv (n + 3)) := by
  rintro ⟨h0, h1, h2⟩
  have hcol : ∀ k, k ∈ surv (n + 3) → d 1 (4 ^ k) ≠ 2 := by
    intro k hk
    exact ((surv_mem (n + 2) k).mp hk).2 1 (by omega)
  rcases Nat.lt_or_ge (r % 3) 2 with hlt | hge
  · by_cases hr : r % 3 = 0
    · exact hcol (r + 2) h2 (rung_two (r + 2) (by omega))
    · exact hcol (r + 1) h1 (rung_two (r + 1) (by omega))
  · exact hcol r h0 (rung_two r (by omega))

/-- TOP DIGIT OF A WINDOW.  If the digits of y and of 16 * y in columns ≤ m + 1 avoid 2 and
column 0 of y carries 1, then column m or column m + 1 of y carries 1. -/
theorem top_digit (y m : Nat) (hy : ∀ j, j ≤ m + 1 → d j y ≠ 2) (hY : ∀ j, j ≤ m + 1 → d j (16 * y) ≠ 2)
    (h0 : d 0 y = 1) : d m y = 1 ∨ d (m + 1) y = 1 := by
  have hex : ∃ N, ∀ j, N ≤ j → j ≤ m + 1 → d j y = 0 := ⟨m + 2, fun j hj hjm => absurd hjm (by omega)⟩
  obtain ⟨N, hN, hmin⟩ := R1A.nat_least_witness (p := fun N => ∀ j, N ≤ j → j ≤ m + 1 → d j y = 0) hex
  have hN0 : N ≠ 0 := by
    intro h0'
    subst h0'
    have hz : d 0 y = 0 := hN 0 (Nat.zero_le 0) (Nat.zero_le _)
    omega
  obtain ⟨t, rfl⟩ : ∃ t, N = t + 1 := Nat.exists_eq_succ_of_ne_zero hN0
  have hfail : ¬ (∀ j, t ≤ j → j ≤ m + 1 → d j y = 0) := by
    intro hc
    have := hmin t hc
    omega
  have hexj : ∃ j, t ≤ j ∧ j ≤ m + 1 ∧ d j y ≠ 0 := by
    apply Classical.byContradiction
    intro hc
    refine hfail (fun j hj hjm => ?_)
    by_cases hdj : d j y = 0
    · exact hdj
    · exact absurd ⟨j, hj, hjm, hdj⟩ hc
  obtain ⟨j, hjt, hjm, hne⟩ := hexj
  have hjlt : ¬ (t + 1 ≤ j) := fun hle => hne (hN j hle hjm)
  have hjt' : j = t := by omega
  have ht1 : d t y = 1 := by
    have hne' : d t y ≠ 0 := hjt' ▸ hne
    have hlt : d t y < 3 := R1B.digit_lt t y
    have hq : d t y ≠ 2 := hy t (by omega)
    omega
  by_cases htw : t + 2 ≤ m + 1
  · exfalso
    have hc : c16 y (t + 2) ≤ 1 :=
      trCar_le_one col16 y (t + 2) (fun k hk => col16_le_four_window y (m + 1) k hy (by omega))
    have h2 : d (t + 1) y = 0 := hN (t + 1) (Nat.le_refl _) (by omega)
    have h3 : d (t + 2) y = 0 := hN (t + 2) (by omega) (by omega)
    rcases loud_above_lone_one y t (fun j hj => hy j (by omega)) hc ht1 h2 h3 with h | h
    · exact hY (t + 1) (by omega) h
    · exact hY (t + 2) (by omega) h
  · have htle : t ≤ m + 1 := by
      rcases Nat.lt_or_ge (m + 1) t with hlt | hge
      · exfalso
        exact hfail (fun j hj hjm => absurd hjm (by omega))
      · exact hge
    by_cases htp : t = m
    · left
      rw [← htp]
      exact ht1
    · right
      have hte : t = m + 1 := by omega
      rw [← hte]
      exact ht1

/-- TWO SURVIVORS AT DISTANCE 2.  If r and r + 2 both lie in level n + 3 of the survivor tree
(so 4 ^ r, 4 ^ (r + 1) and 4 ^ (r + 2) = 16 · 4 ^ r have no digit 2 below column n + 3), then
4 ^ r carries the digit 1 in column n + 1 or in column n + 2. -/
theorem surv_gap_two (n r : Nat) (h1 : r ∈ surv (n + 3)) (h2 : r + 2 ∈ surv (n + 3)) :
    d (n + 1) (4 ^ r) = 1 ∨ d (n + 2) (4 ^ r) = 1 := by
  have hy : ∀ j, j ≤ n + 2 → d j (4 ^ r) ≠ 2 := fun j hj => ((surv_mem (n + 2) r).mp h1).2 j (by omega)
  have hp : 4 ^ (r + 2) = 16 * 4 ^ r := by
    rw [Nat.pow_add, show (4 : Nat) ^ 2 = 16 from rfl]
    nring
  have hY : ∀ j, j ≤ n + 2 → d j (16 * 4 ^ r) ≠ 2 := by
    intro j hj
    rw [← hp]
    exact ((surv_mem (n + 2) (r + 2)).mp h2).2 j (by omega)
  exact top_digit (4 ^ r) (n + 1) hy hY (digit_zero_pow4 r)

/-! ### 5. Receipts by kernel evaluation -/

/-- Receipt: 16 * 0 is quiet (the only quiet y with quiet 16 * y). -/
theorem sixteen_zero_quiet : quiet (16 * 0) := by
  rw [Nat.mul_zero]
  exact quiet_zero

/-- Receipt: 16 = 121₃ is loud (column 1). -/
theorem sixteen_one_loud : ¬ quiet (16 * 1) := fun h => h 1 (by decide)

/-- Receipt: 16 · 4 = 64 = 2101₃ is loud (column 3). -/
theorem sixteen_four_loud : ¬ quiet (16 * 4) := fun h => h 3 (by decide)

/-- Receipt: 64 = 2101₃ is loud (column 3). -/
theorem sixty_four_one_loud : ¬ quiet (64 * 1) := fun h => h 3 (by decide)

/-- Receipt: 64 · 4 = 256 = 100111₃ is quiet. -/
theorem sixty_four_four_quiet : quiet (64 * 4) := by
  have h : (64 : Nat) * 4 = 256 := by decide
  rw [h]
  refine R1A.quiet_of_lt (show 256 < 3 ^ 7 by decide) ?_
  decide

/-- The receipt for one y as a Boolean: y has a digit 2 below column 9, or 16 * y is quiet
below column 9 exactly when y = 0. -/
def quiet16_check (y : Nat) : Bool :=
  !((List.range 9).all (fun p => d p y != 2)) ||
    ((List.range 9).all (fun p => d p (16 * y) != 2)) == decide (y = 0)

/-- Receipt for the rigidity theorem: for every y < 501 with no digit 2 below column 9
(16 · y < 3 ^ 9), the digits of 16 * y below column 9 avoid 2 exactly when y = 0.  The range
is covered by four blocks of 125 or 126 values. -/
theorem sixteen_instances :
    ((List.range 125).all quiet16_check) && ((List.range 125).all (fun y => quiet16_check (y + 125))) &&
      ((List.range 125).all (fun y => quiet16_check (y + 250))) &&
      ((List.range 126).all (fun y => quiet16_check (y + 375))) = true := by
  decide

/-- Receipt for the multiplier 64: for quiet y < 100 (64 · y < 3 ^ 8), the digits of 64 * y below
column 8 avoid 2 exactly for y ∈ {0, 4, 12, 36}. -/
theorem sixty_four_instances : ∀ y, y < 100 → (∀ p, p < 5 → d p y ≠ 2) →
    ((∀ p, p < 8 → d p (64 * y) ≠ 2) ↔ (y = 0 ∨ y = 4 ∨ y = 12 ∨ y = 36)) := by
  decide

/-! ### Audit: axioms of every theorem in this file -/
#print axioms trCar_succ
#print axioms trAcc_succ
#print axioms trDig_lt
#print axioms trAcc_lt
#print axioms trDig_trAcc
#print axioms trAcc_shift
#print axioms digit_of_decomp
#print axioms trCar_le_one
#print axioms E16_zero
#print axioms c16_succ
#print axioms e16_def
#print axioms E16_succ
#print axioms col16_two
#print axioms sixteen_decomp
#print axioms sixteen_split
#print axioms digit_mul_sixteen
#print axioms digit_mul_sixteen_zero
#print axioms digit_mul_sixteen_one
#print axioms digit_mul_sixteen_two
#print axioms c16_succ_two
#print axioms c16_one
#print axioms c16_two
#print axioms col16_le_four_window
#print axioms c16_le_one
#print axioms loud_above_lone_one
#print axioms lt_three_pow_self
#print axioms exists_digit
#print axioms top_column
#print axioms quiet_zero
#print axioms sixteen_quiet_iff_zero
#print axioms sixteen_window_iff
#print axioms no_gap_two_powers
#print axioms three_powers_false
#print axioms E64_zero
#print axioms c64_succ
#print axioms e64_def
#print axioms E64_succ
#print axioms col64_two
#print axioms col64_succ
#print axioms sixty_four_decomp
#print axioms sixty_four_split
#print axioms digit_mul_sixty_four
#print axioms digit_mul_sixty_four_zero
#print axioms c64_one
#print axioms c64_two
#print axioms digit_mul_sixty_four_one
#print axioms digit_mul_sixty_four_two
#print axioms c64_three
#print axioms digit_mul_sixty_four_succ
#print axioms c64_succ_three
#print axioms col64_le_four_window
#print axioms c64_le_one
#print axioms force64_zero
#print axioms force64_step
#print axioms force64_all
#print axioms sixty_four_loud_of_ten
#print axioms loud_succ_three
#print axioms no_three_survivors
#print axioms top_digit
#print axioms surv_gap_two
#print axioms sixteen_zero_quiet
#print axioms sixteen_one_loud
#print axioms sixteen_four_loud
#print axioms sixty_four_one_loud
#print axioms sixty_four_four_quiet
#print axioms sixteen_instances
#print axioms sixty_four_instances

end R4C
