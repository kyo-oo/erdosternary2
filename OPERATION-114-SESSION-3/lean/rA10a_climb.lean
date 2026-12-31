/-
rA10a_climb.lean — SELECTOR ROUND r10a — THE THIRD-WAVE CLIMB OF THE MONOLITH IN CORE LEAN
(Operation 114, session 3).

FILE NAME.  The seat's module was announced as `r10a_climb.lean`.  Under the lane's `sort`
the character `0` precedes every letter, so `r10a_climb.lean` is compiled right after
`quiet_tree.lean`, before `r1a_roof.lean`, and it could import none of the round files
(`R1B`, `R1D`, `R3A`, `R8C`).  The module is therefore named `rA10a_climb.lean`: the capital
`A` sorts after every digit and before `residue_kills.lean`, so the file is compiled after
every module of rounds 1–9 and imports only modules sorting before it.

Lean 4.33.0-rc2 core only (imports `spine`, `r1a_roof`, `r1b_runs`, `r1d_statement`,
`r3a_descent`, `r7a_generator`, `r8c_omegatail`).  No placeholders, no new axioms, no
kernel-bypass tactics, no `exponentiation.threshold` option (the kernel receipts evaluate
`4 ^ K` for K < 200 only, below the default threshold 256).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed (the monolith's
`digit3 x p`).  The monolith's objects (GSTCanonicalTailStateIso.lean):
  carry4 N p   := (4 * (N % 3 ^ p)) / 3 ^ p      the carry of 4 * N at column p
  HappyCell C d := d = 2 ∧ (C = 0 ∨ C = 3)
  four_power_happy_climb := ∀ K ≥ 8, ∃ p ≥ 3, HappyCell (carry4 (4 ^ K) p) (digit3 (4 ^ K) p)

Contents.
  Part 1 — the carry law.  `carry4` is the schoolbook carry of the multiplication of N by 4:
  the exact digit law `d p (4 * N) = (d p N + carry4 N p) % 3` (`digit_mul_four_carry`), the
  transducer step `carry4 N (p + 1) = (carry4 N p + 4 * d p N) / 3` (`carry4_succ`, the
  monolith's `gstCarry_forward_exact`), the bound `carry4 N p ≤ 3`, the value on a quiet
  prefix (`carry4 N p = d (p - 1) N`, at most 1; `carry4_of_quiet_prefix`), the two Happy
  carries in terms of the prefix, and the link with the lane's multiplication law
  `R1B.digit_mul_four`.  A Happy cell is exactly a digit 2 shared by N and 4 * N
  (`happy_iff_shared_digit`); `happy_cell_two_iff` reads it off the digit below the column
  and the carry two columns below (a digit 1 below forbids it: `not_happy_of_one_below`).
  Part 2 — the climb.  `Climb` is the monolith's `four_power_happy_climb`.  Proved:
  `climb_of_lowest_two` (every exponent whose lowest nonzero ternary digit is a 2 in a column
  ≥ 2 owns a Happy cell, at the column of that digit plus one) and
  `climb_of_carry_zero_at_first_digit_two` (every exponent whose first digit 2 sits at a column
  ≥ 3 with carry 0 climbs).
  NOT proved (open, see `climb_of_even` below): the implication from the even-exponent
  statement to the climb for every exponent.  It is verified for every K < 3 ^ 12 by exact
  arithmetic (`../scripts/r10a_check.py`) and for 8 ≤ K < 200 in the kernel
  (`happy_first_two`).
  Part 3 — the identification.  `EvenLoud` (the monolith's even-exponent statement
  `∀ K ≥ 8, noTernaryTwo (4 ^ K) = false`) is equivalent to `R1D.Gate` and to `R8C.TailF`
  (`even_iff_gate`, `even_iff_tailF`: the lane's port of the monolith's
  `erdos_even_conjecture_iff_tailF`).  From the climb follow `R1D.Gate`, `EvenLoud`,
  `R8C.TailF` and `R1D.ErdosTernary2` (`gate_of_climb`, `even_of_climb`, `tailF_of_climb`,
  `erdos_ternary_2_of_climb`: the monolith's `hTailF`, `even_conjecture_of_climb`).
  `climb_iff_gate` and `climb_iff_tailF` are proved under the single open hypothesis
  `climb_of_even_statement`; the receipts show that the climb fails at K = 5, 6, 7, which is
  why it ranges over K ≥ 8 while the gate ranges over K ≥ 5.
  Part 4 — receipts: the kernel search `happyUp`, the Happy column of 4 ^ K for 8 ≤ K < 200
  (`happy_kernel_200`, `happy_first_two`), the exponents 5, 6, 7 (`loud_five_six_seven`,
  `happy_five_six_seven`, `no_happy_seven`).

Refuted forms (exact arithmetic, `../scripts/r10a_check.py`):
  * "d (p + 1) (4 * N) = (d (p + 1) N + d p N + carry4 N (p + 1)) % 3" — false; smallest
    counterexample N = 1, p = 0: the left side is d 1 4 = 1 (4 = 11₃), the right side
    (0 + 1 + 1) % 3 = 2.  The exact law is `digit_mul_four_carry`.
  * "∀ K, 5 ≤ K → ∃ p, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K))" — false; smallest
    counterexample K = 5: 4 ^ 5 = 1101221₃ owns one Happy cell, at column 2.  K = 6 likewise
    (4 ^ 6 = 121212201₃, Happy at column 2 only) and K = 7 owns none (4 ^ 7 = 2111102111₃).
  * "every loud N owns a Happy cell" — false; smallest counterexample N = 7 = 21₃ (its digit 2
    in column 1 has carry 1).
  * "the first digit 2 of 4 ^ K is Happy" — false in general (first counterexample K = 2:
    4 ^ 2 = 121₃, the digit 2 of column 1 has carry 1); below 3 ^ 12 the first digit-2 column
    is Happy for 33.33 % of the exponents (177173 of 531436).
  * "a digit 2 preceded by a digit 2 is Happy" — false; smallest counterexample N = 8 = 22₃
    (the digit 2 of column 0 has carry 0, so the carry into column 1 is 2).
-/

import spine
import r1a_roof
import r1b_runs
import r1d_statement
import r3a_descent
import r7a_generator
import r8c_omegatail

-- The kernel receipt `happy_kernel_200` nests 192 bounded-quantifier steps of 38 columns each;
-- the recursion depth of the evaluator is raised accordingly (no rule of inference changes).
set_option maxRecDepth 4096

namespace R10A

/-! ### 0. The objects of the monolith -/

/-- `carry4 N p`: the carry of the product `4 * N` at column `p` — four times the prefix of
`N` below column `p`, divided by `3 ^ p` (the monolith's `carry4` and `gstCarry`). -/
def carry4 (N p : Nat) : Nat := (4 * (N % 3 ^ p)) / 3 ^ p

/-- `HappyCell C d`: a digit `2` in a cell whose carry is `0` or `3` (the monolith's
`HappyCell` and the complement of its `GSTBadPair`). -/
def HappyCell (C d : Nat) : Prop := d = 2 ∧ (C = 0 ∨ C = 3)

/-- THE THIRD-WAVE CLIMB (the monolith's `four_power_happy_climb`): every exponent from 8
onward owns a Happy cell of `4 ^ K` at a column at least 3. -/
def Climb : Prop := ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K))

/-- The even-exponent statement of the monolith (`∀ K ≥ 8, noTernaryTwo (4 ^ K) = false`):
every exponent from 8 onward owns a ternary digit 2. -/
def EvenLoud : Prop := ∀ K : Nat, 8 ≤ K → ∃ p : Nat, d p (4 ^ K) = 2

/-! ### 1. The carry law -/

/-- The carry is below four: four times a prefix below `3 ^ p` is below `4 * 3 ^ p`. -/
theorem carry4_lt_four (N p : Nat) : carry4 N p < 4 := by
  unfold carry4
  by_contra h
  have h4 : 4 ≤ 4 * (N % 3 ^ p) / 3 ^ p := by omega
  have hmul : 3 ^ p * 4 ≤ 3 ^ p * (4 * (N % 3 ^ p) / 3 ^ p) := Nat.mul_le_mul_left _ h4
  have hdm : 3 ^ p * (4 * (N % 3 ^ p) / 3 ^ p) + (4 * (N % 3 ^ p)) % 3 ^ p = 4 * (N % 3 ^ p) :=
    Nat.div_add_mod _ _
  have h2 : 4 * (N % 3 ^ p) < 3 ^ p * 4 := by
    rw [Nat.mul_comm (4 : Nat) (N % 3 ^ p)]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mod_lt _ (three_pow_pos p)) (Nat.le_refl 4)
  generalize hA : 3 ^ p * (4 * (N % 3 ^ p) / 3 ^ p) = A at hdm hmul
  omega

/-- THE CARRY BOUND: the carry of `4 * N` is at most three. -/
theorem carry4_le (N p : Nat) : carry4 N p ≤ 3 := by
  have := carry4_lt_four N p
  omega

/-- Column 0 has no carry. -/
theorem carry4_zero (N : Nat) : carry4 N 0 = 0 := by
  unfold carry4
  simp [Nat.pow_zero, Nat.mod_one]

/-- THE TRANSDUCER STEP (the monolith's `gstCarry_forward_exact`): the carry at column
`p + 1` is the schoolbook carry out of column `p`, `(carry + 4 * digit) / 3`. -/
theorem carry4_succ (N p : Nat) : carry4 N (p + 1) = (carry4 N p + 4 * d p N) / 3 := by
  have hp : 0 < 3 ^ p := three_pow_pos p
  have hpp : 3 ^ (p + 1) = 3 ^ p * 3 := Nat.pow_succ 3 p
  have hsplit : N % 3 ^ (p + 1) = 3 ^ p * d p N + N % 3 ^ p := R1B.mod_split N p
  have h4 : 4 * (N % 3 ^ (p + 1)) = 4 * (N % 3 ^ p) + 3 ^ p * (4 * d p N) := by
    rw [hsplit]; nring
  unfold carry4
  rw [h4, hpp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp]

/-- THE EXACT DIGIT LAW: the digit of `4 * N` in column `p` is the digit of `N` plus the
carry, modulo 3.  (`carry4 N p` is the carry INTO column `p`.) -/
theorem digit_mul_four_carry (N p : Nat) : d p (4 * N) = (d p N + carry4 N p) % 3 := by
  have hp : 0 < 3 ^ p := three_pow_pos p
  have hdm : 3 ^ p * (N / 3 ^ p) + N % 3 ^ p = N := Nat.div_add_mod N (3 ^ p)
  have h4 : 4 * N = 3 ^ p * (4 * (N / 3 ^ p)) + 4 * (N % 3 ^ p) := by
    calc 4 * N = 4 * (3 ^ p * (N / 3 ^ p) + N % 3 ^ p) := by rw [hdm]
      _ = 3 ^ p * (4 * (N / 3 ^ p)) + 4 * (N % 3 ^ p) := by nring
  have hdiv : 4 * N / 3 ^ p = 4 * (N / 3 ^ p) + 4 * (N % 3 ^ p) / 3 ^ p := by
    rw [h4, Nat.add_mul_div_left _ _ hp]
  have hm : 4 * (N / 3 ^ p) % 3 = N / 3 ^ p % 3 := by
    rw [Nat.mul_mod, show (4 : Nat) % 3 = 1 from by decide, Nat.one_mul, Nat.mod_mod]
  unfold d carry4
  rw [hdiv, Nat.add_mod_right, hm]

/-- The prefix of `N` below column `p` is a quiet number when the digits of `N` below `p`
avoid the digit 2. -/
theorem quiet_mod_of_quiet_prefix (N p : Nat) (h : ∀ q < p, d q N ≠ 2) : R1B.quiet (N % 3 ^ p) := by
  intro q
  by_cases hq : q < p
  · rw [R7A.digit_mod_window N p q hq]; exact h q hq
  · have hlt : N % 3 ^ p < 3 ^ q :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (three_pow_pos p)) (R1A.three_pow_le (show p ≤ q by omega))
    rw [R1A.digit_zero_of_lt hlt]; decide

/-- THE CARRY ON A QUIET PREFIX: if no digit of `N` below column `p` is 2, then the carry at
column `p` is at most one (the prefix is at most `(3 ^ p - 1) / 2`). -/
theorem carry4_of_quiet_prefix (N p : Nat) (h : ∀ q < p, d q N ≠ 2) : carry4 N p ≤ 1 := by
  have hb := R1B.quiet_mod_bound p (N % 3 ^ p) (quiet_mod_of_quiet_prefix N p h)
  rw [Nat.mod_mod_of_dvd (3 ^ p) N (Nat.dvd_refl _)] at hb
  by_contra hcon
  have h2 : 2 ≤ carry4 N p := by omega
  have hdm : 3 ^ p * carry4 N p + (4 * (N % 3 ^ p)) % 3 ^ p = 4 * (N % 3 ^ p) :=
    Nat.div_add_mod _ _
  have hmul : 3 ^ p * 2 ≤ 3 ^ p * carry4 N p := Nat.mul_le_mul_left _ h2
  have hrlt : (4 * (N % 3 ^ p)) % 3 ^ p < 3 ^ p := Nat.mod_lt _ (three_pow_pos p)
  generalize hA : 3 ^ p * carry4 N p = A at hdm hmul
  omega

/-- On a quiet prefix the carry into column `i + 1` is the digit of column `i`: the carry of
`4 * y` at column `i + 1` is `d i y` for a quiet `y`. -/
theorem carry4_succ_of_quiet (y : Nat) (hy : R1B.quiet y) (i : Nat) : carry4 y (i + 1) = d i y := by
  have hc := carry4_of_quiet_prefix y (i + 1) (fun q _ => hy q)
  have hl := R1B.digit_mul_four y hy i
  have hlaw := digit_mul_four_carry y (i + 1)
  have hd1 : d (i + 1) y ≤ 1 := by have := R1B.digit_lt (i + 1) y; omega
  have hd0 : d i y ≤ 1 := by have := R1B.digit_lt i y; omega
  omega

/-- THE LINK WITH THE LANE'S MULTIPLICATION LAW: `R1B.digit_mul_four` is the exact digit law
with the carry of a quiet prefix. -/
theorem digit_mul_four_of_carry (y : Nat) (hy : R1B.quiet y) (i : Nat) :
    d (i + 1) (4 * y) = d (i + 1) y + d i y := by
  rw [digit_mul_four_carry, carry4_succ_of_quiet y hy i]
  have hd1 : d (i + 1) y ≤ 1 := by have := R1B.digit_lt (i + 1) y; omega
  have hd0 : d i y ≤ 1 := by have := R1B.digit_lt i y; omega
  omega

/-- Carry zero: the fourfold prefix stays below the modulus. -/
theorem carry4_eq_zero_iff (N p : Nat) : carry4 N p = 0 ↔ 4 * (N % 3 ^ p) < 3 ^ p := by
  unfold carry4
  exact Nat.div_eq_zero_iff (three_pow_pos p)

/-- Carry three: the fourfold prefix reaches three times the modulus. -/
theorem carry4_eq_three_iff (N p : Nat) : carry4 N p = 3 ↔ 3 * 3 ^ p ≤ 4 * (N % 3 ^ p) := by
  constructor
  · intro h
    have hdm : 3 ^ p * carry4 N p + (4 * (N % 3 ^ p)) % 3 ^ p = 4 * (N % 3 ^ p) :=
      Nat.div_add_mod _ _
    rw [h] at hdm
    have hle := Nat.le_add_right (3 ^ p * 3) ((4 * (N % 3 ^ p)) % 3 ^ p)
    rw [Nat.mul_comm 3 (3 ^ p)]
    omega
  · intro h
    by_contra hcon
    have h2 : carry4 N p ≤ 2 := by omega
    have hdm : 3 ^ p * carry4 N p + (4 * (N % 3 ^ p)) % 3 ^ p = 4 * (N % 3 ^ p) :=
      Nat.div_add_mod _ _
    have hmul : 3 ^ p * carry4 N p ≤ 3 ^ p * 2 := Nat.mul_le_mul_left _ h2
    have hrlt : (4 * (N % 3 ^ p)) % 3 ^ p < 3 ^ p := Nat.mod_lt _ (three_pow_pos p)
    rw [Nat.mul_comm 3 (3 ^ p)] at h
    generalize hA : 3 ^ p * carry4 N p = A at hdm hmul
    omega

/-- A HAPPY CELL IS A SHARED DIGIT: the cell of `N` at column `p` is Happy exactly when `N`
and `4 * N` both carry the digit 2 in column `p`. -/
theorem happy_iff_shared_digit (N p : Nat) :
    HappyCell (carry4 N p) (d p N) ↔ d p N = 2 ∧ d p (4 * N) = 2 := by
  unfold HappyCell
  rw [digit_mul_four_carry]
  have hlt := carry4_lt_four N p
  constructor
  · intro h
    obtain ⟨hd, hc⟩ := h
    rw [hd] at hc ⊢
    exact ⟨rfl, by omega⟩
  · intro h
    obtain ⟨hd, hm⟩ := h
    rw [hd] at hm ⊢
    exact ⟨rfl, by omega⟩

/-- Carry three after a digit 2: the carry at `p + 1` is three exactly when the digit at `p`
is 2 and the carry at `p` is nonzero. -/
theorem carry4_succ_eq_three_iff (N p : Nat) : carry4 N (p + 1) = 3 ↔ 1 ≤ carry4 N p ∧ d p N = 2 := by
  rw [carry4_succ]
  have hlt := carry4_lt_four N p
  have hd := R1B.digit_lt p N
  omega

/-- Carry zero after a digit 0: the carry at `p + 1` is zero exactly when the digit at `p` is
zero and the carry at `p` is at most two. -/
theorem carry4_succ_eq_zero_iff (N p : Nat) : carry4 N (p + 1) = 0 ↔ carry4 N p ≤ 2 ∧ d p N = 0 := by
  rw [carry4_succ]
  have hlt := carry4_lt_four N p
  have hd := R1B.digit_lt p N
  omega

/-- Carry zero after a digit 0. -/
theorem carry4_succ_of_digit_zero (N p : Nat) (h : carry4 N p ≤ 2) (hd : d p N = 0) :
    carry4 N (p + 1) = 0 := (carry4_succ_eq_zero_iff N p).2 ⟨h, hd⟩

/-- THE DIGIT PATTERN OF A HAPPY CELL.  In a column `i + 2` carrying the digit 2 the cell is
Happy exactly in two cases: the digit below is 0 and the carry two columns below is not the
carry after a non-Happy digit 2 (so the carry into the column is 0); or the digit below is 2
and the carry two columns below is not zero with a digit 0 (so the carry into the column is
3).  A digit 1 below never gives a Happy cell (carry 1 or 2). -/
theorem happy_cell_two_iff (N i : Nat) (h : d (i + 2) N = 2) :
    HappyCell (carry4 N (i + 2)) (d (i + 2) N) ↔
      (d (i + 1) N = 0 ∧ (d i N ≠ 2 ∨ carry4 N i = 0)) ∨
        (d (i + 1) N = 2 ∧ (d i N ≠ 0 ∨ 1 ≤ carry4 N i)) := by
  unfold HappyCell
  rw [h, eq_self_iff_true, true_and]
  have h1 := carry4_succ N (i + 1)
  have h2 := carry4_succ N i
  have h3 := carry4_lt_four N i
  have h4 := R1B.digit_lt (i + 1) N
  have h5 := R1B.digit_lt i N
  omega

/-- A digit 1 in the column below forbids a Happy cell: the carry into a column is 1 or 2 after a
digit 1. -/
theorem not_happy_of_one_below (N i : Nat) (h : d (i + 2) N = 2) (h1 : d (i + 1) N = 1) :
    ¬ HappyCell (carry4 N (i + 2)) (d (i + 2) N) := by
  have hc := carry4_succ N (i + 1)
  rw [h1] at hc
  unfold HappyCell
  intro hcell
  obtain ⟨_, h0 | h3⟩ := hcell
  · rw [h0] at hc; omega
  · rw [h3] at hc; omega

/-! ### 2. The climb -/

/-- The carry at the first digit 2 is 0 or 1. -/
theorem first_two_carry (N q : Nat) (h : ∀ r < q, d r N ≠ 2) : carry4 N q = 0 ∨ carry4 N q = 1 := by
  have hc := carry4_of_quiet_prefix N q h
  omega

/-- At the first digit 2 the cell is Happy exactly when the fourfold prefix stays below the
modulus (the carry is never 3 there). -/
theorem first_two_happy_iff (N q : Nat) (h : ∀ r < q, d r N ≠ 2) (hd : d q N = 2) :
    HappyCell (carry4 N q) (d q N) ↔ 4 * (N % 3 ^ q) < 3 ^ q := by
  unfold HappyCell
  rw [hd, eq_self_iff_true, true_and, carry4_eq_zero_iff, carry4_eq_three_iff]
  have hc := carry4_of_quiet_prefix N q h
  have hdm : 3 ^ q * carry4 N q + (4 * (N % 3 ^ q)) % 3 ^ q = 4 * (N % 3 ^ q) :=
    Nat.div_add_mod _ _
  have hrlt : (4 * (N % 3 ^ q)) % 3 ^ q < 3 ^ q := Nat.mod_lt _ (three_pow_pos q)
  have hA1 : 3 ^ q * 1 ≤ 3 ^ q * carry4 N q := Nat.mul_le_mul_left _ hc
  generalize hA : 3 ^ q * carry4 N q = A at hdm hA1
  omega

/-- CLIMB OF A ZERO CARRY AT THE FIRST DIGIT 2: if the first digit 2 of `4 ^ K` sits in a
column at least 3 and has carry 0, the exponent K climbs. -/
theorem climb_of_carry_zero_at_first_digit_two (K q : Nat) (hq : 3 ≤ q) (h : ∀ r < q, d r (4 ^ K) ≠ 2)
    (hd : d q (4 ^ K) = 2) (hc : 4 * (4 ^ K % 3 ^ q) < 3 ^ q) :
    ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K)) :=
  ⟨q, hq, (first_two_happy_iff (4 ^ K) q h hd).2 hc⟩

/-- CLIMB OF THE LOWEST DIGIT 2 (from `R3A.low_digit_lift`): if the lowest nonzero ternary
digit of K is a 2 in column `j ≥ 2`, then `4 ^ K` is 1 modulo `3 ^ (j + 1)`, carries the
digit 2 in column `j + 1` and has carry 0 there: the cell is Happy. -/
theorem climb_of_lowest_two (K j : Nat) (hj : 2 ≤ j) (h : K % 3 ^ (j + 1) = 2 * 3 ^ j) :
    ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K)) := by
  have hd : d (j + 1) (4 ^ K) = 2 := R3A.low_digit_lift K j 2 (by decide) h
  have hdm : 3 ^ (j + 1) * (K / 3 ^ (j + 1)) + K % 3 ^ (j + 1) = K := Nat.div_add_mod K _
  rw [h] at hdm
  have hpp : 3 ^ (j + 1) = 3 ^ j * 3 := Nat.pow_succ 3 j
  have hdvd : 3 ^ j ∣ K :=
    ⟨2 + 3 * (K / 3 ^ (j + 1)), by
      calc 3 ^ j * (2 + 3 * (K / 3 ^ (j + 1)))
          = 3 ^ j * 2 + 3 ^ j * 3 * (K / 3 ^ (j + 1)) := by nring
        _ = 3 ^ (j + 1) * (K / 3 ^ (j + 1)) + 2 * 3 ^ j := by rw [hpp]; nring
        _ = K := hdm.symm⟩
  obtain ⟨t, ht⟩ := hdvd
  have h1 : 1 < 3 ^ (j + 1) := by
    have h3 : (3 : Nat) ^ 1 = 3 := by decide
    have := R1A.three_pow_le (show 1 ≤ j + 1 by omega)
    omega
  have hm : 4 ^ K % 3 ^ (j + 1) = 1 := by
    have hroof := R1A.roof_mod 0 t j
    rw [Nat.zero_add, Nat.pow_zero] at hroof
    calc 4 ^ K % 3 ^ (j + 1) = 4 ^ (3 ^ j * t) % 3 ^ (j + 1) := by rw [ht]
      _ = 1 % 3 ^ (j + 1) := hroof
      _ = 1 := Nat.mod_eq_of_lt h1
  have hc : carry4 (4 ^ K) (j + 1) = 0 := by
    unfold carry4
    rw [hm]
    have h4 : (4 : Nat) < 3 ^ (j + 1) := by
      have h3 : 3 ^ (3 : Nat) = 27 := by decide
      have := R1A.three_pow_le (show 3 ≤ j + 1 by omega)
      omega
    exact Nat.div_eq_of_lt h4
  exact ⟨j + 1, by omega, hd, Or.inl hc⟩

/-- THE OPEN IMPLICATION, stated as one proposition: from the even-exponent statement
follows the climb.  This is the direction `Gate → Climb` of the identification below.  It is
not proved in this file; it holds for every K < 3 ^ 12 (exact arithmetic, 531433 exponents,
`../scripts/r10a_check.py`) and in the kernel for 8 ≤ K < 200 (`happy_first_two`).  By the
gap law it says: a power `4 ^ K` (K ≥ 8) whose digit 2s are all preceded by a 1 or by "2 0"
in the columns from 3 on has no digit 2 at all. -/
def ClimbOfEven : Prop := EvenLoud → Climb

/-! ### 3. The identification with the gate and the tail -/

/-- Receipt: the exponents 5, 6 and 7 own a ternary digit 2 (in column 2). -/
theorem loud_five_six_seven :
    d 2 (4 ^ 5) = 2 ∧ d 2 (4 ^ 6) = 2 ∧ d 2 (4 ^ 7) = 2 := by
  decide

/-- FROM THE CLIMB TO THE GATE: every exponent from 5 on is loud — from the climb above 8,
from the lane's base receipt `R8C.base_500` below. -/
theorem gate_of_climb (h : Climb) : R1D.Gate := by
  intro K hK
  by_cases h8 : 8 ≤ K
  · obtain ⟨p, _, hd, _⟩ := h K h8
    exact R1D.loud_of_digit hd
  · exact R8C.base_500 K hK (by omega)

/-- From the climb to the even-exponent statement. -/
theorem even_of_climb (h : Climb) : EvenLoud := by
  intro K hK
  obtain ⟨p, _, hd, _⟩ := h K hK
  exact ⟨p, hd⟩

/-- THE EVEN-EXPONENT STATEMENT IS THE GATE (the lane's form of the monolith's
`erdos_even_conjecture_iff_tailF`): `∀ K ≥ 8, 4 ^ K is loud` holds exactly when the gate
holds; the exponents 5, 6, 7 are loud by receipt. -/
theorem even_iff_gate : EvenLoud ↔ R1D.Gate := by
  constructor
  · intro h K hK
    by_cases h8 : 8 ≤ K
    · obtain ⟨p, hd⟩ := h K h8
      exact R1D.loud_of_digit hd
    · have h567 : K = 5 ∨ K = 6 ∨ K = 7 := by omega
      rcases h567 with rfl | rfl | rfl
      · exact R1D.loud_of_digit loud_five_six_seven.1
      · exact R1D.loud_of_digit loud_five_six_seven.2.1
      · exact R1D.loud_of_digit loud_five_six_seven.2.2
  · intro h K hK
    exact R1D.exists_digit_of_not_quiet (4 ^ K) (h K (by omega))

/-- The even-exponent statement is the monolith's residual input. -/
theorem even_iff_tailF : EvenLoud ↔ R8C.TailF := even_iff_gate.trans R8C.tailF_iff_gate.symm

/-- THE MONOLITH'S `hTailF` IN CORE TERMS: from the climb follows the omega-shadow wave tail. -/
theorem tailF_of_climb (h : Climb) : R8C.TailF := R8C.tailF_of_gate (gate_of_climb h)

/-- THE MONOLITH'S `even_conjecture_of_climb`: from the climb follows the even-exponent
statement. -/
theorem even_conjecture_of_climb (h : Climb) : EvenLoud := even_of_climb h

/-- From the climb follows the monolith's theorem. -/
theorem erdos_ternary_2_of_climb (h : Climb) : R1D.ErdosTernary2 :=
  R1D.erdos_ternary_2_of_gate (gate_of_climb h)

/-- THE IDENTIFICATION OF THE CLIMB WITH THE GATE, under the single open hypothesis
`ClimbOfEven`: the monolith's last named primitive holds exactly when the gate holds. -/
theorem climb_iff_gate (hOpen : ClimbOfEven) : Climb ↔ R1D.Gate :=
  ⟨gate_of_climb, fun hg => hOpen (even_iff_gate.2 hg)⟩

/-- THE IDENTIFICATION OF THE CLIMB WITH THE TAIL, under the same hypothesis. -/
theorem climb_iff_tailF (hOpen : ClimbOfEven) : Climb ↔ R8C.TailF :=
  ⟨tailF_of_climb, fun ht => hOpen (even_iff_tailF.2 ht)⟩

/-! ### 4. Receipts -/

/-- THE SEARCH.  `happyUp K s c` scans the `c` columns `s, s + 1, …, s + c - 1` of `4 ^ K`
from below and returns the first one whose cell is Happy (`some p`); it returns `none` when
none of them does. -/
def happyUp (K : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | s, c + 1 => if HappyCell (carry4 (4 ^ K) s) (d s (4 ^ K)) then some s else happyUp K (s + 1) c

/-- SPECIFICATION OF A HIT.  If `happyUp K s c` returns `some p`, then `p` lies in the search
range and the cell of `4 ^ K` at `p` is Happy. -/
theorem happyUp_some (K : Nat) : ∀ (c s p : Nat), happyUp K s c = some p →
    s ≤ p ∧ p < s + c ∧ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K)) := by
  intro c
  induction c with
  | zero =>
      intro s p h
      rw [happyUp] at h
      simp at h
  | succ c ih =>
      intro s p h
      rw [happyUp] at h
      by_cases hh : HappyCell (carry4 (4 ^ K) s) (d s (4 ^ K))
      · rw [if_pos hh] at h
        cases h
        exact ⟨Nat.le_refl _, by omega, hh⟩
      · rw [if_neg hh] at h
        obtain ⟨h1, h2, h3⟩ := ih (s + 1) p h
        exact ⟨by omega, by omega, h3⟩

/-- SPECIFICATION OF A MISS.  If `happyUp K s c` returns `none`, no column `q` with
`s ≤ q < s + c` carries a Happy cell. -/
theorem happyUp_none (K : Nat) : ∀ (c s : Nat), happyUp K s c = none →
    ∀ q, s ≤ q → q < s + c → ¬ HappyCell (carry4 (4 ^ K) q) (d q (4 ^ K)) := by
  intro c
  induction c with
  | zero =>
      intro s _ q _ hq
      omega
  | succ c ih =>
      intro s h q hs hq
      rw [happyUp] at h
      by_cases hh : HappyCell (carry4 (4 ^ K) s) (d s (4 ^ K))
      · rw [if_pos hh] at h
        simp at h
      · rw [if_neg hh] at h
        by_cases hqs : s = q
        · rw [← hqs]
          exact hh
        · exact ih (s + 1) h q (by omega) (by omega)

/-- A successful search returns a column. -/
theorem happyUp_isSome (K s c : Nat) (h : (happyUp K s c).isSome = true) :
    ∃ p, happyUp K s c = some p := by
  cases hf : happyUp K s c with
  | none => rw [hf] at h; simp at h
  | some p => exact ⟨p, rfl⟩

/-- KERNEL RECEIPT (192 exponents): for every 8 ≤ K < 200 the search for a Happy cell of
`4 ^ K` in the columns 3..40 finds one. -/
theorem happy_kernel_200 : ∀ K, 8 ≤ K → K < 200 → (happyUp K 3 38).isSome = true := by
  decide

/-- KERNEL RECEIPT: for every 8 ≤ K < 200 the power `4 ^ K` owns a Happy cell in a column
between 3 and 40. -/
theorem happy_first_two : ∀ K, 8 ≤ K → K < 200 →
    ∃ p, 3 ≤ p ∧ p ≤ 40 ∧ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K)) := by
  intro K hK h200
  obtain ⟨p, hp⟩ := happyUp_isSome K 3 38 (happy_kernel_200 K hK h200)
  obtain ⟨h1, h2, h3⟩ := happyUp_some K 38 3 p hp
  exact ⟨p, h1, by omega, h3⟩

/-- KERNEL RECEIPT: `4 ^ 5` and `4 ^ 6` own their only Happy cell in column 2 and `4 ^ 7`
owns none; so the climb cannot start below 8 (the digit 2 of column 2 is loud). -/
theorem happy_five_six_seven :
    (∀ p, p < 11 → (HappyCell (carry4 (4 ^ 5) p) (d p (4 ^ 5)) ↔ p = 2)) ∧
      (∀ p, p < 11 → (HappyCell (carry4 (4 ^ 6) p) (d p (4 ^ 6)) ↔ p = 2)) ∧
      (∀ p, p < 11 → ¬ HappyCell (carry4 (4 ^ 7) p) (d p (4 ^ 7))) := by
  decide

/-- The exponent 7 owns no Happy cell at all: `4 ^ 7 = 2111102111₃` has 10 digits, and every
column from 10 on carries the digit 0. -/
theorem no_happy_seven : ∀ p, ¬ HappyCell (carry4 (4 ^ 7) p) (d p (4 ^ 7)) := by
  intro p
  by_cases hp : p < 11
  · exact happy_five_six_seven.2.2 p hp
  · have hlt : 4 ^ 7 < 3 ^ 10 := by decide
    have h0 : d p (4 ^ 7) = 0 := R1A.digits_above_of_lt hlt (by omega)
    unfold HappyCell
    intro hcell
    obtain ⟨hd, _⟩ := hcell
    rw [h0] at hd
    decide

#print axioms carry4_lt_four
#print axioms carry4_le
#print axioms carry4_zero
#print axioms carry4_succ
#print axioms digit_mul_four_carry
#print axioms carry4_of_quiet_prefix
#print axioms carry4_succ_of_quiet
#print axioms digit_mul_four_of_carry
#print axioms carry4_eq_zero_iff
#print axioms carry4_eq_three_iff
#print axioms happy_iff_shared_digit
#print axioms carry4_succ_eq_three_iff
#print axioms carry4_succ_eq_zero_iff
#print axioms carry4_succ_of_digit_zero
#print axioms happy_cell_two_iff
#print axioms not_happy_of_one_below
#print axioms first_two_carry
#print axioms first_two_happy_iff
#print axioms climb_of_carry_zero_at_first_digit_two
#print axioms climb_of_lowest_two
#print axioms gate_of_climb
#print axioms even_of_climb
#print axioms even_iff_gate
#print axioms even_iff_tailF
#print axioms tailF_of_climb
#print axioms even_conjecture_of_climb
#print axioms erdos_ternary_2_of_climb
#print axioms climb_iff_gate
#print axioms climb_iff_tailF
#print axioms happyUp_some
#print axioms happyUp_none
#print axioms happyUp_isSome
#print axioms happy_kernel_200
#print axioms happy_first_two
#print axioms loud_five_six_seven
#print axioms happy_five_six_seven
#print axioms no_happy_seven

end R10A
