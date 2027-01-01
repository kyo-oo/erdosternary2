/-
rA19a_quietarith.lean — SELECTOR ROUND r19a — THE ARITHMETIC OF QUIET NUMBERS: UNIVERSAL CLOSURE LAWS
(Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports the lane modules `spine`, `quiet_tree`, `r1a_roof`, `r1b_runs`,
`r1d_statement`, `r4b_phi`, `r4c_transducers`, `r6c_cube`, `r7a_generator`, `rA10a_climb`,
`rA11a_ustar`, `rA15d_adjacent`).  Every statement is unconditional; the only hypotheses are the
mathematical ones written in each statement.  No placeholders, no new axioms, no kernel-bypass
tactics; the only option is the heartbeat budget; kernel evaluation only on fixed constants.

Digit convention (as in spine.lean and certificate.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.
`quiet x` : no ternary digit of x equals 2 (the predicate `quiet` of certificate.lean, in this
namespace; `quiet_iff_r1d` is the dictionary with `R1D.quiet`).

Every law was checked with exact arithmetic before it was proved (../scripts/r19a_check.py).

Contents.
  1. `quiet_two_mul`: for quiet x the number 2 * x is quiet exactly when x = 0 (the lowest trit 1
     of x becomes a 2; no carry reaches it).
  2. `add_digit`, `quiet_add_iff`: the sum of two quiet numbers never carries; it is quiet exactly
     when no column carries the digit 1 in both summands.
  3. `quiet_square_iff`: for quiet x the square x * x is quiet exactly when x = 0 or x is a power
     of 3 (`square_digit_two`: the two lowest trits 1 of x, in columns a₀ < a₁, force the digit 2
     into column a₀ + a₁ of x²).
  4. The odd/even receipts: `odd_even_exponents`, `quiet_square_root`, `erdos_iff_not_quiet`,
     `no_two_consecutive_quiet_powers`, `no_quiet_double_of_power`.
  5. The product law: `mul_digit` (the exact digit law of a product through its raw column sums
     and carries), `quiet_mul_of_distinct_sums`, `two_pairs_kill`, `least_double_digit`, and the
     difference form `pairs_le_one_iff_no_shared`.
  6. `quiet_four_mul_iff` (the law of R1B in this namespace) with the carry receipts of R10A.
  7. Closure receipts: shifts by powers of 3, the shifted sum, the count of quiet numbers below
     3 ^ n, the Cantor form and the binary-string form.

Refuted forms (exact arithmetic; smallest counterexamples; the kernel receipts are in section 8).
  * `quiet (2 * x) ↔ x = 0` without `quiet x`: false at x = 2 (4 = 11₃).
  * `quiet (x + y) ↔ ∀ p, ¬ (d p x = 1 ∧ d p y = 1)` without `quiet y`: false at (x, y) = (0, 2)
    (0 + 2 = 2₃ is loud although no column has the digit 1 in both summands).
  * `quiet (x * x) ↔ x = 0 ∨ ∃ a, x = 3 ^ a` without `quiet x`: false at x = 2 (4 = 11₃).
  * the cube form `quiet (x * x * x) ↔ x = 0 ∨ ∃ a, x = 3 ^ a` for quiet x: false at x = 10
    (10 = 101₃, 10³ = 1000 = 1101001₃ is quiet).
  * `quiet (x * y) ↔ (∀ p, pairs x y p ≤ 1)` for quiet x, y: false at (x, y) = (253, 271)
    (253 = 100101₃, 271 = 101001₃, 253 · 271 = 68563 = 10111001101₃ is quiet although column 5
    receives three pairs).  Only the direction `quiet_mul_of_distinct_sums` holds.
  * `d p (x * y) = 2` for the least column p receiving two pairs or more: false at (x, y) = (31, 37)
    (31 = 1011₃, 37 = 1101₃: column 3 receives three pairs, d 3 (31 · 37) = 0 and the digit 2 sits
    in column 4).  The exact statement is `least_double_digit`: the digit is `pairs x y p % 3`.
  * `quiet (4 ^ K) → ¬ quiet (2 ^ K)` without the alternative `K = 0`: false at K = 0.
-/

import spine
import quiet_tree
import r1a_roof
import r1b_runs
import r1d_statement
import r4b_phi
import r4c_transducers
import r6c_cube
import r7a_generator
import rA10a_climb
import rA11a_ustar
import rA15d_adjacent

set_option maxHeartbeats 1000000

namespace R19A

/-! ### 0. The predicate and the dictionary -/

/-- All ternary digits of x lie in {0, 1} (the predicate `quiet` of certificate.lean). -/
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

/-- The dictionary: this `quiet` is `R1D.quiet`. -/
theorem quiet_iff_r1d (x : Nat) : quiet x ↔ R1D.quiet x := Iff.rfl

/-- The dictionary: this `quiet` is `R1B.quiet`. -/
theorem quiet_iff_r1b (x : Nat) : quiet x ↔ R1B.quiet x := Iff.rfl

/-- The dictionary: this `quiet` is `R6C.quiet`. -/
theorem quiet_iff_r6c (x : Nat) : quiet x ↔ R6C.quiet x := Iff.rfl

/-! ### 1. Digit tools -/

/-- The residue of x below column L is the sum of its digits below L. -/
theorem mod_eq_sumTo (x L : Nat) : x % 3 ^ L = R6C.sumTo (fun i => d i x * 3 ^ i) L := by
  have h := R6C.digit_expansion x L
  have hlt : R6C.sumTo (fun i => d i x * 3 ^ i) L < 3 ^ L :=
    R6C.sumTo_digits_lt (fun i => d i x) L (fun m _ => R6C.digit_lt m x)
  have hmod : x % 3 ^ L = (3 ^ L * (x / 3 ^ L) + R6C.sumTo (fun i => d i x * 3 ^ i) L) % 3 ^ L := by
    rw [h]
  rw [hmod, Nat.add_comm (3 ^ L * (x / 3 ^ L)) (R6C.sumTo (fun i => d i x * 3 ^ i) L),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- A range sum with a single nonzero term is that term. -/
theorem sumTo_single (f : Nat → Nat) (a : Nat) : ∀ N : Nat, a < N →
    (∀ i, i < N → i ≠ a → f i = 0) → R6C.sumTo f N = f a := by
  intro N
  induction N with
  | zero => intro ha; omega
  | succ N ih =>
    intro ha h
    rw [R6C.sumTo_succ]
    by_cases hN : N = a
    · rw [← hN] at h
      rw [R6C.sumTo_eq_zero f N (fun i hi => h i (by omega) (by omega)), Nat.zero_add]
      exact congrArg f hN
    · rw [ih (by omega) (fun i hi hia => h i (by omega) hia), h N (by omega) (by omega), Nat.add_zero]

/-- A number whose digits below a all vanish is divisible by 3 ^ a. -/
theorem mod_eq_zero_of_digits (x a : Nat) (h : ∀ q < a, d q x = 0) : x % 3 ^ a = 0 := by
  rw [mod_eq_sumTo]
  exact R6C.sumTo_eq_zero (fun i => d i x * 3 ^ i) a (fun i hi => by rw [h i hi, Nat.zero_mul])

/-- A number whose only nonzero digit below L is the digit 1 of column a has residue 3 ^ a. -/
theorem mod_eq_pow_of_single_digit (x L a : Nat) (ha : a < L) (h0 : ∀ q, q < L → q ≠ a → d q x = 0)
    (ha1 : d a x = 1) : x % 3 ^ L = 3 ^ a := by
  rw [mod_eq_sumTo, sumTo_single (fun i => d i x * 3 ^ i) a L ha
    (fun i hi hia => by rw [h0 i hi hia, Nat.zero_mul]), ha1, Nat.one_mul]
/-- THE LOWEST DIGIT 1.  A nonzero quiet number has a least column carrying the digit 1, and
every column below it carries 0. -/
theorem least_one (x : Nat) (hx : quiet x) (hpos : 0 < x) : ∃ a, d a x = 1 ∧ ∀ q < a, d q x = 0 := by
  have hxmod : x % 3 ^ x ≠ 0 := by
    rw [Nat.mod_eq_of_lt (R4C.lt_three_pow_self x)]
    omega
  obtain ⟨j, _, hne⟩ := R4C.exists_digit x x hxmod
  have hex : ∃ a, d a x = 1 := ⟨j, by have := R6C.digit_lt j x; have := hx j; omega⟩
  obtain ⟨a, ha, hmin⟩ := R1A.nat_least_witness (p := fun a => d a x = 1) hex
  refine ⟨a, ha, fun q hq => ?_⟩
  have h1 : ¬ d q x = 1 := by
    intro h
    have := hmin q h
    omega
  have hlt := R6C.digit_lt q x
  have hn2 := hx q
  omega

/-- An even number is not a power of 3. -/
theorem even_ne_pow_three (m a : Nat) (hm : m % 2 = 0) : m ≠ 3 ^ a := by
  intro h
  rw [h, R6C.pow3_odd a] at hm
  omega

/-- 2 ^ n is not a power of 3 for n ≥ 1. -/
theorem two_pow_ne_pow_three (n a : Nat) (hn : 1 ≤ n) : 2 ^ n ≠ 3 ^ a := by
  apply even_ne_pow_three (2 ^ n) a
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [hk, Nat.pow_succ]
  omega

/-! ### 2. Law 1: multiplication by 2 -/

/-- MULTIPLICATION BY 2, DIGIT FORM.  If column a carries the digit 1 and every column below a
carries 0, then column a of 2 * x carries the digit 2. -/
theorem two_mul_digit (x a : Nat) (ha : d a x = 1) (hlow : ∀ q < a, d q x = 0) : d a (2 * x) = 2 := by
  have hmod : x % 3 ^ (a + 1) = 3 ^ a := by
    rw [R1B.mod_split x a, ha, mod_eq_zero_of_digits x a hlow, Nat.mul_one, Nat.add_zero]
  have hdm : 3 ^ (a + 1) * (x / 3 ^ (a + 1)) + 3 ^ a = x := by
    have h := Nat.div_add_mod x (3 ^ (a + 1))
    rw [hmod] at h
    exact h
  obtain ⟨k, hk⟩ : ∃ k, x / 3 ^ (a + 1) = k := ⟨_, rfl⟩
  rw [hk] at hdm
  have hsplit : 2 * x = 3 ^ a * 2 + 3 ^ a * (3 * (2 * k)) := by
    rw [← hdm, Nat.pow_succ]
    nring
  rw [hsplit, R6C.digit_add_shift, R6C.digit_pow_mul]
  omega

/-- LAW 1.  For quiet x the number 2 * x is quiet exactly when x = 0. -/
theorem quiet_two_mul (x : Nat) (hx : quiet x) : quiet (2 * x) ↔ x = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    have hpos : 0 < x := by omega
    obtain ⟨a, ha, hlow⟩ := least_one x hx hpos
    exact h a (two_mul_digit x a ha hlow)
  · rintro rfl
    exact R6C.quiet_zero

/-- No positive quiet number has a quiet double. -/
theorem not_quiet_two_mul (x : Nat) (hx : quiet x) (hpos : 0 < x) : ¬ quiet (2 * x) := by
  intro h
  have := (quiet_two_mul x hx).mp h
  omega

/-! ### 3. Law 2: the sum -/

/-- THE SUM LAW.  The sum of two quiet numbers never carries: column p of x + y is the sum of
the digits of x and y in column p. -/
theorem add_digit (x y : Nat) (hx : quiet x) (hy : quiet y) (p : Nat) : d p (x + y) = d p x + d p y := by
  have hsum : x % 3 ^ (p + 1) + y % 3 ^ (p + 1)
      = R6C.sumTo (fun i => (d i x + d i y) * 3 ^ i) (p + 1) := by
    rw [mod_eq_sumTo x (p + 1), mod_eq_sumTo y (p + 1), ← R6C.sumTo_add]
    apply R6C.sumTo_congr
    intro i _
    show d i x * 3 ^ i + d i y * 3 ^ i = (d i x + d i y) * 3 ^ i
    nring
  have hsplit : x + y = R6C.sumTo (fun i => (d i x + d i y) * 3 ^ i) (p + 1)
      + 3 ^ (p + 1) * (x / 3 ^ (p + 1) + y / 3 ^ (p + 1)) := by
    have hdx := Nat.div_add_mod x (3 ^ (p + 1))
    have hdy := Nat.div_add_mod y (3 ^ (p + 1))
    have h1 : x + y = (x % 3 ^ (p + 1) + y % 3 ^ (p + 1))
        + 3 ^ (p + 1) * (x / 3 ^ (p + 1) + y / 3 ^ (p + 1)) := by
      have h2 : (x % 3 ^ (p + 1) + y % 3 ^ (p + 1))
          + 3 ^ (p + 1) * (x / 3 ^ (p + 1) + y / 3 ^ (p + 1))
          = (3 ^ (p + 1) * (x / 3 ^ (p + 1)) + x % 3 ^ (p + 1))
            + (3 ^ (p + 1) * (y / 3 ^ (p + 1)) + y % 3 ^ (p + 1)) := by nring
      omega
    rw [h1, hsum]
  rw [hsplit, digit_add_multiple _ _ p p (Nat.le_refl (p + 1))]
  exact R6C.digit_sumTo (fun i => d i x + d i y) (p + 1) (fun i _ => by
    have h1 := R6C.digit_lt i x
    have h2 := R6C.digit_lt i y
    have h3 := hx i
    have h4 := hy i
    omega) p (by omega)

/-- LAW 2.  For quiet x and y the sum x + y is quiet exactly when no column carries the digit 1
in both x and y. -/
theorem quiet_add_iff (x y : Nat) (hx : quiet x) (hy : quiet y) :
    quiet (x + y) ↔ ∀ p, ¬ (d p x = 1 ∧ d p y = 1) := by
  constructor
  · intro h p hp
    have hd := add_digit x y hx hy p
    rw [hp.1, hp.2] at hd
    exact h p hd
  · intro h p
    have hd := add_digit x y hx hy p
    rw [hd]
    have hx1 : d p x ≤ 1 := by have := hx p; have := R6C.digit_lt p x; omega
    have hy1 : d p y ≤ 1 := by have := hy p; have := R6C.digit_lt p y; omega
    by_cases h1 : d p x = 1
    · have h2 : d p y ≠ 1 := fun hc => h p ⟨h1, hc⟩
      omega
    · omega

/-- The sum of two quiet numbers with disjoint supports is quiet. -/
theorem quiet_add_of_disjoint (x y : Nat) (hx : quiet x) (hy : quiet y)
    (h : ∀ p, ¬ (d p x = 1 ∧ d p y = 1)) : quiet (x + y) :=
  (quiet_add_iff x y hx hy).mpr h

/-! ### 4. Law 3: the square -/

/-- THE SQUARE LAW, DIGIT FORM.  If x carries the digit 1 in columns a₀ < a₁ and every column
below a₁ other than a₀ carries 0, then column a₀ + a₁ of x * x carries the digit 2. -/
theorem square_digit_two (x : Nat) (a₀ a₁ : Nat) (h₀ : d a₀ x = 1) (h₁ : d a₁ x = 1) (hlt : a₀ < a₁)
    (hlow : ∀ q, q < a₁ → q ≠ a₀ → d q x = 0) : d (a₀ + a₁) (x * x) = 2 := by
  have hmod : x % 3 ^ a₁ = 3 ^ a₀ := mod_eq_pow_of_single_digit x a₁ a₀ hlt hlow h₀
  have hdm : 3 ^ a₁ * (x / 3 ^ a₁) + 3 ^ a₀ = x := by
    have h := Nat.div_add_mod x (3 ^ a₁)
    rw [hmod] at h
    exact h
  have ht1 : x / 3 ^ a₁ % 3 = 1 := h₁
  obtain ⟨m, hm⟩ : ∃ m, a₁ = a₀ + (m + 1) := ⟨a₁ - a₀ - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, x / 3 ^ a₁ = t := ⟨_, rfl⟩
  rw [ht] at hdm ht1
  have hdm' : 3 ^ a₀ * 3 ^ (m + 1) * t + 3 ^ a₀ = x := by
    rw [hm, Nat.pow_add] at hdm
    exact hdm
  have hpow : 3 ^ (a₀ + a₁) = 3 ^ a₀ * 3 ^ a₀ * 3 ^ (m + 1) := by
    rw [hm]
    simp only [Nat.pow_add]
    nring
  have hid : x * x = 3 ^ a₀ * 3 ^ a₀ + 3 ^ (a₀ + a₁) * (t + t + 3 ^ (m + 1) * (t * t)) := by
    have hxt : x = 3 ^ a₀ + 3 ^ a₀ * 3 ^ (m + 1) * t := by
      rw [← hdm']
      nring
    rw [hxt, hpow]
    nring
  have hlt2 : 3 ^ a₀ * 3 ^ a₀ < 3 ^ (a₀ + a₁) := by
    rw [← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hp3 : 3 ^ (m + 1) * (t * t) = 3 * (3 ^ m * (t * t)) := by
    rw [Nat.pow_succ]
    nring
  rw [hid, R6C.digit_add_shift, R6C.digit_small (3 ^ a₀ * 3 ^ a₀) (a₀ + a₁) hlt2, hp3]
  omega

/-- LAW 3.  For quiet x the square x * x is quiet exactly when x = 0 or x is a power of 3. -/
theorem quiet_square_iff (x : Nat) (hx : quiet x) : quiet (x * x) ↔ (x = 0 ∨ ∃ a, x = 3 ^ a) := by
  constructor
  · intro hq
    by_cases h0 : x = 0
    · exact Or.inl h0
    · right
      obtain ⟨a₀, ha₀, hlow₀⟩ := least_one x hx (by omega)
      have hmod : x % 3 ^ (a₀ + 1) = 3 ^ a₀ := by
        rw [R1B.mod_split x a₀, ha₀, mod_eq_zero_of_digits x a₀ hlow₀, Nat.mul_one, Nat.add_zero]
      have hdm : 3 ^ (a₀ + 1) * (x / 3 ^ (a₀ + 1)) + 3 ^ a₀ = x := by
        have h := Nat.div_add_mod x (3 ^ (a₀ + 1))
        rw [hmod] at h
        exact h
      obtain ⟨k, hk⟩ : ∃ k, x / 3 ^ (a₀ + 1) = k := ⟨_, rfl⟩
      rw [hk] at hdm
      by_cases hk0 : k = 0
      · refine ⟨a₀, ?_⟩
        rw [hk0, Nat.mul_zero, Nat.zero_add] at hdm
        exact hdm.symm
      · exfalso
        have hkpos : 0 < k := by omega
        obtain ⟨j, _, hne⟩ := R4C.exists_digit k k
          (by rw [Nat.mod_eq_of_lt (R4C.lt_three_pow_self k)]; omega)
        have hxa : x = 3 ^ a₀ + 3 ^ (a₀ + 1) * k := by omega
        have hdj : d (a₀ + 1 + j) x = d j k := by
          rw [hxa]
          have h := R6C.digit_add_block_ge (3 ^ a₀) k (a₀ + 1) (a₀ + 1 + j)
            (Nat.pow_lt_pow_right (by decide) (by omega)) (by omega)
          rw [Nat.add_sub_cancel_left] at h
          exact h
        have hdj1 : d (a₀ + 1 + j) x = 1 := by
          have hlt := R6C.digit_lt (a₀ + 1 + j) x
          have hn2 := hx (a₀ + 1 + j)
          rw [← hdj] at hne
          omega
        obtain ⟨a₁, ha₁, hmin⟩ := R1A.nat_least_witness
          (p := fun a => a₀ + 1 ≤ a ∧ d a x = 1) ⟨a₀ + 1 + j, by omega, hdj1⟩
        refine hq _ (square_digit_two x a₀ a₁ ha₀ ha₁.2 (by omega) ?_)
        intro q hq hne
        rcases Nat.lt_or_ge q a₀ with h' | h'
        · exact hlow₀ q h'
        · have h1 : ¬ d q x = 1 := by
            intro hc
            have := hmin q (by omega)
            omega
          have hlt := R6C.digit_lt q x
          have hn2 := hx q
          omega
  · rintro (rfl | ⟨a, rfl⟩)
    · exact R6C.quiet_zero
    · have h1 : 3 ^ a * 3 ^ a = 3 ^ (a + a) * 1 := by rw [← Nat.pow_add]; nring
      show quiet (3 ^ a * 3 ^ a)
      rw [h1]
      exact (R6C.quiet_mul_pow (a + a) 1).mpr R6C.quiet_one

/-- The square of a positive quiet number that is not a power of 3 is loud. -/
theorem not_quiet_square (x : Nat) (hx : quiet x) (hpos : 0 < x) (hp : ∀ a, x ≠ 3 ^ a) :
    ¬ quiet (x * x) := by
  intro h
  rcases (quiet_square_iff x hx).mp h with h0 | ⟨a, ha⟩
  · omega
  · exact hp a ha

/-! ### 5. The odd/even receipts for powers of 2 -/

/-- ODD/EVEN RECEIPT.  If 2 ^ n (n ≥ 1) is quiet then its square 4 ^ n is loud. -/
theorem odd_even_exponents : ∀ n, 1 ≤ n → quiet (2 ^ n) → ¬ quiet (4 ^ n) := by
  intro n hn hq h4
  have hsq : quiet (2 ^ n * 2 ^ n) := by
    have e : 2 ^ n * 2 ^ n = 4 ^ n := by
      calc 2 ^ n * 2 ^ n = 2 ^ (n + n) := (Nat.pow_add 2 n n).symm
        _ = 2 ^ (2 * n) := by rw [Nat.two_mul]
        _ = (2 ^ 2) ^ n := Nat.pow_mul 2 2 n
        _ = 4 ^ n := rfl
    rw [e]
    exact h4
  rcases (quiet_square_iff (2 ^ n) hq).mp hsq with h0 | ⟨a, ha⟩
  · have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    omega
  · exact two_pow_ne_pow_three n a hn ha

/-- THE SQUARE ROOT OF A QUIET POWER OF 4.  If 4 ^ K is quiet then K = 0 or 2 ^ K is loud.
(Without the alternative K = 0 the statement is false: 4 ^ 0 = 2 ^ 0 = 1.) -/
theorem quiet_square_root : ∀ K, quiet (4 ^ K) → K = 0 ∨ ¬ quiet (2 ^ K) := by
  intro K h
  by_cases hK : K = 0
  · exact Or.inl hK
  · exact Or.inr (odd_even_exponents K (by omega) · h)

/-- Loudness of x is the monolith's `noTernaryTwo x = false`. -/
theorem not_quiet_iff_no_two_false (x : Nat) : ¬ quiet x ↔ R1D.noTernaryTwo x = false := by
  constructor
  · intro h
    exact (R1D.noTernaryTwo_false_iff x).mpr (R1D.exists_digit_of_not_quiet x h)
  · intro h hq
    have ht : R1D.noTernaryTwo x = true := (R1D.quiet_iff_no_two x).mp hq
    rw [h] at ht
    exact Bool.noConfusion ht

/-- THE DICTIONARY OF THE MONOLITH'S STATEMENT.  `ErdosTernary2` says exactly that no power
2 ^ n with n ≥ 9 is quiet. -/
theorem erdos_iff_not_quiet : R1D.ErdosTernary2 ↔ ∀ n, 9 ≤ n → ¬ quiet (2 ^ n) :=
  ⟨fun h n hn => (not_quiet_iff_no_two_false (2 ^ n)).mpr (h n hn),
   fun h n hn => (not_quiet_iff_no_two_false (2 ^ n)).mp (h n hn)⟩

/-- NO TWO CONSECUTIVE QUIET POWERS OF 2.  For n ≥ 1 the powers 2 ^ n and 2 ^ (n + 1) = 2 * 2 ^ n
are not both quiet (law 1 at x = 2 ^ n). -/
theorem no_two_consecutive_quiet_powers : ∀ n, 1 ≤ n → ¬ (quiet (2 ^ n) ∧ quiet (2 ^ (n + 1))) := by
  intro n _ h
  obtain ⟨hq, hq1⟩ := h
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; nring
  rw [h2] at hq1
  exact not_quiet_two_mul (2 ^ n) hq (Nat.pow_pos (by decide)) hq1

/-- THE FORM AT POWERS OF 4: no quiet power 4 ^ k with k ≥ 1 has a quiet double 2 * 4 ^ k.
`R15D.NoAdjacentShadows` is the analogous statement for the quadruple 4 * 4 ^ k = 4 ^ (k + 1)
(a consequence of the gate, `R15D.no_adjacent_of_gate`, not proved in the lane) and
`R4C.no_gap_two_powers` the one for the sixteenfold 16 * 4 ^ k = 4 ^ (k + 2) (`no_gap_two_powers_form`
below); neither of them covers the multiplier 2, and the law above does not imply either. -/
theorem no_quiet_double_of_power (k : Nat) (hk : 1 ≤ k) : ¬ (quiet (4 ^ k) ∧ quiet (2 * 4 ^ k)) := by
  rintro ⟨hq, hq2⟩
  exact not_quiet_two_mul (4 ^ k) hq (Nat.pow_pos (by decide)) hq2

/-- The distance-2 law of R4C in the multiplier form: no quiet power 4 ^ K has a quiet
sixteenfold 16 * 4 ^ K. -/
theorem no_gap_two_powers_form : ∀ K : Nat, ¬ (quiet (4 ^ K) ∧ quiet (16 * 4 ^ K)) := by
  intro K h
  have e : 16 * 4 ^ K = 4 ^ (K + 2) := by
    rw [Nat.pow_add, show (4 : Nat) ^ 2 = 16 from rfl]
    nring
  rw [e] at h
  exact R4C.no_gap_two_powers K h

/-- The adjacent-shadow statement of R15D in the multiplier form: no quiet power 4 ^ K with
K ≥ 1 has a quiet quadruple 4 * 4 ^ K (not proved without the gate). -/
theorem no_adjacent_shadows_form : R15D.NoAdjacentShadows ↔
    ∀ k : Nat, 1 ≤ k → ¬ (quiet (4 ^ k) ∧ quiet (4 * 4 ^ k)) := by
  constructor
  · intro h k hk hp
    have e : 4 * 4 ^ k = 4 ^ (k + 1) := by rw [Nat.pow_succ]; nring
    exact h k hk (by rw [← e]; exact hp)
  · intro h K hK hp
    have e : 4 * 4 ^ K = 4 ^ (K + 1) := by rw [Nat.pow_succ]; nring
    apply h K hK
    rw [e]
    exact hp

/-! ### 6. The product law -/

/-- The summand of the raw column sum n of x * y: the digits d i x * d j y when i + j = n. -/
def ind2 (x y n i j : Nat) : Nat := if i + j = n then d i x * d j y else 0

/-- The raw column sum n of x * y before carrying, over the indices below N. -/
def rawB (x y N n : Nat) : Nat := R6C.sumTo (fun i => R6C.sumTo (fun j => ind2 x y n i j) N) N

/-- The raw column sum n of x * y before carrying: the weight of every pair (i, j) with i + j = n. -/
def raw (x y n : Nat) : Nat := rawB x y (n + 1) n

/-- The carry into column n of x * y. -/
def car (x y : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (raw x y n + car x y n) / 3

/-- The carry law, by definition. -/
theorem car_succ (x y n : Nat) : car x y (n + 1) = (raw x y n + car x y n) / 3 := rfl

/-- Extending both ranges of a double range sum with vanishing terms. -/
theorem dbl_extend (f : Nat → Nat → Nat) (L K : Nat) (hLK : L ≤ K)
    (hi : ∀ i, L ≤ i → i < K → ∀ j, f i j = 0) (hj : ∀ i j, L ≤ j → j < K → f i j = 0) :
    R6C.sumTo (fun i => R6C.sumTo (fun j => f i j) K) K
      = R6C.sumTo (fun i => R6C.sumTo (fun j => f i j) L) L := by
  rw [R6C.sumTo_extend (fun i => R6C.sumTo (fun j => f i j) K) L K hLK
    (fun i hli hiK => R6C.sumTo_eq_zero (fun j => f i j) K (fun j _ => hi i hli hiK j))]
  apply R6C.sumTo_congr
  intro i _
  exact R6C.sumTo_extend (fun j => f i j) L K hLK (fun j hlj hkj => hj i j hlj hkj)

/-- Grouping a double range sum by the value of i + j below N. -/
theorem sumTo_group2 (g : Nat → Nat → Nat) (L : Nat) : ∀ N : Nat,
    R6C.sumTo (fun n => R6C.sumTo (fun i => R6C.sumTo (fun j => if i + j = n then g i j else 0) L) L) N
      = R6C.sumTo (fun i => R6C.sumTo (fun j => if i + j < N then g i j else 0) L) L := by
  intro N
  induction N with
  | zero =>
    rw [R6C.sumTo_zero]
    symm
    apply R6C.sumTo_eq_zero
    intro i _
    apply R6C.sumTo_eq_zero
    intro j _
    show (if i + j < 0 then g i j else 0) = 0
    rw [if_neg (by omega)]
  | succ N ih =>
    have hsplit : ∀ i j, (if i + j < N + 1 then g i j else 0)
        = (if i + j < N then g i j else 0) + (if i + j = N then g i j else 0) := by
      intro i j
      by_cases h1 : i + j < N
      · rw [if_pos (show i + j < N + 1 by omega), if_pos h1, if_neg (show ¬ i + j = N by omega), Nat.add_zero]
      · by_cases h2 : i + j = N
        · rw [if_pos (show i + j < N + 1 by omega), if_neg h1, if_pos h2, Nat.zero_add]
        · rw [if_neg (show ¬ i + j < N + 1 by omega), if_neg h1, if_neg h2, Nat.add_zero]
    rw [R6C.sumTo_succ, ih]
    simp only [hsplit, R6C.sumTo_add]

/-- The range sum over a single index. -/
theorem sumTo_one (f : Nat → Nat) : R6C.sumTo f 1 = f 0 := by
  rw [show (1 : Nat) = 0 + 1 from rfl, R6C.sumTo_succ, R6C.sumTo_zero, Nat.zero_add]

/-- The product of two range sums as a double range sum. -/
theorem sumTo_mul2 (f g : Nat → Nat) (I : Nat) :
    R6C.sumTo f I * R6C.sumTo g I = R6C.sumTo (fun i => R6C.sumTo (fun j => f i * g j) I) I := by
  have h := R6C.sumTo_mul3 f g (fun _ => 1) I I 1
  rw [sumTo_one (fun _ => (1 : Nat)), Nat.mul_one] at h
  rw [h]
  apply R6C.sumTo_congr
  intro i _
  apply R6C.sumTo_congr
  intro j _
  show R6C.sumTo (fun k => f i * g j * 1) 1 = f i * g j
  rw [sumTo_one, Nat.mul_one]

/-- The product of two numbers below 3 ^ N as a double range sum over their digits. -/
theorem prod_double (x y N : Nat) (hx : x < 3 ^ N) (hy : y < 3 ^ N) :
    x * y = R6C.sumTo (fun i => R6C.sumTo (fun j => d i x * d j y * 3 ^ (i + j)) N) N := by
  have hex : R6C.sumTo (fun i => d i x * 3 ^ i) N = x := by
    have h := R6C.digit_expansion x N
    rw [Nat.div_eq_of_lt hx, Nat.mul_zero, Nat.zero_add] at h
    exact h
  have hey : R6C.sumTo (fun j => d j y * 3 ^ j) N = y := by
    have h := R6C.digit_expansion y N
    rw [Nat.div_eq_of_lt hy, Nat.mul_zero, Nat.zero_add] at h
    exact h
  have h := sumTo_mul2 (fun i => d i x * 3 ^ i) (fun j => d j y * 3 ^ j) N
  rw [hex, hey] at h
  rw [h]
  apply R6C.sumTo_congr
  intro i _
  apply R6C.sumTo_congr
  intro j _
  show d i x * 3 ^ i * (d j y * 3 ^ j) = d i x * d j y * 3 ^ (i + j)
  rw [Nat.pow_add]
  nring

/-- THE PRODUCT AS THE SUM OF ITS RAW COLUMN SUMS. -/
theorem prod_columns (x y N : Nat) (hx : x < 3 ^ N) (hy : y < 3 ^ N) :
    x * y = R6C.sumTo (fun n => rawB x y N n * 3 ^ n) (2 * N) := by
  have htriple := prod_double x y N hx hy
  have hgroup := sumTo_group2 (fun i j => d i x * d j y * 3 ^ (i + j)) N (2 * N)
  have hlow : R6C.sumTo (fun i => R6C.sumTo (fun j =>
      (if i + j < 2 * N then d i x * d j y * 3 ^ (i + j) else 0)) N) N
      = R6C.sumTo (fun i => R6C.sumTo (fun j => d i x * d j y * 3 ^ (i + j)) N) N := by
    apply R6C.sumTo_congr
    intro i _
    apply R6C.sumTo_congr
    intro j _
    show (if i + j < 2 * N then d i x * d j y * 3 ^ (i + j) else 0) = d i x * d j y * 3 ^ (i + j)
    rw [if_pos (show i + j < 2 * N by omega)]
  have h1 : ∀ n, R6C.sumTo (fun i => R6C.sumTo (fun j =>
        (if i + j = n then d i x * d j y * 3 ^ (i + j) else 0)) N) N
      = R6C.sumTo (fun i => R6C.sumTo (fun j => 3 ^ n * ind2 x y n i j) N) N := by
    intro n
    apply R6C.sumTo_congr
    intro i _
    apply R6C.sumTo_congr
    intro j _
    show (if i + j = n then d i x * d j y * 3 ^ (i + j) else 0) = 3 ^ n * ind2 x y n i j
    unfold ind2
    by_cases hc : i + j = n
    · rw [if_pos hc, if_pos hc, hc]
      show d i x * d j y * 3 ^ n = 3 ^ n * (d i x * d j y)
      nring
    · rw [if_neg hc, if_neg hc, Nat.mul_zero]
  have hinner : ∀ n, R6C.sumTo (fun i => R6C.sumTo (fun j =>
        (if i + j = n then d i x * d j y * 3 ^ (i + j) else 0)) N) N = 3 ^ n * rawB x y N n := by
    intro n
    rw [h1 n]
    have e1 : R6C.sumTo (fun i => R6C.sumTo (fun j => 3 ^ n * ind2 x y n i j) N) N
        = R6C.sumTo (fun i => 3 ^ n * R6C.sumTo (fun j => ind2 x y n i j) N) N := by
      apply R6C.sumTo_congr
      intro i _
      exact R6C.sumTo_mul_const (fun j => ind2 x y n i j) (3 ^ n) N
    rw [e1, R6C.sumTo_mul_const (fun i => R6C.sumTo (fun j => ind2 x y n i j) N) (3 ^ n) N]
    rfl
  have hface : ∀ n, n < 2 * N → R6C.sumTo (fun i => R6C.sumTo (fun j =>
        (if i + j = n then d i x * d j y * 3 ^ (i + j) else 0)) N) N = rawB x y N n * 3 ^ n := by
    intro n _
    rw [hinner n]
    nring
  rw [htriple, ← hlow, ← hgroup]
  exact R6C.sumTo_congr _ _ (2 * N) hface

/-- The bounded raw column sum does not depend on the bound once the bound exceeds n + 1. -/
theorem rawB_eq_raw (x y N n : Nat) (hx : x < 3 ^ N) (hy : y < 3 ^ N) : rawB x y N n = raw x y n := by
  have hx0 : ∀ i, N ≤ i → d i x = 0 := fun i hi =>
    R6C.digit_small x i (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
  have hy0 : ∀ j, N ≤ j → d j y = 0 := fun j hj =>
    R6C.digit_small y j (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hj))
  have hzN1 : ∀ i, N ≤ i → i < N + n + 1 → ∀ j, ind2 x y n i j = 0 := by
    intro i hi _ j
    unfold ind2
    by_cases h : i + j = n
    · rw [if_pos h, hx0 i hi]
      omega
    · rw [if_neg h]
  have hzN2 : ∀ i j, N ≤ j → j < N + n + 1 → ind2 x y n i j = 0 := by
    intro i j hj _
    unfold ind2
    by_cases h : i + j = n
    · rw [if_pos h, hy0 j hj]
      omega
    · rw [if_neg h]
  have e1 : rawB x y N n
      = R6C.sumTo (fun i => R6C.sumTo (fun j => ind2 x y n i j) (N + n + 1)) (N + n + 1) :=
    (dbl_extend (ind2 x y n) N (N + n + 1) (by omega) hzN1 hzN2).symm
  have hzn1 : ∀ i, n + 1 ≤ i → i < N + n + 1 → ∀ j, ind2 x y n i j = 0 := by
    intro i hi _ j
    unfold ind2
    rw [if_neg (by omega)]
  have hzn2 : ∀ i j, n + 1 ≤ j → j < N + n + 1 → ind2 x y n i j = 0 := by
    intro i j hj _
    unfold ind2
    rw [if_neg (by omega)]
  have e2 : raw x y n
      = R6C.sumTo (fun i => R6C.sumTo (fun j => ind2 x y n i j) (N + n + 1)) (N + n + 1) :=
    (dbl_extend (ind2 x y n) (n + 1) (N + n + 1) (by omega) hzn1 hzn2).symm
  rw [e1, e2]

/-- The raw column sum as a single sum: column j is determined by j = p - i. -/
theorem raw_single (x y p : Nat) : raw x y p = R6C.sumTo (fun i => d i x * d (p - i) y) (p + 1) := by
  unfold raw rawB
  apply R6C.sumTo_congr
  intro i hi
  have hip : i ≤ p := by omega
  rw [sumTo_single (fun j => ind2 x y p i j) (p - i) (p + 1) (by omega)
    (fun j _ hj => by unfold ind2; rw [if_neg (by omega)])]
  show ind2 x y p i (p - i) = d i x * d (p - i) y
  unfold ind2
  rw [if_pos (show i + (p - i) = p by omega)]

/-- The raw column sums above x + y vanish. -/
theorem raw_zero (x y m : Nat) (hm : x + y < m) : raw x y m = 0 := by
  have hx0 : ∀ i, x ≤ i → d i x = 0 := fun i hi =>
    R6C.digit_small x i (Nat.lt_of_lt_of_le (R6C.lt_pow3 x) (Nat.pow_le_pow_right (by decide) hi))
  have hy0 : ∀ j, y ≤ j → d j y = 0 := fun j hj =>
    R6C.digit_small y j (Nat.lt_of_lt_of_le (R6C.lt_pow3 y) (Nat.pow_le_pow_right (by decide) hj))
  rw [raw_single]
  apply R6C.sumTo_eq_zero
  intro i _
  by_cases hix : x < i
  · rw [hx0 i (by omega), Nat.zero_mul]
  · rw [hy0 (m - i) (by omega), Nat.mul_zero]

/-- THE CARRY IDENTITY.  The weighted raw column sums below N equal the carried digits below N
plus the carry leaving column N - 1 (times 3 ^ N). -/
theorem carry_identity (x y N : Nat) :
    R6C.sumTo (fun m => raw x y m * 3 ^ m) N
      = R6C.sumTo (fun m => (raw x y m + car x y m) % 3 * 3 ^ m) N + car x y N * 3 ^ N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hdm : 3 * car x y (N + 1) + (raw x y N + car x y N) % 3 = raw x y N + car x y N := by
      rw [car_succ]
      exact Nat.div_add_mod _ 3
    obtain ⟨Z, hZ⟩ : ∃ Z, (raw x y N + car x y N) % 3 = Z := ⟨_, rfl⟩
    rw [hZ] at hdm
    have hD : car x y N * 3 ^ N + raw x y N * 3 ^ N = Z * 3 ^ N + 3 * (car x y (N + 1) * 3 ^ N) := by
      rw [Nat.add_comm (car x y N * 3 ^ N) (raw x y N * 3 ^ N), ← Nat.add_mul, ← hdm]
      nring
    have hA : car x y (N + 1) * (3 ^ N * 3) = 3 * (car x y (N + 1) * 3 ^ N) := by nring
    rw [R6C.sumTo_succ, R6C.sumTo_succ, ih, Nat.pow_succ]
    show R6C.sumTo (fun m => (raw x y m + car x y m) % 3 * 3 ^ m) N + car x y N * 3 ^ N
        + raw x y N * 3 ^ N
      = R6C.sumTo (fun m => (raw x y m + car x y m) % 3 * 3 ^ m) N
        + (raw x y N + car x y N) % 3 * 3 ^ N + car x y (N + 1) * (3 ^ N * 3)
    rw [hZ, hA, Nat.add_assoc, Nat.add_assoc, hD]

/-- THE DIGIT LAW OF THE PRODUCT.  For all x and y: column n of x * y is the raw column sum n
plus the carry into column n, modulo 3. -/
theorem mul_digit (x y n : Nat) : d n (x * y) = (raw x y n + car x y n) % 3 := by
  have hx : x < 3 ^ (x + y + n + 2) :=
    Nat.lt_of_lt_of_le (R6C.lt_pow3 x) (Nat.pow_le_pow_right (by decide) (by omega))
  have hy : y < 3 ^ (x + y + n + 2) :=
    Nat.lt_of_lt_of_le (R6C.lt_pow3 y) (Nat.pow_le_pow_right (by decide) (by omega))
  have hscale0 := prod_columns x y (x + y + n + 2) hx hy
  have hscale : x * y = R6C.sumTo (fun m => raw x y m * 3 ^ m) (2 * (x + y + n + 2)) := by
    rw [hscale0]
    exact R6C.sumTo_congr _ _ _ (fun m _ => by rw [rawB_eq_raw x y (x + y + n + 2) m hx hy])
  have hbig : R6C.sumTo (fun m => raw x y m * 3 ^ m) ((n + 1) + 2 * (x + y + n + 2))
      = R6C.sumTo (fun m => raw x y m * 3 ^ m) (2 * (x + y + n + 2)) := by
    apply R6C.sumTo_extend
    · omega
    · intro m hm _
      rw [raw_zero x y m (by omega), Nat.zero_mul]
  have hsplit : R6C.sumTo (fun m => raw x y m * 3 ^ m) ((n + 1) + 2 * (x + y + n + 2))
      = R6C.sumTo (fun m => raw x y m * 3 ^ m) (n + 1)
        + R6C.sumTo (fun m => raw x y (n + 1 + m) * 3 ^ (n + 1 + m)) (2 * (x + y + n + 2)) :=
    R6C.sumTo_shift (fun m => raw x y m * 3 ^ m) (n + 1) (2 * (x + y + n + 2))
  have htail : R6C.sumTo (fun m => raw x y (n + 1 + m) * 3 ^ (n + 1 + m)) (2 * (x + y + n + 2))
      = 3 ^ (n + 1) * R6C.sumTo (fun m => raw x y (n + 1 + m) * 3 ^ m) (2 * (x + y + n + 2)) := by
    have e1 : R6C.sumTo (fun m => raw x y (n + 1 + m) * 3 ^ (n + 1 + m)) (2 * (x + y + n + 2))
        = R6C.sumTo (fun m => 3 ^ (n + 1) * (raw x y (n + 1 + m) * 3 ^ m)) (2 * (x + y + n + 2)) := by
      apply R6C.sumTo_congr
      intro m _
      show raw x y (n + 1 + m) * 3 ^ (n + 1 + m) = 3 ^ (n + 1) * (raw x y (n + 1 + m) * 3 ^ m)
      rw [Nat.pow_add]
      nring
    rw [e1, R6C.sumTo_mul_const (fun m => raw x y (n + 1 + m) * 3 ^ m) (3 ^ (n + 1))
      (2 * (x + y + n + 2))]
  have hci := carry_identity x y (n + 1)
  rw [hscale, ← hbig, hsplit, htail, hci]
  generalize hW : R6C.sumTo (fun m => raw x y (n + 1 + m) * 3 ^ m) (2 * (x + y + n + 2)) = W
  have hp : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
  have hA : car x y (n + 1) * (3 ^ n * 3) + 3 ^ n * 3 * W = 3 ^ n * (3 * (car x y (n + 1) + W)) := by
    nring
  have hdA : d n (R6C.sumTo (fun m => (raw x y m + car x y m) % 3 * 3 ^ m) (n + 1))
      = (raw x y n + car x y n) % 3 :=
    R6C.digit_sumTo (fun m => (raw x y m + car x y m) % 3) (n + 1) (fun m _ => Nat.mod_lt _ (by decide))
      n (by omega)
  rw [hp, Nat.add_assoc, hA, digit_add_shift, hdA]
  omega

/-- CARRY ZERO.  If every column below n receives at most one pair (raw sum at most 1), no carry
enters column n. -/
theorem car_zero (x y : Nat) : ∀ n, (∀ j, j < n → raw x y j ≤ 1) → car x y n = 0 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have hn := h n (Nat.lt_succ_self n)
    have hi := ih (fun j hj => h j (Nat.lt_of_lt_of_le hj (Nat.le_succ n)))
    rw [car_succ]
    omega

/-- The indicator of a pair of columns (i, p - i) both carrying the digit 1. -/
def ind1 (x y p i : Nat) : Nat := if d i x = 1 ∧ d (p - i) y = 1 then 1 else 0

/-- The number of pairs (a, b) of columns with d a x = 1, d b y = 1 and a + b = p. -/
def pairs (x y p : Nat) : Nat := R6C.sumTo (ind1 x y p) (p + 1)

/-- The number of pairs, as the length of the filtered list of the task's formulation. -/
theorem length_filter_range_decide (P : Nat → Prop) [DecidablePred P] : ∀ N : Nat,
    ((List.range N).filter (fun i => decide (P i))).length
      = R6C.sumTo (fun i => if P i then 1 else 0) N := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_cons, R6C.sumTo_succ]
    by_cases hN : P N
    · have hf : List.filter (fun i => decide (P i)) [] = [] := rfl
      rw [decide_eq_true hN, if_pos rfl, hf, List.length_cons, List.length_nil, if_pos hN]
    · have hf : List.filter (fun i => decide (P i)) [] = [] := rfl
      rw [decide_eq_false hN, if_neg (by decide), hf, List.length_nil, if_neg hN]

/-- The number of pairs is the length of the list of columns i ≤ p with d i x = 1 and
d (p - i) y = 1. -/
theorem pairs_eq_filter (x y p : Nat) :
    pairs x y p = ((List.range (p + 1)).filter (fun i => decide (d i x = 1 ∧ d (p - i) y = 1))).length := by
  rw [pairs, length_filter_range_decide (fun i => d i x = 1 ∧ d (p - i) y = 1) (p + 1)]
  exact R6C.sumTo_congr _ _ _ (fun i _ => rfl)

/-- For quiet x and y the number of pairs in column p is the raw column sum of x * y. -/
theorem pairs_eq_raw (x y p : Nat) (hx : quiet x) (hy : quiet y) : pairs x y p = raw x y p := by
  rw [raw_single]
  unfold pairs
  apply R6C.sumTo_congr
  intro i _
  show ind1 x y p i = d i x * d (p - i) y
  unfold ind1
  have hx1 : d i x = 0 ∨ d i x = 1 := by have := hx i; have := R6C.digit_lt i x; omega
  have hy1 : d (p - i) y = 0 ∨ d (p - i) y = 1 := by
    have := hy (p - i); have := R6C.digit_lt (p - i) y; omega
  by_cases hc : d i x = 1 ∧ d (p - i) y = 1
  · rw [if_pos hc, hc.1, hc.2]
  · rw [if_neg hc]
    rcases hx1 with h1 | h1
    · rw [h1, Nat.zero_mul]
    · rcases hy1 with h2 | h2
      · rw [h2, Nat.mul_zero]
      · exact absurd ⟨h1, h2⟩ hc

/-- A term of a range sum is at most the sum. -/
theorem sumTo_ge_term (f : Nat → Nat) : ∀ (N a : Nat), a < N → f a ≤ R6C.sumTo f N := by
  intro N
  induction N with
  | zero => intro a ha; omega
  | succ N ih =>
    intro a ha
    rw [R6C.sumTo_succ]
    rcases Nat.lt_or_ge a N with h' | h'
    · have := ih a h'
      omega
    · have haN : a = N := by omega
      rw [haN]
      omega

/-- Two distinct terms of a range sum are at most the sum. -/
theorem sumTo_ge_two (f : Nat → Nat) : ∀ (N a b : Nat), a < N → b < N → a ≠ b →
    f a + f b ≤ R6C.sumTo f N := by
  intro N
  induction N with
  | zero => intro a b ha; omega
  | succ N ih =>
    intro a b ha hb hab
    rw [R6C.sumTo_succ]
    rcases Nat.lt_or_ge a N with ha' | ha'
    · rcases Nat.lt_or_ge b N with hb' | hb'
      · have := ih a b ha' hb' hab
        omega
      · have hbN : b = N := by omega
        have h1 := sumTo_ge_term f N a ha'
        rw [hbN]
        omega
    · have haN : a = N := by omega
      rcases Nat.lt_or_ge b N with hb' | hb'
      · have h1 := sumTo_ge_term f N b hb'
        rw [haN]
        omega
      · omega

/-- A positive range sum has a nonzero term. -/
theorem exists_of_sumTo_pos (f : Nat → Nat) : ∀ N : Nat, 0 < R6C.sumTo f N → ∃ a, a < N ∧ f a ≠ 0 := by
  intro N
  induction N with
  | zero => intro h; rw [R6C.sumTo_zero] at h; omega
  | succ N ih =>
    intro h
    rw [R6C.sumTo_succ] at h
    by_cases hf : f N = 0
    · rw [hf, Nat.add_zero] at h
      obtain ⟨a, ha, hne⟩ := ih h
      exact ⟨a, by omega, hne⟩
    · exact ⟨N, by omega, hf⟩

/-- A range sum of terms at most 1 that reaches 2 has two distinct terms equal to 1. -/
theorem two_of_sumTo_ge_two (f : Nat → Nat) : ∀ N : Nat, (∀ i, f i ≤ 1) → 2 ≤ R6C.sumTo f N →
    ∃ a b, a < N ∧ b < N ∧ a ≠ b ∧ f a = 1 ∧ f b = 1 := by
  intro N
  induction N with
  | zero => intro _ h; rw [R6C.sumTo_zero] at h; omega
  | succ N ih =>
    intro hf h
    rw [R6C.sumTo_succ] at h
    by_cases hN : f N = 1
    · have hpos : 0 < R6C.sumTo f N := by omega
      obtain ⟨a, ha, hne⟩ := exists_of_sumTo_pos f N hpos
      have ha1 : f a = 1 := by have := hf a; omega
      exact ⟨a, N, by omega, by omega, by omega, ha1, hN⟩
    · have hN0 : f N = 0 := by have := hf N; omega
      rw [hN0, Nat.add_zero] at h
      obtain ⟨a, b, ha, hb, hab, hfa, hfb⟩ := ih hf h
      exact ⟨a, b, by omega, by omega, hab, hfa, hfb⟩

/-- An indicator equal to 1 certifies its pair. -/
theorem ind1_eq_one {x y p i : Nat} (h : ind1 x y p i = 1) : d i x = 1 ∧ d (p - i) y = 1 := by
  unfold ind1 at h
  by_cases hc : d i x = 1 ∧ d (p - i) y = 1
  · exact hc
  · rw [if_neg hc] at h
    omega

/-- No positive difference is shared by the supports of x and y: there are no i, j and k > 0
with the digits 1 of x in columns i and i + k and the digits 1 of y in columns j and j + k. -/
def noSharedDiff (x y : Nat) : Prop :=
  ∀ i j k, 0 < k → d i x = 1 → d (i + k) x = 1 → d j y = 1 → d (j + k) y = 1 → False

/-- THE DIFFERENCE FORM.  Every column receives at most one pair exactly when no positive
difference is shared by the two supports. -/
theorem pairs_le_one_iff_no_shared (x y : Nat) (hx : quiet x) (hy : quiet y) :
    (∀ p, pairs x y p ≤ 1) ↔ noSharedDiff x y := by
  constructor
  · intro h i j k hk hi hik hj hjk
    have heq1 : i + j + k - i = j + k := by omega
    have heq2 : i + j + k - (i + k) = j := by omega
    have hy1 : d (i + j + k - i) y = 1 := by rw [heq1]; exact hjk
    have hy2 : d (i + j + k - (i + k)) y = 1 := by rw [heq2]; exact hj
    have hp1 : ind1 x y (i + j + k) i = 1 := by
      unfold ind1
      rw [if_pos ⟨hi, hy1⟩]
    have hp2 : ind1 x y (i + j + k) (i + k) = 1 := by
      unfold ind1
      rw [if_pos ⟨hik, hy2⟩]
    have h2 : 2 ≤ pairs x y (i + j + k) := by
      unfold pairs
      have := sumTo_ge_two (ind1 x y (i + j + k)) (i + j + k + 1) i (i + k) (by omega) (by omega) (by omega)
      rw [hp1, hp2] at this
      omega
    have := h (i + j + k)
    omega
  · intro h p
    apply Classical.byContradiction
    intro hc
    have hge : 2 ≤ pairs x y p := by omega
    have hle : ∀ i, ind1 x y p i ≤ 1 := by
      intro i
      unfold ind1
      split <;> omega
    obtain ⟨a, b, ha, hb, hab, hfa, hfb⟩ := two_of_sumTo_ge_two (ind1 x y p) (p + 1) hle hge
    have hda : d a x = 1 ∧ d (p - a) y = 1 := ind1_eq_one hfa
    have hdb : d b x = 1 ∧ d (p - b) y = 1 := ind1_eq_one hfb
    rcases Nat.lt_or_ge a b with hab' | hab'
    · have hk : 0 < b - a := by omega
      have e1 : a + (b - a) = b := by omega
      have e2 : (p - b) + (b - a) = p - a := by omega
      exact h a (p - b) (b - a) hk hda.1 (by rw [e1]; exact hdb.1) hdb.2 (by rw [e2]; exact hda.2)
    · have hk : 0 < a - b := by omega
      have e1 : b + (a - b) = a := by omega
      have e2 : (p - a) + (a - b) = p - b := by omega
      exact h b (p - a) (a - b) hk hdb.1 (by rw [e1]; exact hda.1) hda.2 (by rw [e2]; exact hdb.2)

/-- THE PRODUCT LAW.  For quiet x and y whose supports donate at most one pair to every column
(`pairs x y p ≤ 1` for every p), the product x * y is quiet.  The converse is false
(`refuted_product_iff`). -/
theorem quiet_mul_of_distinct_sums (x y : Nat) (hx : quiet x) (hy : quiet y)
    (h : ∀ p, pairs x y p ≤ 1) : quiet (x * y) := by
  intro p
  have hc : car x y p = 0 := car_zero x y p (fun j hj => by rw [← pairs_eq_raw x y j hx hy]; exact h j)
  have hr : raw x y p = pairs x y p := (pairs_eq_raw x y p hx hy).symm
  have hd : d p (x * y) = pairs x y p := by
    calc d p (x * y) = (raw x y p + car x y p) % 3 := mul_digit x y p
      _ = (pairs x y p + 0) % 3 := by rw [hc, hr]
      _ = pairs x y p := by have := h p; omega
  rw [hd]
  have := h p
  omega

/-- THE PRODUCT LAW IN THE DIFFERENCE FORM. -/
theorem quiet_mul_of_no_shared_difference (x y : Nat) (hx : quiet x) (hy : quiet y)
    (h : noSharedDiff x y) : quiet (x * y) :=
  quiet_mul_of_distinct_sums x y hx hy ((pairs_le_one_iff_no_shared x y hx hy).mpr h)

/-- THE REFUTATION HALF.  If every column below p receives at most one pair and column p receives
exactly two pairs, then column p of x * y carries the digit 2. -/
theorem two_pairs_kill (x y : Nat) (hx : quiet x) (hy : quiet y) (p : Nat)
    (h : ∀ q < p, pairs x y q ≤ 1) (hp : pairs x y p = 2) : d p (x * y) = 2 := by
  have hc : car x y p = 0 := car_zero x y p (fun j hj => by rw [← pairs_eq_raw x y j hx hy]; exact h j hj)
  have hr : raw x y p = pairs x y p := (pairs_eq_raw x y p hx hy).symm
  calc d p (x * y) = (raw x y p + car x y p) % 3 := mul_digit x y p
    _ = (pairs x y p + 0) % 3 := by rw [hc, hr]
    _ = 2 := by rw [hp]

/-- THE EXACT FORM AT THE LEAST COLUMN RECEIVING TWO PAIRS OR MORE: no carry reaches it, and its
digit is the number of pairs modulo 3 (three pairs give the digit 0 and a carry). -/
theorem least_double_digit (x y : Nat) (hx : quiet x) (hy : quiet y) (p : Nat)
    (h : ∀ q < p, pairs x y q ≤ 1) : d p (x * y) = pairs x y p % 3 := by
  have hc : car x y p = 0 := car_zero x y p (fun j hj => by rw [← pairs_eq_raw x y j hx hy]; exact h j hj)
  have hr : raw x y p = pairs x y p := (pairs_eq_raw x y p hx hy).symm
  calc d p (x * y) = (raw x y p + car x y p) % 3 := mul_digit x y p
    _ = (pairs x y p + 0) % 3 := by rw [hc, hr]
    _ = pairs x y p % 3 := by omega

/-! ### 7. Law 6: multiplication by 4 -/

/-- LAW 6 (the law of R1B in this namespace).  For quiet x the number 4 * x is quiet exactly when
x has no two adjacent digits 1. -/
theorem quiet_four_mul_iff (x : Nat) (hx : quiet x) :
    quiet (4 * x) ↔ ∀ p, ¬ (d p x = 1 ∧ d (p + 1) x = 1) :=
  R1B.quiet_mul_four_iff x hx

/-- Column 0 of 4 * x carries the digit of x (no carry enters column 0). -/
theorem four_mul_digit_zero (x : Nat) : d 0 (4 * x) = d 0 x := R1B.digit_mul_four_zero x

/-- Column p + 1 of 4 * x is the sum of the digits p + 1 and p of x: the carry of x + 3 * x is 0
in every column (R10A: the carry into column p + 1 is the digit p of x). -/
theorem four_mul_digit (x : Nat) (hx : quiet x) (p : Nat) : d (p + 1) (4 * x) = d (p + 1) x + d p x :=
  R1B.digit_mul_four x hx p

/-- The carry of the multiplication by 4 into column p + 1 is the digit p of x. -/
theorem four_mul_carry (x : Nat) (hx : quiet x) (p : Nat) : R10A.carry4 x (p + 1) = d p x :=
  R10A.carry4_succ_of_quiet x hx p

/-- A digit 2 in column i + 1 of 4 * x appears exactly at two adjacent digits 1 of x. -/
theorem four_mul_two_iff (x : Nat) (hx : quiet x) (i : Nat) :
    d (i + 1) (4 * x) = 2 ↔ d i x = 1 ∧ d (i + 1) x = 1 := by
  rw [four_mul_digit x hx i]
  have h1 := hx i
  have h2 := hx (i + 1)
  have l1 := R6C.digit_lt i x
  have l2 := R6C.digit_lt (i + 1) x
  exact ⟨fun h => by omega, fun h => by obtain ⟨r1, r2⟩ := h; omega⟩

/-! ### 8. Closure receipts -/

/-- Multiplying by a power of 3 shifts the columns and preserves quietness. -/
theorem quiet_mul_pow_iff (a x : Nat) : quiet (3 ^ a * x) ↔ quiet x := R6C.quiet_mul_pow a x

/-- THE SHIFTED SUM.  For quiet x and y the number 3 ^ a * x + y is quiet exactly when no digit 1
of x meets a digit 1 of y exactly a columns higher. -/
theorem quiet_shift_add_iff (x y : Nat) (hx : quiet x) (hy : quiet y) (a : Nat) :
    quiet (3 ^ a * x + y) ↔ ∀ p, ¬ (d p x = 1 ∧ d (p + a) y = 1) := by
  rw [quiet_add_iff (3 ^ a * x) y ((R6C.quiet_mul_pow a x).mpr hx) hy]
  constructor
  · intro h p hp
    apply h (p + a)
    rw [R6C.digit_mul_pow_ge a (p + a) x (by omega), Nat.add_sub_cancel]
    exact hp
  · intro h p hp
    by_cases hpa : a ≤ p
    · rw [R6C.digit_mul_pow_ge a p x hpa] at hp
      exact h (p - a) ⟨hp.1, by rw [Nat.sub_add_cancel hpa]; exact hp.2⟩
    · rw [R6C.digit_mul_pow_lt a p x (by omega)] at hp
      omega

/-- The digits below n, as a Boolean. -/
def quietBn (n x : Nat) : Bool := (List.range n).all (fun q => d q x != 2)

/-- The Boolean form of the digits below n. -/
theorem quietBn_iff (n x : Nat) : quietBn n x = true ↔ ∀ q, q < n → d q x ≠ 2 := by
  simp [quietBn, List.all_eq_true]

/-- THE QUIET NUMBERS BELOW 3 ^ n.  A number below 3 ^ n is quiet exactly when it is on the lane's
clean list (the numbers with trits 0 and 1 below column n). -/
theorem quiet_below_iff_cleanList (n x : Nat) (hx : x < 3 ^ n) : quiet x ↔ x ∈ R7A.cleanList n := by
  rw [R7A.cleanList_mem_iff]
  exact ⟨fun h => ⟨hx, fun q hq => h q⟩, fun h => R1D.quiet_of_lt x n hx h.2⟩

/-- THE COUNT.  Exactly 2 ^ n numbers below 3 ^ n are quiet. -/
theorem quiet_below_count (n : Nat) :
    ((List.range (3 ^ n)).filter (fun x => quietBn n x)).length = 2 ^ n := by
  refine Eq.trans (?_ : _ = (R7A.cleanList n).length) (R7A.cleanList_length n)
  apply length_eq_of_mem
  · exact nodup_filter _ _ List.nodup_range
  · exact R7A.cleanList_nodup n
  · intro x
    rw [List.mem_filter, List.mem_range, quietBn_iff]
    exact (R7A.cleanList_mem_iff n x).symm

/-- THE CANTOR FORM.  A number is quiet exactly when it is a Cantor number of some level
(`R11A.CantorSet n x`: below 3 ^ n with every digit below n at most 1). -/
theorem quiet_iff_cantorSet (x : Nat) : quiet x ↔ ∃ n, R11A.CantorSet n x := by
  constructor
  · intro h
    have hx : x < 3 ^ (x + 1) :=
      Nat.lt_of_lt_of_le (R6C.lt_pow3 x) (Nat.pow_le_pow_right (by decide) (by omega))
    have hd : ∀ p, p < x + 1 → d p x ≤ 1 := by
      intro p _
      have := h p
      have := R6C.digit_lt p x
      omega
    exact ⟨x + 1, show R11A.CantorSet (x + 1) x from ⟨hx, hd⟩⟩
  · rintro ⟨n, hc⟩
    have hc' : x < 3 ^ n ∧ ∀ p, p < n → d p x ≤ 1 := hc
    obtain ⟨hlt, hd⟩ := hc'
    exact R1D.quiet_of_lt x n hlt (fun p hp => by have := hd p hp; omega)

/-- Column p of the value of a digit string is its p-th bit (0 beyond the string). -/
theorem bval_digit (s : List Bool) : ∀ p : Nat,
    d p (R4B.bval s) = if p < s.length then R4B.bit (s.getD p false) else 0 := by
  induction s with
  | nil =>
    intro p
    rw [R4B.bval]
    show (0 : Nat) / 3 ^ p % 3 = (if p < ([] : List Bool).length then R4B.bit (List.getD [] p false) else 0)
    rw [Nat.zero_div, Nat.zero_mod, show ([] : List Bool).length = 0 from rfl, if_neg (Nat.not_lt_zero p)]
  | cons b s ih =>
    intro p
    cases p with
    | zero =>
      rw [R4B.bval, R6C.digit_zero]
      have hb := R4B.bit_lt b
      have hrhs : (if 0 < (b :: s).length then R4B.bit ((b :: s).getD 0 false) else 0)
          = R4B.bit b := if_pos (by simp)
      rw [hrhs]
      omega
    | succ p =>
      have hge := R6C.digit_add_block_ge (R4B.bit b) (R4B.bval s) 1 (p + 1)
        (Nat.lt_trans (R4B.bit_lt b) (by decide : (2 : Nat) < 3 ^ 1)) (by omega)
      rw [Nat.add_sub_cancel, Nat.pow_one] at hge
      rw [R4B.bval, hge, ih p]
      have hl : (b :: s).length = s.length + 1 := rfl
      have hget : ((b :: s).getD (p + 1) false) = s.getD p false := rfl
      by_cases h : p < s.length
      · rw [if_pos h, if_pos (show p + 1 < (b :: s).length by omega), hget]
      · rw [if_neg h, if_neg (show ¬ p + 1 < (b :: s).length by omega)]

/-- The value of a digit string is quiet. -/
theorem quiet_bval (s : List Bool) : quiet (R4B.bval s) := by
  intro p
  rw [bval_digit s p]
  by_cases hp : p < s.length
  · rw [if_pos hp]
    exact R4B.bit_ne_two _
  · rw [if_neg hp]
    exact (by decide : (0 : Nat) ≠ 2)

/-- THE BINARY-STRING FORM.  A number is quiet exactly when it is the value of a digit string
(the bijection `R4B.bval` / `R4B.bits` between binary strings and quiet numbers). -/
theorem quiet_iff_bval (x : Nat) : quiet x ↔ ∃ s, x = R4B.bval s := by
  constructor
  · intro h
    refine ⟨R4B.bits x (x + 1), ?_⟩
    have hb := R4B.bval_bits (x + 1) x (fun q _ => h q)
    have hlt : x < 3 ^ (x + 1) :=
      Nat.lt_of_lt_of_le (R6C.lt_pow3 x) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.mod_eq_of_lt hlt] at hb
    exact hb.symm
  · rintro ⟨s, rfl⟩
    exact quiet_bval s

/-! ### 9. Kernel receipts for the refuted forms -/

/-- REFUTED CUBE LAW: 10 = 101₃ is quiet, 10³ = 1000 = 1101001₃ is quiet, and 10 is neither 0
nor a power of 3. -/
theorem refuted_cube_law : quiet (10 ^ 3) ∧ 10 ≠ 0 ∧ ∀ a, 10 ≠ 3 ^ a := by
  refine ⟨R1D.quiet_of_lt (10 ^ 3) 7 (by decide) (by decide), (by decide), fun a => ?_⟩
  apply even_ne_pow_three 10 a
  decide

/-- The form of law 1 without `quiet x` is false at x = 2. -/
theorem refuted_two_mul_without_quiet : quiet (2 * 2) ∧ 2 ≠ 0 :=
  ⟨R1D.quiet_of_lt (2 * 2) 2 (by decide) (by decide), by decide⟩

/-- The form of law 3 without `quiet x` is false at x = 2. -/
theorem refuted_square_without_quiet : quiet (2 * 2) ∧ 2 ≠ 0 ∧ ∀ a, 2 ≠ 3 ^ a := by
  refine ⟨R1D.quiet_of_lt (2 * 2) 2 (by decide) (by decide), by decide, fun a => ?_⟩
  apply even_ne_pow_three 2 a
  decide

/-- The form of law 2 without `quiet y` is false at (x, y) = (0, 2). -/
theorem refuted_add_without_quiet : ¬ (quiet (0 + 2) ↔ ∀ p, ¬ (d p 0 = 1 ∧ d p 2 = 1)) := by
  intro h
  have hrhs : ∀ p, ¬ (d p 0 = 1 ∧ d p 2 = 1) := by
    intro p hp
    have h0 : d p 0 = 0 := R6C.digit_small 0 p (three_pow_pos p)
    rw [h0] at hp
    omega
  have hlhs : quiet (0 + 2) := h.mpr hrhs
  have hd : d 0 (0 + 2) = 2 := by decide
  exact hlhs 0 hd

/-- The converse of the product law is false at (x, y) = (253, 271): the product is quiet although
column 5 receives three pairs (its digit there is 0). -/
theorem refuted_product_iff : quiet (253 * 271) ∧ pairs 253 271 5 = 3 ∧ d 5 (253 * 271) = 0 := by
  refine ⟨R1D.quiet_of_lt (253 * 271) 11 (by decide) (by decide), by decide, by decide⟩

/-- The form "digit 2 at the least double column" is false at (x, y) = (31, 37): column 3 receives
three pairs, its digit is 0, and the digit 2 sits in column 4. -/
theorem refuted_two_pairs_digit : pairs 31 37 3 = 3 ∧ d 3 (31 * 37) = 0 ∧ d 4 (31 * 37) = 2 :=
  ⟨by decide, by decide, by decide⟩

/-- The form of `quiet_square_root` without the alternative K = 0 is false at K = 0. -/
theorem refuted_square_root_without_zero : quiet (4 ^ 0) ∧ quiet (2 ^ 0) :=
  ⟨R1D.quiet_of_lt (4 ^ 0) 1 (by decide) (by decide), R1D.quiet_of_lt (2 ^ 0) 1 (by decide) (by decide)⟩

/-! ### Audit: axioms of the main theorems -/

#print axioms quiet_two_mul
#print axioms add_digit
#print axioms quiet_add_iff
#print axioms square_digit_two
#print axioms quiet_square_iff
#print axioms odd_even_exponents
#print axioms quiet_square_root
#print axioms erdos_iff_not_quiet
#print axioms no_two_consecutive_quiet_powers
#print axioms no_quiet_double_of_power
#print axioms mul_digit
#print axioms quiet_mul_of_distinct_sums
#print axioms quiet_mul_of_no_shared_difference
#print axioms two_pairs_kill
#print axioms least_double_digit
#print axioms pairs_le_one_iff_no_shared
#print axioms quiet_four_mul_iff
#print axioms four_mul_carry
#print axioms quiet_mul_pow_iff
#print axioms quiet_shift_add_iff
#print axioms quiet_below_iff_cleanList
#print axioms quiet_below_count
#print axioms quiet_iff_cantorSet
#print axioms quiet_iff_bval
#print axioms refuted_cube_law
#print axioms refuted_product_iff
#print axioms refuted_two_pairs_digit

end R19A
