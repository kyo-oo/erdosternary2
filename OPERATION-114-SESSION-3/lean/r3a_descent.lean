import r1a_roof
import r1b_runs
import r2b_least

open R2B

/-
r3a_descent.lean — SELECTOR ROUND r3a — THE DESCENT COLUMN OF A LEAST COUNTEREXAMPLE (BRIDGE B
APPLIED TO THE LEAST COUNTEREXAMPLE) AND THE LOW-DIGIT LAW OF THE EXPONENT
(Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `r1a_roof`, `r1b_runs`, `r2b_least`).
No placeholders, no new axioms, no kernel-bypass tactics, no options.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed ternary digit.
The modules R1A and R1B each define `quiet x := ∀ p, d p x ≠ 2` in their own namespace; the two
are the same expression and are used through their qualified names only.

Part 1 — the descent column of a least counterexample:
  * `pow4_pred`              : 4 ^ m = 4 * 4 ^ (m - 1) for m ≥ 1;
  * `least_predecessor_loud` : the predecessor power of a least counterexample is loud;
  * `first_bad_state`        : the least alternating state of x outside {0, 1} follows a block of
                              good states (its index is a successor, since alt x 0 = 0);
  * `least_descent_column`   : for a least counterexample m, a column k of the loud power
                              4 ^ (m - 1) carrying the digit 2 is the index of the last good
                              state of 4 ^ m (`R1B.div_four_iff`, then `R1B.alt_bad_loud`);
  * `gate_of_state_selector` : a selector that keeps every least counterexample m ≥ 6 inside the
                              good states kills every exponent ≥ 5 (quietness is transported
                              down to 4 ^ (m - 1), contradicting leastness).
Part 2 — the low-digit law of the exponent (the bound variable is called `a`; the name `d` would
shadow the digit function `d` inside the statement):
  * `low_digit_pow`          : d (j + 1) (4 ^ (a * 3 ^ j)) = a for a ∈ {1, 2} (spine `theorem_I'`
                              at a = 0, i = 0: the digit is d 0 (a * e j) = a · e j mod 3);
  * `low_digit_lift`         : d (j + 1) (4 ^ K) = a whenever K % 3 ^ (j + 1) = a * 3 ^ j
                              (`four_pow_K_low`, `digit_add_multiple`);
  * `loud_of_lowest_two`     : K ≡ 2 · 3 ^ j (mod 3 ^ (j + 1)) kills 4 ^ K at column j + 1;
  * `rung_two`               : the case j = 0: K ≡ 2 (mod 3) gives d 1 (4 ^ K) = 2.

Every statement was checked with an exact Python script before it was proved.
-/

/-! ### Part 1 — the descent column of a least counterexample -/

/-- The predecessor power: 4 ^ m = 4 * 4 ^ (m - 1) for m ≥ 1. -/
theorem pow4_pred (m : Nat) (hm : 1 ≤ m) : 4 ^ m = 4 * 4 ^ (m - 1) := by
  have h : m - 1 + 1 = m := by omega
  calc 4 ^ m = 4 ^ (m - 1 + 1) := by rw [h]
    _ = 4 ^ (m - 1) * 4 := Nat.pow_succ 4 (m - 1)
    _ = 4 * 4 ^ (m - 1) := Nat.mul_comm _ _

/-- The predecessor power of a least counterexample is loud: the exponent m - 1 is at least 5
and below m. -/
theorem least_predecessor_loud (m : Nat) (hm : 6 ≤ m)
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) : ¬ R1A.quiet (4 ^ (m - 1)) :=
  hleast (m - 1) (by omega) (by omega)

/-- The first state outside {0, 1} follows a block of good states: the least index n with
alt x n ∉ {0, 1} is a successor (alt x 0 = 0), and the states with index below n are 0 or 1. -/
theorem first_bad_state (x : Nat) (h : ¬ ∀ k, R1B.alt x k = 0 ∨ R1B.alt x k = 1) :
    ∃ k, (∀ j ≤ k, R1B.alt x j = 0 ∨ R1B.alt x j = 1) ∧
      R1B.alt x (k + 1) ≠ 0 ∧ R1B.alt x (k + 1) ≠ 1 := by
  have hex : ∃ n, ¬ (R1B.alt x n = 0 ∨ R1B.alt x n = 1) := by
    apply Classical.byContradiction
    intro hc
    have hall : ∀ k, R1B.alt x k = 0 ∨ R1B.alt x k = 1 := by
      intro k
      by_cases h0 : R1B.alt x k = 0
      · exact Or.inl h0
      · by_cases h1 : R1B.alt x k = 1
        · exact Or.inr h1
        · exact absurd ⟨k, fun hg => hg.elim h0 h1⟩ hc
    exact h hall
  obtain ⟨n, hn, hmin⟩ := R1A.nat_least_witness hex
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    exact hn (Or.inl rfl)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨k, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hg : R1B.alt x j = 0 ∨ R1B.alt x j = 1
    · exact hg
    · exact absurd (hmin j hg) (by omega)
  · intro h0
    exact hn (Or.inl h0)
  · intro h1
    exact hn (Or.inr h1)

/-- THE DESCENT COLUMN OF A LEAST COUNTEREXAMPLE.  If m ≥ 6 is a least counterexample (4 ^ m is
quiet and no exponent K with 5 ≤ K < m is quiet), then the loud power 4 ^ (m - 1) has a column k
carrying the digit 2, and k is the index of the last good alternating state of 4 ^ m:
the states alt (4 ^ m) 0, ..., alt (4 ^ m) k are 0 or 1 and the next state is neither 0 nor 1. -/
theorem least_descent_column (m : Nat) (hm : 6 ≤ m) (hq : R1A.quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) :
    ∃ k, (∀ j ≤ k, R1B.alt (4 ^ m) j = 0 ∨ R1B.alt (4 ^ m) j = 1) ∧ d k (4 ^ (m - 1)) = 2 := by
  -- The binder `hq` belongs to the statement (m is a least counterexample, hence quiet);
  -- the argument itself needs only the loudness of the predecessor power.
  have _hq : R1A.quiet (4 ^ m) := hq
  have hx : 4 ^ m = 4 * 4 ^ (m - 1) := pow4_pred m (by omega)
  have hloud : ¬ R1B.quiet (4 ^ (m - 1)) := least_predecessor_loud m hm hleast
  have hbad : ¬ ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1 := fun hall =>
    hloud ((R1B.div_four_iff (4 ^ m) (4 ^ (m - 1)) hx).mpr hall)
  obtain ⟨k, hgood, h0, h1⟩ := first_bad_state (4 ^ m) hbad
  exact ⟨k, hgood, R1B.alt_bad_loud (4 ^ m) (4 ^ (m - 1)) hx k hgood h0 h1⟩

/-- SELECTOR GATE (BRIDGE B).  If every least counterexample m ≥ 6 has all its alternating states
inside {0, 1}, then no exponent K ≥ 5 is quiet.  Take the least quiet exponent m ≥ 5 (it is at
least 6 by `least_six` of r2b_least.lean, which defines its theorems at the root namespace);
the selector makes 4 ^ m = 4 · 4 ^ (m - 1) a good-state number, so
4 ^ (m - 1) is quiet by the division law (`R1B.div_four_iff`); but m - 1 is at least 5 and below m,
contradicting the leastness of m.  The hypothesis is not proved here. -/
theorem gate_of_state_selector
    (hsel : ∀ m, 6 ≤ m → R1A.quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) →
      ∀ k, R1B.alt (4 ^ m) k = 0 ∨ R1B.alt (4 ^ m) k = 1) :
    ∀ K, 5 ≤ K → ¬ R1A.quiet (4 ^ K) := by
  intro K hK hq
  obtain ⟨m, ⟨hm5, hmq⟩, hmin⟩ :=
    R1A.nat_least_witness (p := fun K => 5 ≤ K ∧ R1A.quiet (4 ^ K)) ⟨K, hK, hq⟩
  have hleast : ∀ k, 5 ≤ k → k < m → ¬ R1A.quiet (4 ^ k) := by
    intro k h5 hkm hqk
    exact absurd (hmin k ⟨h5, hqk⟩) (by omega)
  have h6 : 6 ≤ m := least_six m hm5 hmq hleast
  have hall := hsel m h6 hmq hleast
  have hx : 4 ^ m = 4 * 4 ^ (m - 1) := pow4_pred m (by omega)
  have hq' : R1A.quiet (4 ^ (m - 1)) := (R1B.div_four_iff (4 ^ m) (4 ^ (m - 1)) hx).mpr hall
  exact hleast (m - 1) (by omega) (by omega) hq'

/-! ### Part 2 — the low-digit law of the exponent -/

/-- THE LOW DIGIT OF 4 ^ (a · 3 ^ j).  For a ∈ {1, 2} the digit of 4 ^ (a * 3 ^ j) in column
j + 1 is a: by the exact spine (`theorem_I'` at a = 0, i = 0) it is digit 0 of the linear
observation a · e j, and e j ≡ 1 (mod 3) (`e_mod_three`). -/
theorem low_digit_pow (j a : Nat) (ha : a = 1 ∨ a = 2) : d (j + 1) (4 ^ (a * 3 ^ j)) = a := by
  have h0 : 4 ^ 0 < 3 ^ (j + 1) := by
    rw [Nat.pow_zero, Nat.pow_succ]
    have hpos := three_pow_pos j
    omega
  have hmain : d (j + 1) (4 ^ (3 ^ j * a)) = d 0 (a * e j) := by
    have h := theorem_I' 0 a j 0 h0 (Nat.zero_le j)
    rw [Nat.add_zero, Nat.zero_add, Nat.pow_zero, Nat.one_mul] at h
    exact h
  have hcomm : a * 3 ^ j = 3 ^ j * a := Nat.mul_comm a (3 ^ j)
  rw [hcomm, hmain, R1B.digit_zero, Nat.mul_mod, e_mod_three, Nat.mul_one, Nat.mod_mod]
  rcases ha with rfl | rfl
  · decide
  · decide

/-- THE LOW-DIGIT LAW OF THE EXPONENT.  If K ≡ a · 3 ^ j (mod 3 ^ (j + 1)) with a ∈ {1, 2}, then
the digit of 4 ^ K in column j + 1 is a: K = a · 3 ^ j + 3 ^ (j + 1) · t, the factor belonging to
3 ^ (j + 1) · t changes 4 ^ (a · 3 ^ j) by a multiple of 3 ^ (j + 2) (`four_pow_K_low`), which no
digit in columns ≤ j + 1 sees (`digit_add_multiple`). -/
theorem low_digit_lift (K j a : Nat) (ha : a = 1 ∨ a = 2) (h : K % 3 ^ (j + 1) = a * 3 ^ j) :
    d (j + 1) (4 ^ K) = a := by
  obtain ⟨W, hW⟩ := four_pow_K_low (a * 3 ^ j) (K / 3 ^ (j + 1)) (j + 1)
  have hK : K = a * 3 ^ j + 3 ^ (j + 1) * (K / 3 ^ (j + 1)) := by
    have hmd := Nat.mod_add_div K (3 ^ (j + 1))
    rw [h] at hmd
    exact hmd.symm
  rw [hK, hW, digit_add_multiple (4 ^ (a * 3 ^ j)) W (j + 1) (j + 1) (by omega)]
  exact low_digit_pow j a ha

/-- LOUDEST LOW DIGIT.  Every exponent K ≡ 2 · 3 ^ j (mod 3 ^ (j + 1)) is loud: 4 ^ K carries
the digit 2 in column j + 1. -/
theorem loud_of_lowest_two (K j : Nat) (h : K % 3 ^ (j + 1) = 2 * 3 ^ j) : ¬ R1A.quiet (4 ^ K) :=
  fun hq => hq (j + 1) (low_digit_lift K j 2 (Or.inr rfl) h)

/-- The first rung (j = 0): every exponent K ≡ 2 (mod 3) gives d 1 (4 ^ K) = 2. -/
theorem rung_two (K : Nat) (h : K % 3 = 2) : d 1 (4 ^ K) = 2 :=
  low_digit_lift K 0 2 (Or.inr rfl) (by
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    exact h)

/-! ### Audit: axioms of every theorem in this file -/

#print axioms pow4_pred
#print axioms least_predecessor_loud
#print axioms first_bad_state
#print axioms least_descent_column
#print axioms gate_of_state_selector
#print axioms low_digit_pow
#print axioms low_digit_lift
#print axioms loud_of_lowest_two
#print axioms rung_two
