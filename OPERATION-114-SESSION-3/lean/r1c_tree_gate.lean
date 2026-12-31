import quiet_tree

/-
r1c_tree_gate.lean — finite determination of quietness, the gate of the powers-of-4 problem
written as an integer-point exclusion in the survivor tree, and the density law of the quiet
exponents (Operation 114, session 3, selector round r1c).

Lean 4.33.0-rc2 core only (plus `spine.lean` and `quiet_tree.lean`, same toolchain).
No placeholders, no new axioms, kernel evaluation only on closed numerals.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.
`quiet x` : no ternary digit of x equals 2.

Part 1 (finite determination and the gate):
  * `four_pow_lt`       : 4 ^ K < 3 ^ (2 * K) for K ≥ 1, so every digit of 4 ^ K at a column
                          ≥ 2 * K vanishes (`digit_zero_of_lt`);
  * `quiet_iff_finite`  : quietness of 4 ^ K is decided by its digits below column 2 * K;
  * `quietN_mod`        : the digits below column n + 1 depend only on the exponent mod 3 ^ n;
  * `quiet_iff_surv`    : quiet (4 ^ K) ↔ K is a member of level 2 * K of the survivor tree;
  * `gate_iff_tree`, `erdos_pow4_iff_tree` : the gate and the full conjecture, written as the
                          absence of an integer point K ≥ 5 in level 2 * K of the tree.

Part 2 (density law): see the second half of the file.
-/

/-- All ternary digits of x lie in {0, 1}. -/
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

/-! ### Part 1 — finite determination of quietness -/

/-- For K ≥ 1 the power 4 ^ K is below 3 ^ (2 * K) (induction on K; 4 < 9 and 4 < 9 again). -/
theorem four_pow_lt (K : Nat) (hK : 1 ≤ K) : 4 ^ K < 3 ^ (2 * K) := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK0 : K = 0
    · subst hK0
      decide
    · have e1 : 4 ^ (K + 1) = 4 ^ K * 4 := Nat.pow_succ 4 K
      have e2 : 3 ^ (2 * (K + 1)) = 3 ^ (2 * K) * 9 := by
        have h3 : 3 ^ 2 = 9 := by decide
        rw [show 2 * (K + 1) = 2 * K + 2 from by omega, Nat.pow_add, h3]
      have e3 := ih (by omega)
      omega

/-- A number below 3 ^ p has digit 0 in column p. -/
theorem digit_zero_of_lt {p x : Nat} (h : x < 3 ^ p) : d p x = 0 := by
  unfold d
  rw [Nat.div_eq_of_lt h]
  omega

/-- The powers of 3 are monotone in the exponent. -/
theorem three_pow_le_of_le {m n : Nat} (h : m ≤ n) : 3 ^ m ≤ 3 ^ n :=
  Nat.le_of_dvd (three_pow_pos n) (Nat.pow_dvd_pow 3 h)

/-- K < 3 ^ K. -/
theorem lt_three_pow (K : Nat) : K < 3 ^ K := by
  induction K with
  | zero => exact three_pow_pos 0
  | succ K ih =>
    have h2 : 3 ^ (K + 1) = 3 ^ K * 3 := Nat.pow_succ 3 K
    omega

/-- FINITE DETERMINATION: for K ≥ 1, quietness of 4 ^ K is decided by its digits below column
2 * K (every digit at a column ≥ 2 * K is 0). -/
theorem quiet_iff_finite (K : Nat) (hK : 1 ≤ K) : quiet (4 ^ K) ↔ quietN (2 * K) K := by
  constructor
  · intro h q hq
    exact h q
  · intro h p
    by_cases hp : p < 2 * K
    · exact h p hp
    · have hlt : 4 ^ K < 3 ^ p :=
        lt_of_lt_of_le (four_pow_lt K hK) (three_pow_le_of_le (show 2 * K ≤ p by omega))
      rw [digit_zero_of_lt hlt]
      decide

/-- PERIODICITY: the digits of 4 ^ K below column n + 1 depend only on K mod 3 ^ n. -/
theorem quietN_mod (n K : Nat) : quietN (n + 1) (K % 3 ^ n) ↔ quietN (n + 1) K := by
  have hK : K = lift n (K % 3 ^ n) (K / 3 ^ n) := by
    dsimp [lift]
    rw [Nat.mul_comm]
    exact (Nat.mod_add_div K (3 ^ n)).symm
  have key : ∀ q, q ≤ n → d q (4 ^ K) = d q (4 ^ (K % 3 ^ n)) := by
    intro q hq
    have h1 : d q (4 ^ (lift n (K % 3 ^ n) (K / 3 ^ n))) = d q (4 ^ (K % 3 ^ n)) :=
      digits_lift n _ _ hq
    rw [← hK] at h1
    exact h1
  constructor
  · intro h q hq
    rw [key q (by omega)]
    exact h q hq
  · intro h q hq
    rw [← key q (by omega)]
    exact h q hq

/-- TREE FORM: for K ≥ 1, quiet (4 ^ K) ↔ K is a member of level 2 * K of the survivor tree. -/
theorem quiet_iff_surv (K : Nat) (hK : 1 ≤ K) : quiet (4 ^ K) ↔ K ∈ surv (2 * K) := by
  have hm := surv_mem (2 * K - 1) K
  rw [show (2 * K - 1) + 1 = 2 * K from by omega] at hm
  rw [hm]
  constructor
  · intro h
    refine ⟨?_, (quiet_iff_finite K hK).mp h⟩
    exact lt_of_lt_of_le (lt_three_pow K) (three_pow_le_of_le (show K ≤ 2 * K - 1 by omega))
  · intro h
    exact (quiet_iff_finite K hK).mpr h.2

/-- A number that is not quiet has a digit 2 (classical). -/
theorem not_quiet_iff (x : Nat) : ¬ quiet x ↔ ∃ p, d p x = 2 := by
  constructor
  · intro h
    exact Classical.byContradiction fun hc => h fun p hdp => hc ⟨p, hdp⟩
  · intro h
    rintro ⟨p, hp⟩ hq
    exact hq p hp

/-- THE GATE IN TREE FORM: "no quiet power of 4 for K ≥ 5" ↔ "no integer point K ≥ 5 in level
2 * K of the survivor tree". -/
theorem gate_iff_tree :
    (∀ K, 5 ≤ K → ¬ quiet (4 ^ K)) ↔ ¬ ∃ K, 5 ≤ K ∧ K ∈ surv (2 * K) := by
  constructor
  · intro h hex
    obtain ⟨K, hK5, hmem⟩ := hex
    exact h K hK5 ((quiet_iff_surv K (by omega)).mpr hmem)
  · intro h K hK5 hq
    exact h ⟨K, hK5, (quiet_iff_surv K (by omega)).mp hq⟩

/-- The Erdős ternary conjecture for powers of 4, written as the absence of an integer point
K ≥ 5 in level 2 * K of the survivor tree. -/
theorem erdos_pow4_iff_tree :
    (∀ K, 5 ≤ K → ∃ p, d p (4 ^ K) = 2) ↔ ¬ ∃ K, 5 ≤ K ∧ K ∈ surv (2 * K) := by
  constructor
  · intro h
    refine gate_iff_tree.mp fun K hK5 hq => ?_
    exact (not_quiet_iff _).mpr (h K hK5) hq
  · intro h K hK5
    exact (not_quiet_iff _).mp ((gate_iff_tree.mpr h) K hK5)

/-! ### Audit -/

#print axioms four_pow_lt
#print axioms digit_zero_of_lt
#print axioms three_pow_le_of_le
#print axioms lt_three_pow
#print axioms quiet_iff_finite
#print axioms quietN_mod
#print axioms quiet_iff_surv
#print axioms not_quiet_iff
#print axioms gate_iff_tree
#print axioms erdos_pow4_iff_tree
