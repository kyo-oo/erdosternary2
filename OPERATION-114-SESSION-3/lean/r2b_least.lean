import r1a_roof
import r1c_tree_gate
import r1d_statement

namespace R2B

/-
r2b_least.lean — SELECTOR ROUND r2b — THE PORTRAIT OF A LEAST COUNTEREXAMPLE, THE MONOLITH'S
CONJECTURE FROM THE SINGLE TREE PROPOSITION, AND THE SPARSITY OF THE QUIET EXPONENTS
(Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `r1a_roof`, `r1c_tree_gate`, `r1d_statement`).
No placeholders, no new axioms, no kernel-bypass tactics, no options.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed ternary digit.
The three round-1 modules each define `quiet x := ∀ p, d p x ≠ 2` inside their own namespace
(`R1A.quiet`, `R1C.quiet`, `R1D.quiet`); the three are the same expression and are used
through their qualified names only.

Part 1 — the portrait of a least counterexample (a quiet exponent m ≥ 5 with no quiet
exponent K with 5 ≤ K < m):
  * `loud_five`            : 4 ^ 5 = 1024 = 1101221₃ is loud (column 1 carries the digit 2);
  * `least_six`            : m is at least 6;
  * `least_mod_three`      : m is not ≡ 2 (mod 3): every exponent ≡ 2 (mod 3) dies at column 1
                             (`four_pow_3q_mod9`, `four_pow_3q2`, `d1_of_mod9`);
  * `least_in_tree`        : m lies in level 2 * m of the survivor tree;
  * `least_every_level`    : m mod 3 ^ n lies in level n + 1 of the tree for every n;
  * `least_no_cut`         : m admits no proper cut;
  * `least_portrait`       : all of the above in one statement.
Part 2 — the single remaining proposition:
  * `TreeGate`             : no integer point K ≥ 5 lies in level 2 * K of the survivor tree;
  * `tree_gate_iff_gate`   : `TreeGate` ↔ the gate `R1D.Gate`;
  * `erdos_ternary_2_of_tree_gate`, `erdos_ternary_2_iff_tree_gate` : the monolith's
                             conjecture `R1D.ErdosTernary2` from (and equivalent to) `TreeGate`.
Part 3 — sparsity:
  * `quiet_below_three_pow` : a duplicate-free list of quiet exponents below 3 ^ (n + 1) has
                             at most 2 ^ (n + 2) members.
-/

/-! ### Part 1 — the portrait of a least counterexample -/

/-- 4 ^ 5 = 1024 = 1101221₃ is loud: column 1 carries the digit 2. -/
theorem loud_five : ¬ R1A.quiet (4 ^ 5) := by
  intro hq
  exact hq 1 (by decide)

/-- A quiet exponent m ≥ 5 below which no exponent ≥ 5 is quiet is at least 6 (5 is loud). -/
theorem least_six (m : Nat) (hm : 5 ≤ m) (hq : R1A.quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) : 6 ≤ m := by
  -- The binder `hleast` belongs to the statement (it is what the portrait carries);
  -- the argument itself needs `hm`, `hq` and the loudness of the exponent 5.
  have _hleast : ∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K) := hleast
  by_cases h5 : m = 5
  · subst h5
    exact absurd hq loud_five
  · have h6 : 5 < m := Nat.lt_of_le_of_ne hm (Ne.symm h5)
    omega

/-- 4 ^ (3 * q) ≡ 1 (mod 9): the order of 4 modulo 9 is 3 (induction on q). -/
theorem four_pow_3q_mod9 (q : Nat) : 4 ^ (3 * q) % 9 = 1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h1 : 3 * (q + 1) = 3 * q + 3 := by omega
    have h2 : 4 ^ (3 * (q + 1)) = 4 ^ (3 * q) * 64 :=
      calc 4 ^ (3 * (q + 1)) = 4 ^ (3 * q + 3) := by rw [h1]
        _ = 4 ^ (3 * q) * 4 ^ 3 := Nat.pow_add 4 (3 * q) 3
        _ = 4 ^ (3 * q) * 64 := rfl
    rw [h2, Nat.mul_mod, ih]

/-- Every exponent ≡ 2 (mod 3): 4 ^ (3 * q + 2) ≡ 7 (mod 9). -/
theorem four_pow_3q2 (q : Nat) : 4 ^ (3 * q + 2) % 9 = 7 := by
  have h1 : 4 ^ (3 * q + 2) = 4 ^ (3 * q) * 16 :=
    calc 4 ^ (3 * q + 2) = 4 ^ (3 * q) * 4 ^ 2 := Nat.pow_add 4 (3 * q) 2
      _ = 4 ^ (3 * q) * 16 := rfl
  rw [h1, Nat.mul_mod, four_pow_3q_mod9]

/-- Column 1 of a number ≡ 7 (mod 9) is 2 (7 = 21₃). -/
theorem d1_of_mod9 {x : Nat} (h : x % 9 = 7) : d 1 x = 2 :=
  calc d 1 x = d 1 7 :=
      digit_eq_of_mod (k := 2) (p := 1) (by omega)
        (by rw [show (3 : Nat) ^ 2 = 9 from rfl]; exact h)
    _ = 2 := by decide

/-- A quiet exponent m ≥ 5 is not ≡ 2 (mod 3): such exponents die at column 1. -/
theorem least_mod_three (m : Nat) (hm : 5 ≤ m) (hq : R1A.quiet (4 ^ m)) :
    m % 3 = 0 ∨ m % 3 = 1 := by
  -- The binder `hm` belongs to the statement; the argument needs only `hq`.
  have _hm : 5 ≤ m := hm
  rcases Nat.lt_or_ge (m % 3) 2 with h | h
  · omega
  · exfalso
    have hsplit : m = 3 * (m / 3) + 2 := by omega
    have hm9 : 4 ^ m % 9 = 7 := by
      rw [hsplit]
      exact four_pow_3q2 (m / 3)
    exact hq 1 (d1_of_mod9 hm9)

/-- A quiet exponent lies in its own level of the survivor tree: m ∈ surv (2 * m).
(The exponent 0 is quiet and 0 is the single member of level 0.) -/
theorem least_in_tree (m : Nat) (hq : R1A.quiet (4 ^ m)) : m ∈ surv (2 * m) := by
  by_cases hm : 1 ≤ m
  · exact (R1C.quiet_iff_surv m hm).mp hq
  · have hm0 : m = 0 := by omega
    subst hm0
    exact List.mem_singleton.mpr rfl

/-- Every quiet exponent lies in every level of the survivor tree, modulo the level's period:
m mod 3 ^ n ∈ surv (n + 1) for every n. -/
theorem least_every_level (m : Nat) (hq : R1A.quiet (4 ^ m)) (n : Nat) :
    m % 3 ^ n ∈ surv (n + 1) :=
  R1C.quiet_surv_mod n m hq

/-- A least counterexample admits no proper cut. -/
theorem least_no_cut (m : Nat) (hm : 5 ≤ m) (hq : R1A.quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) (L : Nat) : ¬ R1A.ProperCut m L :=
  R1A.least_counterexample_no_cut m hm hq hleast L

/-- THE PORTRAIT OF A LEAST COUNTEREXAMPLE.  If m ≥ 5 is quiet and no exponent K with
5 ≤ K < m is quiet, then: 6 ≤ m; m ≢ 2 (mod 3); m lies in level 2 * m of the survivor tree;
m mod 3 ^ n lies in level n + 1 for every n; and m admits no proper cut at any depth. -/
theorem least_portrait (m : Nat) (hm : 5 ≤ m) (hq : R1A.quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ R1A.quiet (4 ^ K)) :
    6 ≤ m ∧ (m % 3 = 0 ∨ m % 3 = 1) ∧ m ∈ surv (2 * m) ∧
      (∀ n, m % 3 ^ n ∈ surv (n + 1)) ∧ ∀ L, ¬ R1A.ProperCut m L :=
  ⟨least_six m hm hq hleast, least_mod_three m hm hq, least_in_tree m hq,
    least_every_level m hq, least_no_cut m hm hq hleast⟩

/-! ### Part 2 — the single remaining proposition -/

/-- THE SINGLE REMAINING PROPOSITION: no integer point K ≥ 5 lies in level 2 * K of the
survivor tree (the gate in tree form, `R1C.gate_iff_tree`). -/
def TreeGate : Prop := ¬ ∃ K, 5 ≤ K ∧ K ∈ surv (2 * K)

/-- The tree proposition is the gate: no quiet power of 4 for K ≥ 5. -/
theorem tree_gate_iff_gate : TreeGate ↔ R1D.Gate := by
  constructor
  · intro h K hK
    exact (R1C.gate_iff_tree.mpr h) K hK
  · intro h
    exact R1C.gate_iff_tree.mp h

/-- The monolith's conjecture (every 2 ^ n, n ≥ 9, carries a ternary digit 2) from the tree
proposition. -/
theorem erdos_ternary_2_of_tree_gate (h : TreeGate) : R1D.ErdosTernary2 :=
  R1D.erdos_ternary_2_universal (tree_gate_iff_gate.mp h)

/-- The monolith's conjecture and the tree proposition are equivalent.  From the conjecture:
a point K ≥ 5 of level 2 * K makes 4 ^ K quiet (`R1C.quiet_iff_surv`), while the conjecture
gives a digit 2 of 2 ^ (2 * K) = 4 ^ K (`R1D.two_pow_two_mul`, `R1D.noTernaryTwo_false_iff`). -/
theorem erdos_ternary_2_iff_tree_gate : R1D.ErdosTernary2 ↔ TreeGate := by
  constructor
  · intro h hex
    obtain ⟨K, hK5, hmem⟩ := hex
    have h1K : 1 ≤ K := by omega
    have hq : R1A.quiet (4 ^ K) := (R1C.quiet_iff_surv K h1K).mpr hmem
    have h9 : 9 ≤ 2 * K := by omega
    have hf := h (2 * K) h9
    obtain ⟨p, hp⟩ := (R1D.noTernaryTwo_false_iff (2 ^ (2 * K))).mp hf
    rw [R1D.two_pow_two_mul K] at hp
    exact hq p hp
  · exact erdos_ternary_2_of_tree_gate

/-! ### Part 3 — the sparsity of the quiet exponents -/

/-- SPARSITY: a duplicate-free list of quiet exponents below 3 ^ (n + 1) has at most
2 ^ (n + 2) members (`R1C.quiet_exponents_bound` at N = 3 ^ (n + 1), where
3 ^ (n + 1) / 3 ^ n = 3). -/
theorem quiet_below_three_pow (n : Nat) (l : List Nat) (hl : l.Nodup)
    (h : ∀ K ∈ l, K < 3 ^ (n + 1) ∧ R1A.quiet (4 ^ K)) : l.length ≤ 2 ^ (n + 2) := by
  have hdiv : 3 ^ (n + 1) / 3 ^ n = 3 := by
    rw [Nat.pow_succ, Nat.mul_div_cancel_left _ (three_pow_pos n)]
  have h2 : (2 : Nat) ^ 2 = 4 := by decide
  have hpow : 2 ^ (n + 2) = 2 ^ n * 4 := by
    rw [Nat.pow_add, h2]
  calc l.length ≤ 2 ^ n * (3 ^ (n + 1) / 3 ^ n + 1) :=
        R1C.quiet_exponents_bound n (3 ^ (n + 1)) l hl h
    _ = 2 ^ n * (3 + 1) := by rw [hdiv]
    _ = 2 ^ n * 4 := rfl
    _ = 2 ^ (n + 2) := hpow.symm

/-! ### Audit: axioms of every theorem in this file -/

#print axioms loud_five
#print axioms least_six
#print axioms four_pow_3q_mod9
#print axioms four_pow_3q2
#print axioms d1_of_mod9
#print axioms least_mod_three
#print axioms least_in_tree
#print axioms least_every_level
#print axioms least_no_cut
#print axioms least_portrait
#print axioms tree_gate_iff_gate
#print axioms erdos_ternary_2_of_tree_gate
#print axioms erdos_ternary_2_iff_tree_gate
#print axioms quiet_below_three_pow

end R2B
