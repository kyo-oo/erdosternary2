import spine

namespace R1A

/-
r1a_roof.lean — SELECTOR ROUND r1a — THE ROOF-CUT DESCENT (BRIDGE A) AND THE LEAST COUNTEREXAMPLE

Lean 4.33.0-rc2 core only (imports `spine`). No placeholders, no new axioms, no kernel-bypass
tactics, no options. Sections 1 to 4 and 7 are closed unconditional statements; section 5
describes a hypothetical least counterexample; section 6 consists of implications whose
hypotheses (a selector) are not proved here.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed ternary digit.
`quiet x` : no ternary digit of x equals 2.

Contents.
  1. Roof congruence: 4 ^ (r + 3 ^ L * t) ≡ 4 ^ r (mod 3 ^ (L + 1)); equal digits in columns ≤ L.
  2. Digits above the size of a number vanish.
  3. Bridge A (roof-cut descent): below the roof 3 ^ (L + 1), quietness of 4 ^ (r + 3 ^ L * t)
     descends to 4 ^ r.  Modular form for the remainder K % 3 ^ L.
  4. The paid set: exponents 0, 1, 4 are quiet; exponents 2, 3 are loud.
  5. Proper cuts: a least counterexample admits no proper cut; a proper cut kills its exponent.
  6. Selector certificates: a selector of proper cuts (or any selector with the least-counterexample
     property) kills every exponent ≥ 5.
  7. Loud witnesses: the Erdős statement for powers of 4 from a cut selector.
-/

/-- All ternary digits of x lie in {0, 1}. -/
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

/-! ### 1. Roof congruence -/

/-- Roof congruence: the low block 4 ^ r is untouched modulo the roof 3 ^ (L + 1). -/
theorem roof_mod (r t L : Nat) : 4 ^ (r + 3 ^ L * t) % 3 ^ (L + 1) = 4 ^ r % 3 ^ (L + 1) := by
  obtain ⟨W, hW⟩ := four_pow_K_low r t L
  rw [hW, Nat.add_mul_mod_self_left]

/-- The digits of 4 ^ (r + 3 ^ L * t) in every column p ≤ L are those of 4 ^ r. -/
theorem digits_roof (r t L p : Nat) (hp : p ≤ L) :
    d p (4 ^ (r + 3 ^ L * t)) = d p (4 ^ r) :=
  digit_eq_of_mod (k := L + 1) (p := p) (by omega) (roof_mod r t L)

/-! ### 2. Vanishing digits -/

/-- A number below 3 ^ p has digit 0 in column p. -/
theorem digit_zero_of_lt {p x : Nat} (h : x < 3 ^ p) : d p x = 0 := by
  show x / 3 ^ p % 3 = 0
  rw [Nat.div_eq_of_lt h, Nat.zero_mod]

/-- The powers of 3 are monotone. -/
theorem three_pow_le {p q : Nat} (h : p ≤ q) : 3 ^ p ≤ 3 ^ q :=
  Nat.pow_le_pow_right (show 0 < 3 by decide) h

/-- A number below 3 ^ p has digit 0 in every column q ≥ p. -/
theorem digits_above_of_lt {p x q : Nat} (h : x < 3 ^ p) (hq : p ≤ q) : d q x = 0 :=
  digit_zero_of_lt (Nat.lt_of_lt_of_le h (three_pow_le hq))

/-! ### 3. Bridge A: the roof-cut descent -/

/-- BRIDGE A.  If 4 ^ r < 3 ^ (L + 1) and 4 ^ (r + 3 ^ L * t) is quiet, then 4 ^ r is quiet:
in columns p ≤ L the two powers have the same digits, and in columns p > L the digits of 4 ^ r
vanish. -/
theorem roof_descent (r t L : Nat) (h : 4 ^ r < 3 ^ (L + 1)) (hq : quiet (4 ^ (r + 3 ^ L * t))) :
    quiet (4 ^ r) := by
  intro p hp
  by_cases hple : p ≤ L
  · rw [← digits_roof r t L p hple] at hp
    exact hq p hp
  · have hvan : d p (4 ^ r) = 0 := digits_above_of_lt h (show L + 1 ≤ p by omega)
    rw [hvan] at hp
    omega

/-- Bridge A in modular form: cutting the exponent K below the roof 3 ^ (L + 1) preserves quietness. -/
theorem roof_descent_mod (K L : Nat) (h : 4 ^ (K % 3 ^ L) < 3 ^ (L + 1)) (hq : quiet (4 ^ K)) :
    quiet (4 ^ (K % 3 ^ L)) := by
  have hmk : 4 ^ (K % 3 ^ L + 3 ^ L * (K / 3 ^ L)) = 4 ^ K := by
    rw [Nat.mod_add_div K (3 ^ L)]
  have hq' : quiet (4 ^ (K % 3 ^ L + 3 ^ L * (K / 3 ^ L))) := by
    rw [hmk]
    exact hq
  exact roof_descent (K % 3 ^ L) (K / 3 ^ L) L h hq'

/-! ### 4. The paid set -/

/-- A number below 3 ^ n is quiet as soon as its columns 0 .. n - 1 carry no digit 2. -/
theorem quiet_of_lt {x n : Nat} (h : x < 3 ^ n) (hlow : ∀ p, p < n → d p x ≠ 2) : quiet x := by
  intro p
  by_cases hlt : p < n
  · exact hlow p hlt
  · rw [digits_above_of_lt h (show n ≤ p by omega)]
    decide

/-- 4 ^ 0 = 1 = 1₃ is quiet. -/
theorem quiet_zero : quiet (4 ^ 0) := by
  rw [Nat.pow_zero]
  refine quiet_of_lt (show 1 < 3 ^ 1 by decide) ?_
  intro p hp
  obtain rfl : p = 0 := by omega
  decide

/-- 4 ^ 1 = 4 = 11₃ is quiet. -/
theorem quiet_one : quiet (4 ^ 1) := by
  rw [Nat.pow_one]
  refine quiet_of_lt (show 4 < 3 ^ 2 by decide) ?_
  intro p hp
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · decide
  · decide

/-- 4 ^ 4 = 256 = 100111₃ is quiet: columns ≥ 7 vanish (256 < 3 ^ 7), columns ≤ 6 by decide. -/
theorem quiet_four : quiet (4 ^ 4) := by
  have h4 : (4 : Nat) ^ 4 = 256 := by decide
  rw [h4]
  refine quiet_of_lt (show 256 < 3 ^ 7 by decide) ?_
  intro p hp
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- 4 ^ 2 = 16 = 121₃ is loud: column 1 carries the digit 2. -/
theorem loud_two : ¬ quiet (4 ^ 2) := by
  intro hq
  exact hq 1 (by decide)

/-- 4 ^ 3 = 64 = 2101₃ is loud: column 3 carries the digit 2. -/
theorem loud_three : ¬ quiet (4 ^ 3) := by
  intro hq
  exact hq 3 (by decide)

/-! ### 5. Proper cuts -/

/-- A proper cut of m at depth L: the roof 3 ^ (L + 1) covers the remainder m % 3 ^ L,
the cut changes the exponent, and the remainder lies outside the paid set {0, 1, 4}. -/
def ProperCut (m L : Nat) : Prop :=
  4 ^ (m % 3 ^ L) < 3 ^ (L + 1) ∧ m % 3 ^ L ≠ m ∧
    ¬ (m % 3 ^ L = 0 ∨ m % 3 ^ L = 1 ∨ m % 3 ^ L = 4)

/-- A least counterexample admits no proper cut.  The cut makes 4 ^ (m % 3 ^ L) quiet
(bridge A); the remainder is below m, so it is 2 or 3 (loud) or at least 5 (a smaller counterexample). -/
theorem least_counterexample_no_cut (m : Nat) (hm : 5 ≤ m) (hq : quiet (4 ^ m))
    (hleast : ∀ K, 5 ≤ K → K < m → ¬ quiet (4 ^ K)) (L : Nat) : ¬ ProperCut m L := by
  -- The binder `hm` belongs to the statement (it is what `cut_selector` has available);
  -- the argument itself needs only `hq` and `hleast`, so `hm` is recorded and not used further.
  have _hm : 5 ≤ m := hm
  intro hcut
  obtain ⟨hroof, hne, hnot⟩ := hcut
  have hqr : quiet (4 ^ (m % 3 ^ L)) := roof_descent_mod m L hroof hq
  have hlt : m % 3 ^ L < m := Nat.lt_of_le_of_ne (Nat.mod_le m (3 ^ L)) hne
  by_cases h5 : 5 ≤ m % 3 ^ L
  · exact hleast (m % 3 ^ L) h5 hlt hqr
  · have hr : m % 3 ^ L = 2 ∨ m % 3 ^ L = 3 := by omega
    obtain hr2 | hr3 := hr
    · rw [hr2] at hqr
      exact loud_two hqr
    · rw [hr3] at hqr
      exact loud_three hqr

/-- A proper cut of m kills 4 ^ m, provided m is a least counterexample whenever it is quiet. -/
theorem cut_selector (m : Nat) (hm : 5 ≤ m) (hleast : ∀ K, 5 ≤ K → K < m → ¬ quiet (4 ^ K))
    (L : Nat) (hcut : ProperCut m L) : ¬ quiet (4 ^ m) := by
  intro hq
  exact least_counterexample_no_cut m hm hq hleast L hcut

/-! ### 6. Selector certificates -/

/-- Least-witness principle: a predicate on ℕ that holds somewhere holds least somewhere.
(Lean core v4.33 has no `Nat.find`; this is the same statement, by strong induction.) -/
theorem nat_least_witness {p : Nat → Prop} (hex : ∃ n, p n) : ∃ m, p m ∧ ∀ k, p k → m ≤ k := by
  have key : ∀ n, p n → ∃ m, p m ∧ ∀ k, p k → m ≤ k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hsmall : ∃ k, k < n ∧ p k
      · obtain ⟨k, hkn, hk⟩ := hsmall
        obtain ⟨m, hm, hmin⟩ := ih k hkn hk
        exact ⟨m, hm, hmin⟩
      · refine ⟨n, hn, ?_⟩
        intro k hk
        rcases Nat.lt_or_ge k n with hlt | hge
        · exact (hsmall ⟨k, hlt, hk⟩).elim
        · exact hge
  obtain ⟨n, hn⟩ := hex
  exact key n hn

/-- SELECTOR CERTIFICATE.  If every quiet exponent m ≥ 5 that is least among the quiet
exponents ≥ 5 admits a proper cut, then no exponent ≥ 5 is quiet: take the least quiet exponent.
The hypothesis is not proved here. -/
theorem gate_of_cut_selector
    (hsel : ∀ m, 5 ≤ m → quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ quiet (4 ^ K)) → ∃ L, ProperCut m L) :
    ∀ K, 5 ≤ K → ¬ quiet (4 ^ K) := by
  intro K hK hq
  obtain ⟨m, ⟨hm5, hmq⟩, hmin⟩ :=
    nat_least_witness (p := fun K => 5 ≤ K ∧ quiet (4 ^ K)) ⟨K, hK, hq⟩
  have hleast : ∀ k, 5 ≤ k → k < m → ¬ quiet (4 ^ k) := by
    intro k h5 hkm hqk
    exact absurd (hmin k ⟨h5, hqk⟩) (by omega)
  obtain ⟨L, hL⟩ := hsel m hm5 hmq hleast
  exact cut_selector m hm5 hleast L hL hmq

/-- GENERAL GATE.  Any selector that refutes every least counterexample kills every exponent ≥ 5
(strong induction on the exponent). -/
theorem gate_of_selector
    (hsel : ∀ m, 5 ≤ m → (∀ K, 5 ≤ K → K < m → ¬ quiet (4 ^ K)) → quiet (4 ^ m) → False) :
    ∀ K, 5 ≤ K → ¬ quiet (4 ^ K) := by
  intro K
  induction K using Nat.strongRecOn with
  | ind m ih =>
    intro h5 hq
    exact hsel m h5 (fun k h5k hk => ih k hk h5k) hq

/-! ### 7. Loud witnesses -/

/-- A loud power of 4 has a column carrying the digit 2. -/
theorem loud_witness (K : Nat) (h : ¬ quiet (4 ^ K)) : ∃ p, d p (4 ^ K) = 2 :=
  Classical.byContradiction fun hc => h fun p hp => hc ⟨p, hp⟩

/-- The Erdős statement for powers of 4 from a cut selector: every exponent K ≥ 5 has a column
whose digit is 2. -/
theorem erdos_pow4_of_cut_selector
    (hsel : ∀ m, 5 ≤ m → quiet (4 ^ m) → (∀ K, 5 ≤ K → K < m → ¬ quiet (4 ^ K)) → ∃ L, ProperCut m L) :
    ∀ K, 5 ≤ K → ∃ p, d p (4 ^ K) = 2 :=
  fun K hK => loud_witness K (gate_of_cut_selector hsel K hK)

/-! ### Audit: axioms of every theorem in this file -/

#print axioms roof_mod
#print axioms digits_roof
#print axioms digit_zero_of_lt
#print axioms three_pow_le
#print axioms digits_above_of_lt
#print axioms roof_descent
#print axioms roof_descent_mod
#print axioms quiet_of_lt
#print axioms quiet_zero
#print axioms quiet_one
#print axioms quiet_four
#print axioms loud_two
#print axioms loud_three
#print axioms least_counterexample_no_cut
#print axioms cut_selector
#print axioms nat_least_witness
#print axioms gate_of_cut_selector
#print axioms gate_of_selector
#print axioms loud_witness
#print axioms erdos_pow4_of_cut_selector

end R1A
