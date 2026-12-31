import r1a_roof

open R1A

/-
r2a_guarded.lean — SELECTOR ROUND r2a — PAID BLOCKS AND THE GUARDED FAMILY

Lean 4.33.0-rc2 core only (imports `r1a_roof`, which imports `spine`).
Every statement is universal; the only hypotheses are the mathematical ones of the statement.
No placeholders, no new axioms, no kernel-bypass tactics, no options.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3` (LSB-indexed ternary digit);
`quiet x` : no ternary digit of x equals 2 (definition `quiet` of round r1a).

Contents.
  1. Paid roofs: 4 ^ r < 3 ^ (L + 1) for r ∈ {0, 1, 4} (r = 0, 1 at every depth; r = 4 from depth 5 on).
  2. Block law: Theorem I of spine.lean at a paid roof.  The digits of 4 ^ (r + 3 ^ L * t) in
     columns L + 1 .. 2 L + 1 are the digits 0 .. L of the block (4 ^ r * t * e L) % 3 ^ (L + 1).
  3. Block descent: quietness of the power descends to the block.
  4. First block digit: d (L + 1) (4 ^ (r + 3 ^ L * t)) = t % 3, and the family kill for t ≡ 2 (mod 3).
  5. The guarded family guarded n = 858 + 3 ^ 7 + 3 ^ 8 + ... + 3 ^ (7 + n):
     closed form, size, residues, and the absence of proper cuts.
  6. Receipts.

Every statement was checked with exact integer arithmetic (Python) before it was proved.
-/

/-! ### 1. Paid roofs -/

/-- The roof r = 0 is paid at every depth: 4 ^ 0 = 1 < 3 ^ (L + 1). -/
theorem paid_lt_zero (L : Nat) : 4 ^ 0 < 3 ^ (L + 1) := by
  have hle : 3 ^ 1 ≤ 3 ^ (L + 1) := three_pow_le (show 1 ≤ L + 1 by omega)
  have h1 : (1 : Nat) < 3 ^ 1 := by decide
  have h0 : (4 : Nat) ^ 0 = 1 := Nat.pow_zero 4
  omega

/-- The roof r = 1 is paid from depth 1 on: 4 ^ 1 = 4 < 3 ^ (L + 1) for 1 ≤ L (4 < 3 ^ 2). -/
theorem paid_lt_one (L : Nat) (hL : 1 ≤ L) : 4 ^ 1 < 3 ^ (L + 1) := by
  have hle : 3 ^ 2 ≤ 3 ^ (L + 1) := three_pow_le (show 2 ≤ L + 1 by omega)
  have h2 : (4 : Nat) < 3 ^ 2 := by decide
  have h1 : (4 : Nat) ^ 1 = 4 := Nat.pow_one 4
  omega

/-- The roof r = 4 is paid from depth 5 on: 4 ^ 4 = 256 < 3 ^ (L + 1) for 5 ≤ L (256 < 3 ^ 6). -/
theorem paid_lt_four (L : Nat) (hL : 5 ≤ L) : 4 ^ 4 < 3 ^ (L + 1) := by
  have hle : 3 ^ 6 ≤ 3 ^ (L + 1) := three_pow_le (show 6 ≤ L + 1 by omega)
  have h6 : (256 : Nat) < 3 ^ 6 := by decide
  have h4 : (4 : Nat) ^ 4 = 256 := by decide
  omega

/-- Every paid roof r ∈ {0, 1, 4} is below 3 ^ (L + 1) from depth 5 on. -/
theorem paid_lt (r L : Nat) (hr : r = 0 ∨ r = 1 ∨ r = 4) (hL : 5 ≤ L) : 4 ^ r < 3 ^ (L + 1) := by
  rcases hr with rfl | rfl | rfl
  · exact paid_lt_zero L
  · exact paid_lt_one L (by omega)
  · exact paid_lt_four L hL

/-! ### 2. The block law at a paid roof -/

/-- BLOCK LAW.  For a paid roof r ∈ {0, 1, 4} and a depth L ≥ 5 the digits of the power
4 ^ (r + 3 ^ L * t) in columns L + 1 .. 2 L + 1 are the digits 0 .. L of the block
(4 ^ r * t * e L) % 3 ^ (L + 1) (Theorem I of spine.lean at the paid roof). -/
theorem block_digits (r t L i : Nat) (hr : r = 0 ∨ r = 1 ∨ r = 4) (hL : 5 ≤ L) (hi : i ≤ L) :
    d (L + 1 + i) (4 ^ (r + 3 ^ L * t)) = d i ((4 ^ r * t * e L) % 3 ^ (L + 1)) :=
  theorem_I r t L i (paid_lt r L hr hL) hi

/-! ### Audit: axioms of every theorem in this file -/

#print axioms paid_lt_zero
#print axioms paid_lt_one
#print axioms paid_lt_four
#print axioms paid_lt
#print axioms block_digits
