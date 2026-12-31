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

/-! ### 3. Block descent -/

/-- BLOCK DESCENT.  For a paid roof r ∈ {0, 1, 4} and a depth L ≥ 5: if the power
4 ^ (r + 3 ^ L * t) is quiet, then the block (4 ^ r * t * e L) % 3 ^ (L + 1) is quiet.
The block is below 3 ^ (L + 1), so its columns above L vanish, and its columns 0 .. L are
the columns L + 1 .. 2 L + 1 of the power (`block_digits`). -/
theorem block_quiet (r t L : Nat) (hr : r = 0 ∨ r = 1 ∨ r = 4) (hL : 5 ≤ L)
    (hq : quiet (4 ^ (r + 3 ^ L * t))) : quiet ((4 ^ r * t * e L) % 3 ^ (L + 1)) := by
  intro p hp
  by_cases hple : p ≤ L
  · rw [← block_digits r t L p hr hL hple] at hp
    exact hq (L + 1 + p) hp
  · have hlt : (4 ^ r * t * e L) % 3 ^ (L + 1) < 3 ^ (L + 1) := Nat.mod_lt _ (three_pow_pos _)
    have hvan : d p ((4 ^ r * t * e L) % 3 ^ (L + 1)) = 0 := digits_above_of_lt hlt (by omega)
    rw [hvan] at hp
    omega

/-- BLOCK LOUDNESS.  For a paid roof r ∈ {0, 1, 4} and a depth L ≥ 5: if the block
(4 ^ r * t * e L) % 3 ^ (L + 1) is loud, so is the power 4 ^ (r + 3 ^ L * t)
(the contrapositive of `block_quiet`). -/
theorem block_loud (r t L : Nat) (hr : r = 0 ∨ r = 1 ∨ r = 4) (hL : 5 ≤ L)
    (hb : ¬ quiet ((4 ^ r * t * e L) % 3 ^ (L + 1))) : ¬ quiet (4 ^ (r + 3 ^ L * t)) :=
  fun hq => hb (block_quiet r t L hr hL hq)

/-! ### 4. The first block digit -/

/-- The column-0 digit of a number is its residue modulo 3. -/
theorem digit_zero (x : Nat) : d 0 x = x % 3 := by
  unfold d
  rw [Nat.pow_zero, Nat.div_one]

/-- FIRST BLOCK DIGIT.  For a paid roof r ∈ {0, 1, 4} and a depth L ≥ 5 the digit of
4 ^ (r + 3 ^ L * t) in column L + 1 (the first column above the roof) is t % 3:
the column-0 digit of the block is (4 ^ r * t * e L) % 3 = (1 * t * 1) % 3. -/
theorem block_first (r t L : Nat) (hr : r = 0 ∨ r = 1 ∨ r = 4) (hL : 5 ≤ L) :
    d (L + 1) (4 ^ (r + 3 ^ L * t)) = t % 3 := by
  have h := block_digits r t L 0 hr hL (Nat.zero_le L)
  rw [Nat.add_zero] at h
  rw [h, digit_zero]
  have hdvd : 3 ∣ 3 ^ (L + 1) :=
    ⟨3 ^ L, (Nat.pow_add_one 3 L).trans (Nat.mul_comm (3 ^ L) 3)⟩
  have hmod : (4 ^ r * t * e L) % 3 ^ (L + 1) % 3 = (4 ^ r * t * e L) % 3 :=
    Nat.mod_mod_of_dvd _ hdvd
  rw [hmod]
  -- (4 ^ r * t * e L) % 3 = t % 3: write 4 ^ r = 3 a + 1 and e L = 3 c + 1 and expand.
  have h4 : 4 ^ r = 3 * (4 ^ r / 3) + 1 := by
    have hd := Nat.div_add_mod (4 ^ r) 3
    have hm := pow4_mod_three r
    omega
  have he : e L = 3 * (e L / 3) + 1 := by
    have hd := Nat.div_add_mod (e L) 3
    have hm := e_mod_three L
    omega
  have hexp : (3 * (4 ^ r / 3) + 1) * t * (3 * (e L / 3) + 1)
      = t + 3 * (3 * (4 ^ r / 3) * (e L / 3) * t + (4 ^ r / 3) * t + (e L / 3) * t) := by
    nring
  rw [h4, he, hexp, Nat.add_mul_mod_self_left]

/-- FAMILY KILL.  For a paid roof r ∈ {0, 1, 4}, a depth L ≥ 5 and a t ≡ 2 (mod 3) the power
4 ^ (r + 3 ^ L * t) carries the digit 2 in column L + 1. -/
theorem copied_roof_two (r t L : Nat) (hr : r = 0 ∨ r = 1 ∨ r = 4) (hL : 5 ≤ L) (ht : t % 3 = 2) :
    d (L + 1) (4 ^ (r + 3 ^ L * t)) = 2 := by
  rw [block_first r t L hr hL, ht]

/-! ### 5. The guarded family -/

/-- THE GUARDED FAMILY.  guarded n = 858 + 3 ^ 7 + 3 ^ 8 + ... + 3 ^ (7 + n).
In ternary, guarded n is a block of n + 1 ones above the seven digits 1011210 of 858. -/
def guarded : Nat → Nat
  | 0 => 858 + 3 ^ 7
  | n + 1 => guarded n + 3 ^ (8 + n)

/-- The sum of a list with one element appended. -/
theorem sum_snoc (l : List Nat) (a : Nat) : (l ++ [a]).sum = l.sum + a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    show b + (l ++ [a]).sum = (b + l.sum) + a
    rw [ih]
    omega

/-- CLOSED FORM.  guarded n = 858 + ∑ j ∈ range (n + 1), 3 ^ (7 + j). -/
theorem guarded_eq (n : Nat) :
    guarded n = 858 + ((List.range (n + 1)).map (fun j => 3 ^ (7 + j))).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hg : guarded (n + 1) = guarded n + 3 ^ (8 + n) := rfl
    have hr : List.range ((n + 1) + 1) = List.range (n + 1) ++ [n + 1] := by
      rw [show (n + 1) + 1 = Nat.succ (n + 1) from rfl, List.range_succ]
    have hm : (List.range ((n + 1) + 1)).map (fun j => 3 ^ (7 + j))
        = (List.range (n + 1)).map (fun j => 3 ^ (7 + j)) ++ [3 ^ (7 + (n + 1))] := by
      rw [hr, List.map_append, List.map_cons, List.map_nil]
    rw [hg, hm, sum_snoc, ih]
    have hp : 8 + n = 7 + (n + 1) := by omega
    rw [hp]
    omega

/-- SIZE.  guarded n < 3 ^ (8 + n): the family stays below its first free column. -/
theorem guarded_lt (n : Nat) : guarded n < 3 ^ (8 + n) := by
  induction n with
  | zero =>
    show 858 + 3 ^ 7 < 3 ^ 8
    omega
  | succ n ih =>
    have hg : guarded (n + 1) = guarded n + 3 ^ (8 + n) := rfl
    have hp : (3 : Nat) ^ (8 + (n + 1)) = 3 ^ (8 + n) * 3 := by
      rw [show 8 + (n + 1) = (8 + n) + 1 by omega, Nat.pow_add_one]
    have hpos : 1 ≤ 3 ^ (8 + n) := Nat.one_le_pow _ 3 (by decide)
    omega

/-- LOWER SIZE.  3 ^ (7 + n) ≤ guarded n: the last term of the sum. -/
theorem guarded_ge (n : Nat) : 3 ^ (7 + n) ≤ guarded n := by
  induction n with
  | zero =>
    show 3 ^ 7 ≤ 858 + 3 ^ 7
    omega
  | succ n ih =>
    have hg : guarded (n + 1) = guarded n + 3 ^ (8 + n) := rfl
    have hp : (3 : Nat) ^ (7 + (n + 1)) = 3 ^ (7 + n) * 3 := by
      rw [show 7 + (n + 1) = (7 + n) + 1 by omega, Nat.pow_add_one]
    have hq : (3 : Nat) ^ (8 + n) = 3 ^ (7 + n) * 3 := by
      rw [show 8 + n = (7 + n) + 1 by omega, Nat.pow_add_one]
    omega

/-- LOW RESIDUES.  For L ≤ 7 the residue guarded n % 3 ^ L is the residue of 858:
every added power 3 ^ (7 + j) is a multiple of 3 ^ L. -/
theorem guarded_mod_low (n L : Nat) (hL : L ≤ 7) : guarded n % 3 ^ L = 858 % 3 ^ L := by
  induction n with
  | zero =>
    show (858 + 3 ^ 7) % 3 ^ L = 858 % 3 ^ L
    have hdvd : 3 ^ L ∣ 3 ^ 7 := Nat.pow_dvd_pow 3 hL
    rw [← Nat.mul_div_cancel' hdvd, Nat.add_mul_mod_self_left]
  | succ n ih =>
    have hg : guarded (n + 1) = guarded n + 3 ^ (8 + n) := rfl
    have hdvd : 3 ^ L ∣ 3 ^ (8 + n) := Nat.pow_dvd_pow 3 (show L ≤ 8 + n by omega)
    rw [hg, ← Nat.mul_div_cancel' hdvd, Nat.add_mul_mod_self_left]
    exact ih

/-- The induction core of `three_pow_ge`: m + 3 ≤ 3 ^ (m + 1) for every m. -/
theorem three_pow_ge_succ (m : Nat) : m + 3 ≤ 3 ^ (m + 1) := by
  induction m with
  | zero =>
    have h0 : (3 : Nat) ^ 0 = 1 := Nat.pow_zero 3
    omega
  | succ m ih => omega

/-- 3 ^ m outgrows m: m + 2 ≤ 3 ^ m for every m ≥ 1. -/
theorem three_pow_ge (m : Nat) (hm : 1 ≤ m) : m + 2 ≤ 3 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := three_pow_ge_succ k
  omega

/-- HIGH RESIDUES.  For 7 ≤ k ≤ 7 + n the residue guarded n % 3 ^ (k + 1) is at least 3 ^ k:
column k of guarded n carries the digit 1. -/
theorem guarded_mod_high : ∀ (n k : Nat), 7 ≤ k → k ≤ 7 + n → 3 ^ k ≤ guarded n % 3 ^ (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro k hk1 hk2
    have hke : k = 7 := by omega
    subst hke
    have hlt : guarded 0 < 3 ^ (7 + 1) := guarded_lt 0
    have hge : (3 : Nat) ^ 7 ≤ guarded 0 := guarded_ge 0
    rw [Nat.mod_eq_of_lt hlt]
    exact hge
  | succ n ih =>
    intro k hk1 hk2
    have hg : guarded (n + 1) = guarded n + 3 ^ (8 + n) := rfl
    by_cases hsmall : k ≤ 7 + n
    · -- the roof 3 ^ (k + 1) swallows the new term 3 ^ (8 + n)
      have hdvd : 3 ^ (k + 1) ∣ 3 ^ (8 + n) := Nat.pow_dvd_pow 3 (show k + 1 ≤ 8 + n by omega)
      have hmod : (guarded n + 3 ^ (8 + n)) % 3 ^ (k + 1) = guarded n % 3 ^ (k + 1) := by
        rw [← Nat.mul_div_cancel' hdvd, Nat.add_mul_mod_self_left]
      rw [hg, hmod]
      exact ih k hk1 hsmall
    · -- k = 8 + n: the residue is guarded n + 3 ^ (8 + n) itself
      have hke : k = 8 + n := by omega
      subst hke
      rw [hg]
      have hpow : (3 : Nat) ^ (8 + n + 1) = 3 ^ (8 + n) * 3 := Nat.pow_add_one 3 (8 + n)
      have hlt : guarded n + 3 ^ (8 + n) < 3 ^ (8 + n + 1) := by
        have h := guarded_lt n
        omega
      rw [Nat.mod_eq_of_lt hlt]
      omega

/-- NO CUT.  No guarded number has a proper cut at any depth L.
For L ≤ 7 the residue is 858 % 3 ^ L: 0 for L ≤ 1 (a paid roof), 3 for L = 2 (4 ^ 3 = 64 ≥ 27),
and at least 21 for 3 ≤ L ≤ 7 (4 ^ 21 ≥ 4 ^ 7 = 16384 ≥ 3 ^ 8 = 6561), so the roof 3 ^ (L + 1)
never covers 4 ^ (guarded n % 3 ^ L).  For 8 ≤ L ≤ 7 + n the residue is at least 3 ^ (L - 1), so
4 ^ (guarded n % 3 ^ L) ≥ 4 ^ (3 ^ (L - 1)) ≥ 4 ^ (L + 1) ≥ 3 ^ (L + 1).  For L > 7 + n the
roof covers guarded n itself, and the cut does not change the exponent. -/
theorem guarded_no_cut (n L : Nat) : ¬ ProperCut (guarded n) L := by
  intro hcut
  obtain ⟨hroof, hne, hnot⟩ := hcut
  rcases Nat.lt_or_ge L 8 with hL8 | h8L
  · -- shallow depths: the residue is 858 % 3 ^ L
    have hr : guarded n % 3 ^ L = 858 % 3 ^ L := guarded_mod_low n L (by omega)
    rw [hr] at hroof hnot
    rcases Nat.lt_or_ge L 2 with hL2 | h2L
    · -- L ≤ 1: the residue is 0, a paid roof
      have hz : 858 % 3 ^ L = 0 := by
        cases L with
        | zero => rw [Nat.pow_zero, Nat.mod_one]
        | succ L =>
          have hL0 : L = 0 := by omega
          subst hL0
          show 858 % 3 ^ 1 = 0
          rw [Nat.pow_one]
          exact Nat.mod_eq_zero_of_dvd ⟨286, by omega⟩
      exact hnot (Or.inl hz)
    · rcases Nat.lt_or_ge L 3 with hL3 | h3L
      · -- L = 2: the residue is 3, and 4 ^ 3 = 64 ≥ 27 = 3 ^ 3
        have hke : L = 2 := by omega
        subst hke
        have h3 : 858 % 3 ^ 2 = 3 := by
          have h9 : (3 : Nat) ^ 2 = 9 := by decide
          rw [h9]
          have h : 858 = 3 + 9 * 95 := by omega
          rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide)]
        rw [h3] at hroof
        omega
      · -- 3 ≤ L ≤ 7: the residue is at least 21, and 4 ^ 7 = 16384 ≥ 3 ^ 8 = 6561
        have h21 : (21 : Nat) ≤ 858 % 3 ^ L := by
          have h27 : (3 : Nat) ^ 3 = 27 := by decide
          have hlow : 858 % 27 = 21 := by
            have h : 858 = 21 + 27 * 31 := by omega
            rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide)]
          have hdvd : 3 ^ 3 ∣ 3 ^ L := Nat.pow_dvd_pow 3 (show 3 ≤ L by omega)
          have hmod : 858 % 3 ^ L % 3 ^ 3 = 858 % 3 ^ 3 := Nat.mod_mod_of_dvd _ hdvd
          rw [h27] at hmod
          omega
        have hpow : (3 : Nat) ^ 8 ≤ 4 ^ 7 := by decide
        have hle : 3 ^ (L + 1) ≤ 3 ^ 8 := three_pow_le (show L + 1 ≤ 8 by omega)
        have hmono : 4 ^ 7 ≤ 4 ^ (858 % 3 ^ L) :=
          Nat.pow_le_pow_right (by decide) (show 7 ≤ 858 % 3 ^ L by omega)
        omega
  · -- deep cuts
    rcases Nat.lt_or_ge L (7 + n + 1) with hLn | hnL
    · -- 8 ≤ L ≤ 7 + n: writing L = k + 1, the residue is at least 3 ^ k ≥ k + 2 = L + 1
      obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
      have hk1 : 7 ≤ k := by omega
      have hk2 : k ≤ 7 + n := by omega
      have hlow : 3 ^ k ≤ guarded n % 3 ^ (k + 1) := guarded_mod_high n k hk1 hk2
      have hge : k + 2 ≤ 3 ^ k := three_pow_ge k (by omega)
      have h1 : 4 ^ (k + 1 + 1) ≤ 4 ^ (3 ^ k) :=
        Nat.pow_le_pow_right (by decide) (show k + 1 + 1 ≤ 3 ^ k by omega)
      have h2 : 3 ^ (k + 1 + 1) ≤ 4 ^ (k + 1 + 1) := Nat.pow_le_pow_left (by decide) (k + 1 + 1)
      have h3 : 4 ^ (3 ^ k) ≤ 4 ^ (guarded n % 3 ^ (k + 1)) :=
        Nat.pow_le_pow_right (by decide) hlow
      omega
    · -- L > 7 + n: the roof covers guarded n itself, so the cut keeps the exponent
      have hlt : guarded n < 3 ^ L :=
        Nat.lt_of_lt_of_le (guarded_lt n) (three_pow_le (show 8 + n ≤ L by omega))
      have hm : guarded n % 3 ^ L = guarded n := Nat.mod_eq_of_lt hlt
      rw [hm] at hne
      exact hne rfl

/-! ### 6. Receipts -/

/-- guarded 0 = 858 + 3 ^ 7 = 3045. -/
theorem guarded_zero : guarded 0 = 3045 := rfl

/-- guarded 1 = 3045 + 3 ^ 8 = 9606. -/
theorem guarded_one : guarded 1 = 9606 := rfl

/-- guarded 7 = 858 + 3 ^ 7 + 3 ^ 8 + ... + 3 ^ 14 = 7174218. -/
theorem guarded_seven : guarded 7 = 7174218 := rfl

/-! ### Audit: axioms of every theorem in this file -/

#print axioms paid_lt_zero
#print axioms paid_lt_one
#print axioms paid_lt_four
#print axioms paid_lt
#print axioms block_digits
#print axioms block_quiet
#print axioms block_loud
#print axioms digit_zero
#print axioms block_first
#print axioms copied_roof_two
#print axioms sum_snoc
#print axioms guarded_eq
#print axioms guarded_lt
#print axioms guarded_ge
#print axioms guarded_mod_low
#print axioms three_pow_ge_succ
#print axioms three_pow_ge
#print axioms guarded_mod_high
#print axioms guarded_no_cut
#print axioms guarded_zero
#print axioms guarded_one
#print axioms guarded_seven
