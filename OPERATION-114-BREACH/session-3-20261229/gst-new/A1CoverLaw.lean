-- Operation 114, seat A1 (wave 20, session 3): THE COVER LAW of the x4 pass for ARBITRARY input `Y` (loud or quiet),
-- the 4-state carry automaton of the cover language `C := {Y : 4Y quiet}`, its lift law and its truncated form.
-- Repository mathematics only (GST framework): PF's carry recursion for arbitrary inputs
-- (`op114_pf_cell_vertical`, `op114_pf_cell_horizontal`, `op114_pf_carry4_lt_four`, `op114_pf_digit3_lt_three`) on the
-- monolith's `digit3` / `carry4` (GSTCanonicalSevenAxisBridge), and core arithmetic.  Every theorem carries a `-- LABEL:` line.
-- Tactics: exact, show, rw, refine, obtain/rcases, induction, omega.  No sorry / admit / axiom / native_decide / set_option.
-- No Mathlib lemma is used.  CONTENTS: §1 the cover law (row-sum iff, digit form, automaton table, adjacent 2s);
-- §2 the lift laws (finite carry state); §3 the truncated class-level characterization of `C`.
-- THE TARGET (every `4^K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE.
-- Harness: operation-114/wave-20/A1 (byte-exact definitions + verbatim PF statements as stand-ins; core Lean 4.33).
import ErdosTernary2
import PFDivisionFCarryGeometryLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)

/-! ## 1. The cover law: `4Y` is quiet iff every row sum avoids 2 -/

/-- `a1Quiet x`: no ternary digit of `x` equals 2 (MY34's `op114_my34_quiet`). -/
def a1Quiet (x : Nat) : Prop := ∀ q, digit3 x q ≠ 2

/-- The explicit cover condition of one row of `Y` for the x4 pass. -/
def a1RowOK (Y q : Nat) : Prop := (carry4 Y q + 4 * digit3 Y q) % 3 ≠ 2

/-- The cover language `C`: every row of `Y` satisfies the cover condition. -/
def a1C (Y : Nat) : Prop := ∀ q, a1RowOK Y q

-- LABEL: NEW (PF cell laws `op114_pf_cell_horizontal`; RESTATEMENT of PF's digit formula as an iff)
/-- **THE COVER LAW (row-sum form).** `4 * Y` is quiet iff every row sum `carry4 Y q + 4 * digit3 Y q`
avoids the residue 2 - for ARBITRARY `Y` (loud or quiet). -/
theorem a1_fourY_quiet_iff (Y : Nat) : a1Quiet (4 * Y) ↔ a1C Y := by
  constructor
  · intro h q
    show (carry4 Y q + 4 * digit3 Y q) % 3 ≠ 2
    rw [← op114_pf_cell_horizontal]
    exact h q
  · intro h q
    show digit3 (4 * Y) q ≠ 2
    rw [op114_pf_cell_horizontal]
    show a1RowOK Y q
    exact h q

-- LABEL: NEW (cover law, digit form; PF's carry bound `op114_pf_carry4_lt_four`, digit bound `op114_pf_digit3_lt_three`)
/-- **THE COVER LAW (digit form).** A digit 2 at row `q` must be COVERED by a carry 1 or 2; a digit 1 needs a carry
`≠ 1`; a digit 0 needs a carry `≠ 2`.  This is the explicit cover condition of the brief. -/
theorem a1_cover_iff (Y : Nat) :
    a1C Y ↔ ∀ q, (digit3 Y q = 2 → carry4 Y q = 1 ∨ carry4 Y q = 2) ∧
      (digit3 Y q = 1 → carry4 Y q ≠ 1) ∧ (digit3 Y q = 0 → carry4 Y q ≠ 2) := by
  constructor
  · intro h q
    have h1 : (carry4 Y q + 4 * digit3 Y q) % 3 ≠ 2 := h q
    have hc := op114_pf_carry4_lt_four Y q
    have hd := op114_pf_digit3_lt_three Y q
    exact ⟨fun hd2 => show carry4 Y q = 1 ∨ carry4 Y q = 2 by omega, fun hd1 => show carry4 Y q ≠ 1 by omega, fun hd0 => show carry4 Y q ≠ 2 by omega⟩
  · intro h q
    have hq := h q
    have hc := op114_pf_carry4_lt_four Y q
    have hd := op114_pf_digit3_lt_three Y q
    rcases (show digit3 Y q = 0 ∨ digit3 Y q = 1 ∨ digit3 Y q = 2 by omega) with h0 | h0 | h0
    · have := hq.2.2 h0; show (carry4 Y q + 4 * digit3 Y q) % 3 ≠ 2; omega
    · have := hq.2.1 h0; show (carry4 Y q + 4 * digit3 Y q) % 3 ≠ 2; omega
    · rcases hq.1 h0 with h' | h' <;> show (carry4 Y q + 4 * digit3 Y q) % 3 ≠ 2 <;> omega

-- LABEL: NEW (the 4-state x4 automaton table; PF bounds)
/-- **THE AUTOMATON TABLE.** With the carry `c < 4` as the state and the digit `d < 3` as the letter, a cell is
allowed (output digit `≠ 2`) exactly for the eight cells
`(0,0) (0,1) (1,0) (1,2) (2,1) (2,2) (3,0) (3,1)`: exactly two letters per state. -/
theorem a1_table (c d : Nat) (hc : c < 4) (hd : d < 3) :
    (c + 4 * d) % 3 ≠ 2 ↔
      (c = 0 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0) ∨ (c = 1 ∧ d = 2) ∨
        (c = 2 ∧ d = 1) ∨ (c = 2 ∧ d = 2) ∨ (c = 3 ∧ d = 0) ∨ (c = 3 ∧ d = 1) := by
  omega

-- LABEL: NEW (PF cell laws; the brief's "a digit 2 must be covered")
/-- A digit 2 at row `p` that is covered (row `p` of `4Y` not 2) FORCES the carry 3 into row `p + 1`. -/
theorem a1_covered_two_forces_three (Y p : Nat) (h0 : digit3 Y p = 2) (hp : digit3 (4 * Y) p ≠ 2) :
    carry4 Y (p + 1) = 3 := by
  have hc := op114_pf_carry4_lt_four Y p
  have hh := op114_pf_cell_horizontal Y p
  rw [h0] at hh
  have hh' : (carry4 Y p + 8) % 3 ≠ 2 := by show (carry4 Y p + 4 * 2) % 3 ≠ 2; rw [← hh]; exact hp
  have hv := op114_pf_cell_vertical Y p
  rw [h0] at hv
  have hc12 : carry4 Y p = 1 ∨ carry4 Y p = 2 := by omega
  omega

-- LABEL: NEW (RESTATEMENT of PF `op114_pf_two_two_forces_happy` in the quiet-sheet form)
/-- Two adjacent digits 2 of `Y` always make `4 * Y` loud: the second 2 meets the forced carry 3. -/
theorem a1_two_two_forces_two (Y p : Nat) (h0 : digit3 Y p = 2) (h1 : digit3 Y (p + 1) = 2) :
    digit3 (4 * Y) p = 2 ∨ digit3 (4 * Y) (p + 1) = 2 := by
  by_cases hp : digit3 (4 * Y) p = 2
  · exact Or.inl hp
  · right
    have h3 := a1_covered_two_forces_three Y p h0 hp
    have hh := op114_pf_cell_horizontal Y (p + 1)
    rw [h1, h3] at hh
    omega

/-! ## 2. The language as a finite-carry-state language: the lift laws of the classes -/

-- LABEL: NEW (core arithmetic)
theorem a1_mod_add_pow (R t n : Nat) : (R + t * 3 ^ n) % 3 ^ n = R % 3 ^ n := by
  rw [Nat.add_mul_mod_self_right]

-- LABEL: NEW (core arithmetic on the repository's `carry4`)
/-- The carry state after row `n` does not change when the class is lifted by `t * 3 ^ n`. -/
theorem a1_carry_lift (R t n : Nat) : carry4 (R + t * 3 ^ n) n = carry4 R n := by
  unfold carry4
  rw [a1_mod_add_pow]

-- LABEL: NEW (core arithmetic on the repository's `digit3`)
/-- Rows `< n` of a lifted class are the rows of the class. -/
theorem a1_digit_lift (R t n p : Nat) (h : p < n) : digit3 (R + t * 3 ^ n) p = digit3 R p := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  have hn : n = (k + 1) + p := by rw [hk]; omega
  have hpow : 3 ^ n = 3 ^ (k + 1) * 3 ^ p := by rw [hn, Nat.pow_add]
  unfold digit3
  rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right R (t * 3 ^ (k + 1)) (Nat.pow_pos (n := p) (by decide))]
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]

-- LABEL: NEW (PF cell laws + core arithmetic) - THE FINITE-CARRY-STATE LAW OF THE LANGUAGE
/-- **THE LIFT LAW OF THE COVER LANGUAGE.**  For a class `R < 3 ^ n` and a lift `t < 3`: rows `< n` of `4 * R'`
are those of `4 * R`, row `n` of `4 * R'` is `(carry4 R n + 4 * t) % 3` and the carry after it is
`(carry4 R n + 4 * t) / 3` - the class language is the 4-state automaton run on the digits of `R`, the state
being the repository's `carry4`. -/
theorem a1_lift (R t n : Nat) (hR : R < 3 ^ n) (ht : t < 3) :
    digit3 (4 * (R + t * 3 ^ n)) n = (carry4 R n + 4 * t) % 3 ∧
      carry4 (R + t * 3 ^ n) (n + 1) = (carry4 R n + 4 * t) / 3 ∧
      ∀ q < n, digit3 (4 * (R + t * 3 ^ n)) q = digit3 (4 * R) q := by
  have hpos : 0 < 3 ^ n := Nat.pow_pos (n := n) (by decide)
  have hd : digit3 (R + t * 3 ^ n) n = t := by
    unfold digit3
    rw [Nat.mul_comm t (3 ^ n), Nat.add_mul_div_left R t hpos, Nat.div_eq_of_lt hR,
      Nat.zero_add, Nat.mod_eq_of_lt ht]
  have hh := op114_pf_cell_horizontal (R + t * 3 ^ n) n
  rw [a1_carry_lift, hd] at hh
  have hv := op114_pf_cell_vertical (R + t * 3 ^ n) n
  rw [a1_carry_lift, hd] at hv
  refine ⟨hh, hv, ?_⟩
  intro q hq
  have hE : 4 * (R + t * 3 ^ n) = 4 * R + 4 * t * 3 ^ n := by
    rw [Nat.mul_add, Nat.mul_assoc 4 t (3 ^ n)]
  rw [hE, a1_digit_lift (4 * R) (4 * t) n q hq]

/-! ## 3. The truncated (class-level) characterization of the language -/

-- LABEL: NEW (core arithmetic)
theorem a1_digits_zero_of_lt (Y n : Nat) (hY : Y < 3 ^ n) : ∀ i, digit3 Y (n + i) = 0 := by
  intro i
  unfold digit3
  have hle : 3 ^ n ≤ 3 ^ (n + i) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right n i)
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hY hle)]

-- LABEL: NEW (core arithmetic + PF cell laws)
/-- Beyond its digits, `Y` feeds zeros: the rows of `4 * Y` are the carries and the carries divide by 3. -/
theorem a1_tail_rows (Y n : Nat) (hY : Y < 3 ^ n) (i : Nat) :
    digit3 (4 * Y) (n + i) = carry4 Y (n + i) % 3 ∧ carry4 Y (n + i + 1) = carry4 Y (n + i) / 3 := by
  have h0 := a1_digits_zero_of_lt Y n hY i
  have hh := op114_pf_cell_horizontal Y (n + i)
  have hv := op114_pf_cell_vertical Y (n + i)
  rw [h0] at hh hv
  exact ⟨by omega, hv⟩

-- LABEL: NEW - THE TRUNCATED CHARACTERIZATION OF `C`
/-- **`4 * Y` is quiet iff rows `< n` are quiet and the carry after row `n` is not 2** (for `Y < 3 ^ n`):
the language of `C` on words of length `n` is "all cells allowed and final state `≠ 2`". -/
theorem a1_truncated_iff (Y n : Nat) (hY : Y < 3 ^ n) :
    a1Quiet (4 * Y) ↔ ((∀ q < n, digit3 (4 * Y) q ≠ 2) ∧ carry4 Y n ≠ 2) := by
  constructor
  · intro h
    have hh := op114_pf_cell_horizontal Y n
    have h0 : digit3 Y n = 0 := a1_digits_zero_of_lt Y n hY 0
    rw [h0] at hh
    refine ⟨fun q _ => h q, ?_⟩
    have hn := h n
    have hc := op114_pf_carry4_lt_four Y n
    omega
  · rintro ⟨hq, hn⟩
    have hc := op114_pf_carry4_lt_four Y n
    have key : ∀ i, carry4 Y (n + i) ≠ 2 ∧ digit3 (4 * Y) (n + i) ≠ 2 := by
      intro i
      induction i with
      | zero =>
        have hh := op114_pf_cell_horizontal Y n
        have h0 : digit3 Y n = 0 := a1_digits_zero_of_lt Y n hY 0
        rw [h0] at hh
        show carry4 Y n ≠ 2 ∧ digit3 (4 * Y) n ≠ 2
        exact ⟨hn, by omega⟩
      | succ i ih =>
        have ht : carry4 Y (n + (i + 1)) = carry4 Y (n + i) / 3 := (a1_tail_rows Y n hY i).2
        have ht1 := (a1_tail_rows Y n hY (i + 1)).1
        have hci := op114_pf_carry4_lt_four Y (n + i)
        exact ⟨by omega, by omega⟩
    intro q
    by_cases hq' : q < n
    · exact hq q hq'
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hq')
      exact (key i).2

#print axioms a1_fourY_quiet_iff
#print axioms a1_cover_iff
#print axioms a1_table
#print axioms a1_covered_two_forces_three
#print axioms a1_two_two_forces_two
#print axioms a1_mod_add_pow
#print axioms a1_carry_lift
#print axioms a1_digit_lift
#print axioms a1_lift
#print axioms a1_digits_zero_of_lt
#print axioms a1_tail_rows
#print axioms a1_truncated_iff
