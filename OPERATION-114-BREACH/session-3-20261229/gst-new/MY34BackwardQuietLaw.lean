-- Operation 114, seat MY34 (GST-only law builder): Boss's moves 33, 34, 44, 45 — BACKWARD QUIETNESS.
-- Boss's words:
--   AS:29  "For a quiet (X) with (4 | X), the genuine predecessor (X/4) is quiet iff every maximal run of 1s in (X)
--          has even length. ... the quiet pass tiles by `0` and `11`." (PAID BRIDGE B, move 33)
--   HH:21  "The requested backward implication is quiet((Y_m)) => quiet((Y_(m-1))) on the unique genuine lift, with
--          the real roof; an implication on relaxed or shadow sheets is not enough." (move 34)
--   HH:42  "Exact Pi map (Y_(m+1)=64Y_m+28). Authentic roof excludes the other representatives modulo (64^m). It does
--          not establish backward quietness. Relaxed residue-matching counterexample: quiet (1595164=64*24924+28) while
--          (24924) contains 2s; this is not the true lift." (move 44)
--   AS:49  "Two genuine quiet powers (256) and (4) give quotient (64=2101_3); quietness is not closed under that
--          quotient." (move 45)
-- Repository mathematics only: the monolith's `gstDigit`, `gstCarryS`, `gstDigitS`, `noTernaryTwo`
-- (ErdosTernary2.lean L4769, L8991, L8993, L148); the x4 carry geometry `digit3`, `carry4` and its cell laws
-- (PFDivisionFCarryGeometryLaw: `op114_pf_carry4_zero`, `op114_pf_cell_vertical`, `op114_pf_cell_horizontal`,
-- `op114_pf_quiet_next_eq_digit`); the digit/noTernaryTwo bridges (PADivisionAForcingLaw); the Worldtrace tail and
-- the dust chart `4^(1+3m) = 4 + 252 * wtTail m` (S5WorldtraceTailLaw: `op114_s5_wtTail`, `op114_s5_wtTail_eq`,
-- `op114_s5_dust_chart`, `op114_s5_dust_row_shift`).  The run theorem itself is the repository's own kernel-verified
-- proof of the lean-tree (operation-114/lean-tree/f04_classification.lean: `EvenRuns`, `word`, Lemma A, Lemma B,
-- `run_theorem`), PORTED here from its `d` onto `gstDigit`, with the digit formula of `4 * Y` re-derived from the
-- GST cell laws of PF instead of f03's induction.  Lean core arithmetic only (`Nat` division lemmas, `omega`,
-- `decide` on closed numerals below 3^13).  No Mathlib lemma is used.
-- No sorry / admit / axiom / native_decide / set_option.  `decide` is used only on closed numerals (the largest
-- powers the kernel evaluates by `decide` are 3^14 and 64^4, in the numeral checks of the counterexample
-- 1595164 = 10000001011011_3; every exponent is at most 14).
-- Composition proofs checked at 0 errors on core Lean 4.33.0-rc2 through the byte-exact harness
-- operation-114/wave-19/MY34/ (verbatim definitions + the ingredient statements as stand-ins; check_byte_exact: bad 0).
-- The target of OPERATION 114 (every `4^K`, `K >= 5`, has a ternary digit 2) is NOT proved by this file: Theorem
-- `op114_my34_backward_iff_target` shows that the scale-zero backward direction of HH:21 is EQUIVALENT to the target
-- on the chart `K = 1 mod 3`, so it cannot be a shortcut around it.
-- LABELS (SEAT-COMMON honesty bar): every theorem is preceded by a `-- LABEL:` line: RESTATEMENT of <theorem>
-- (an ingredient theorem, a lean-tree theorem of the repository, or a paper derivation of Boss's documents) or
-- NEW (<what it combines>).
import ErdosTernary2
import PFDivisionFCarryGeometryLaw
import PADivisionAForcingLaw
import S5WorldtraceTailLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)

/-! ## 0. The two vocabularies: quietness on `gstDigit`, and the digit word of the repository's run theorem -/

/-- Quietness in the words of the repository's lean-tree (`Quiet`, f03_digits.lean L22), on the monolith's
`gstDigit`: no ternary digit equals 2. -/
def op114_my34_quiet (x : Nat) : Prop := ∀ q, gstDigit x q ≠ 2

/-- The digit word of `Y` (LSB first) contains no factor `11` (lean-tree `No11`, f03_digits.lean L562). -/
def op114_my34_no11 (Y : Nat) : Prop := ∀ p, 1 ≤ p → ¬ (gstDigit Y p = 1 ∧ gstDigit Y (p - 1) = 1)

/-- Every maximal run of consecutive `1`s of the list (read left to right) has even length.  A digit `2` (or
anything above `1`), or a run of odd length, makes it false.  VERBATIM definition of the repository
(`EvenRuns`, f04_classification.lean L739). -/
def EvenRuns : List Nat → Prop
  | [] => True
  | 0 :: t => EvenRuns t
  | 2 :: _ => False
  | [1] => False
  | 1 :: 1 :: t => EvenRuns t
  | 1 :: 0 :: _ => False
  | 1 :: 2 :: _ => False
  | 1 :: (_ + 3) :: _ => False
  | (_ + 3) :: _ => False

/-- The digit word of `N` of length `n`, least significant digit first (the repository's `word`,
f04_classification.lean L751, on `gstDigit`). -/
def op114_my34_word (N : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => gstDigit N 0 :: op114_my34_word (N / 3) n

/-! ## 1. Digit lemmas (lean-tree f03_digits.lean, ported from `d` to `gstDigit`) -/

-- LABEL: RESTATEMENT of f03 `one_le_three_pow` (L26) on gstDigit
theorem op114_my34_one_le_three_pow (n : Nat) : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)

-- LABEL: RESTATEMENT of f03 `digit_lt` (L30) on gstDigit
theorem op114_my34_digit_lt (p x : Nat) : gstDigit x p < 3 := by
  unfold gstDigit; omega

-- LABEL: RESTATEMENT of f03 `digit_zero` (L33) on gstDigit
theorem op114_my34_digit_zero (x : Nat) : gstDigit x 0 = x % 3 := by
  unfold gstDigit; simp

-- LABEL: RESTATEMENT of f03 `digit_succ` (L37) on gstDigit
theorem op114_my34_digit_succ (p x : Nat) : gstDigit x (p + 1) = gstDigit (x / 3) p := by
  unfold gstDigit
  rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]

-- LABEL: RESTATEMENT of f03 `digit_div_three` (L41) on gstDigit
theorem op114_my34_digit_div_three (q x : Nat) : gstDigit (x / 3) q = gstDigit x (q + 1) :=
  (op114_my34_digit_succ q x).symm

-- LABEL: RESTATEMENT of f03 `digits_zero` (L43) on gstDigit
theorem op114_my34_digits_zero (q : Nat) : gstDigit 0 q = 0 := by
  unfold gstDigit; simp

-- LABEL: RESTATEMENT of f03 `digits_ge` (L76) on gstDigit
theorem op114_my34_digits_ge (n x : Nat) (hx : x < 3 ^ n) : ∀ q, n ≤ q → gstDigit x q = 0 := by
  intro q hq
  have hlt : x < 3 ^ q := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hq)
  unfold gstDigit
  rw [Nat.div_eq_of_lt hlt]

-- LABEL: RESTATEMENT of f03 `digits_ge_quiet` (L83) on gstDigit
theorem op114_my34_digits_ge_quiet (n x : Nat) (hx : x < 3 ^ n) : ∀ q, n ≤ q → gstDigit x q ≠ 2 := by
  intro q hq
  rw [op114_my34_digits_ge n x hx q hq]
  decide

-- LABEL: RESTATEMENT of f04 `lt_three_pow_self` (L196) on gstDigit
theorem op114_my34_lt_three_pow_self (s : Nat) : s < 3 ^ s := by
  induction s with
  | zero => exact Nat.lt_of_lt_of_le (by decide) (op114_my34_one_le_three_pow 0)
  | succ s ih =>
    have h1 : 1 ≤ 3 ^ s := op114_my34_one_le_three_pow s
    rw [Nat.pow_succ]
    omega

-- LABEL: RESTATEMENT of f03 `quiet_iff_zero_div` (L537) on gstDigit
theorem op114_my34_quiet_iff_zero_div (x : Nat) :
    op114_my34_quiet x ↔ (gstDigit x 0 ≠ 2 ∧ op114_my34_quiet (x / 3)) := by
  constructor
  · intro h
    exact ⟨h 0, fun q => by rw [op114_my34_digit_div_three]; exact h (q + 1)⟩
  · intro h q
    by_cases hq : q = 0
    · subst hq; exact h.1
    · have hq' : q - 1 + 1 = q := by omega
      have h2 := h.2 (q - 1)
      rw [op114_my34_digit_div_three, hq'] at h2
      exact h2

-- LABEL: RESTATEMENT of f03 `quiet_zero` (L464) on gstDigit
theorem op114_my34_quiet_zero : op114_my34_quiet 0 := fun q => by rw [op114_my34_digits_zero]; decide

-- LABEL: RESTATEMENT of f04 `digit_zero_add_three_mul` (L782) on gstDigit
theorem op114_my34_digit_zero_add_three_mul (a Z : Nat) (ha : a < 3) : gstDigit (3 * Z + a) 0 = a := by
  rw [op114_my34_digit_zero]; omega

-- LABEL: RESTATEMENT of f04 `div_add_three_mul` (L786) on gstDigit
theorem op114_my34_div_add_three_mul (a Z : Nat) (ha : a < 3) : (3 * Z + a) / 3 = Z := by omega

-- LABEL: RESTATEMENT of f04 `quiet_add_three_mul` (L789) on gstDigit
theorem op114_my34_quiet_add_three_mul (a Z : Nat) (ha : a < 3) :
    op114_my34_quiet (3 * Z + a) ↔ (a ≠ 2 ∧ op114_my34_quiet Z) := by
  rw [op114_my34_quiet_iff_zero_div, op114_my34_digit_zero_add_three_mul a Z ha,
    op114_my34_div_add_three_mul a Z ha]

-- LABEL: RESTATEMENT of f04 `quiet_three_mul` (L793) on gstDigit
theorem op114_my34_quiet_three_mul (Y : Nat) (hQ : op114_my34_quiet Y) : op114_my34_quiet (3 * Y) :=
  (op114_my34_quiet_add_three_mul 0 Y (by decide)).mpr ⟨by decide, hQ⟩

-- LABEL: RESTATEMENT of f04 `quiet_three_mul_iff` (L796) on gstDigit
theorem op114_my34_quiet_three_mul_iff (Y : Nat) : op114_my34_quiet (3 * Y) ↔ op114_my34_quiet Y := by
  constructor
  · intro h
    exact ((op114_my34_quiet_add_three_mul 0 Y (by decide)).mp h).2
  · intro h
    exact (op114_my34_quiet_add_three_mul 0 Y (by decide)).mpr ⟨by decide, h⟩

-- LABEL: RESTATEMENT of f04 `quiet_one_add_nine_mul` (L804) on gstDigit
theorem op114_my34_quiet_one_add_nine_mul (Y : Nat) (hQ : op114_my34_quiet Y) :
    op114_my34_quiet (1 + 9 * Y) := by
  have h : 3 * (3 * Y) + 1 = 1 + 9 * Y := by omega
  rw [← h]
  exact (op114_my34_quiet_add_three_mul 1 (3 * Y) (by decide)).mpr ⟨by decide, op114_my34_quiet_three_mul Y hQ⟩

-- LABEL: RESTATEMENT of f04 `quiet_one_add_nine_mul_iff` (L809) on gstDigit
theorem op114_my34_quiet_one_add_nine_mul_iff (Y : Nat) :
    op114_my34_quiet (1 + 9 * Y) ↔ op114_my34_quiet Y := by
  have h : 3 * (3 * Y) + 1 = 1 + 9 * Y := by omega
  constructor
  · intro hh
    have h2 := ((op114_my34_quiet_add_three_mul 1 (3 * Y) (by decide)).mp (h ▸ hh)).2
    exact (op114_my34_quiet_three_mul_iff Y).mp h2
  · intro hq
    exact h ▸ (op114_my34_quiet_add_three_mul 1 (3 * Y) (by decide)).mpr ⟨by decide, op114_my34_quiet_three_mul Y hq⟩

-- LABEL: RESTATEMENT of f04 `quiet_of_digits` (L1117) on gstDigit
theorem op114_my34_quiet_of_digits (x n : Nat) (hx : x < 3 ^ n) (h : ∀ q, q < n → gstDigit x q ≠ 2) :
    op114_my34_quiet x := by
  intro q
  by_cases hq : q < n
  · exact h q hq
  · exact op114_my34_digits_ge_quiet n x hx q (by omega)

/-- **QUIETNESS IS THE REPOSITORY'S `noTernaryTwo`.**  `op114_my34_quiet x` iff `noTernaryTwo x = true`
-- (PADivisionAForcingLaw `op114_pa_no_two_of_digits`, `op114_pa_digit_ne_two_of_no_two`: the monolith's
-- `noTernaryTwo_of_forall_digit` L405 of GSTClimbInfiniteFamily and `hasTernaryTwo_of_digit` L3414). -/
-- LABEL: NEW (bridge between the lean-tree's `Quiet` on `gstDigit` and the monolith's `noTernaryTwo`, through PA)
theorem op114_my34_quiet_iff_noTernaryTwo (x : Nat) : op114_my34_quiet x ↔ noTernaryTwo x = true :=
  ⟨op114_pa_no_two_of_digits x, fun h q => op114_pa_digit_ne_two_of_no_two x q h⟩

/-! ## 2. The x4 pass on quiet input, read through the GST cell laws (PFDivisionFCarryGeometryLaw)

The forward half of the backward problem.  Boss's cell (AS:29): the digit of the next sheet `4 * R` at a row is the
output digit of the current cell.  In the repository's names: `digit3 (4 * R) p = (carry4 R p + 4 * digit3 R p) % 3`
(the horizontal arm, PF `op114_pf_cell_horizontal`) and `carry4 R (p+1) = (carry4 R p + 4 * digit3 R p) / 3` (the
vertical arm, PF `op114_pf_cell_vertical`).  On quiet input the carry never leaves the band `{0, 1}` and IS the
previous digit — so the digit formula of f03 (`d p (4 * Y) = d p Y + d (p-1) Y`) is a theorem of the GST cell laws. -/

-- LABEL: NEW (definitional bridge, `rfl`: GSTCanonicalSevenAxisBridge.digit3 L22 and the monolith's gstDigit L4769 are the same function)
theorem op114_my34_digit3_eq_gstDigit (R p : Nat) : digit3 R p = gstDigit R p := rfl

-- LABEL: NEW (the quiet carry band: PF `op114_pf_carry4_zero` + `op114_pf_cell_vertical` + `op114_pf_quiet_next_eq_digit`, induction on the row)
theorem op114_my34_carry4_quiet_band (Y : Nat) (hQ : op114_my34_quiet Y) : ∀ p, carry4 Y p ≤ 1 := by
  intro p
  induction p with
  | zero => rw [op114_pf_carry4_zero]; decide
  | succ p ih =>
    have hq : digit3 Y p ≠ 2 := by
      rw [op114_my34_digit3_eq_gstDigit]; exact hQ p
    rw [op114_pf_quiet_next_eq_digit Y p hq ih, op114_my34_digit3_eq_gstDigit]
    have h2 := hQ p
    have := op114_my34_digit_lt p Y
    omega

/-- **THE QUIET CARRY LAW.**  On quiet input the x4 carry entering row `q + 1` IS the digit of row `q`. -/
-- LABEL: NEW (PF `op114_pf_quiet_next_eq_digit` on the band of `op114_my34_carry4_quiet_band`)
theorem op114_my34_carry4_quiet_succ (Y : Nat) (hQ : op114_my34_quiet Y) (q : Nat) :
    carry4 Y (q + 1) = gstDigit Y q := by
  have hq : digit3 Y q ≠ 2 := by
    rw [op114_my34_digit3_eq_gstDigit]; exact hQ q
  rw [op114_pf_quiet_next_eq_digit Y q hq (op114_my34_carry4_quiet_band Y hQ q), op114_my34_digit3_eq_gstDigit]

/-- **THE DIGIT FORMULA OF THE x4 PASS ON QUIET INPUT.**  Column 0 of `4 * Y` is column 0 of `Y`; column
`p >= 1` of `4 * Y` is the sum of the columns `p` and `p - 1` of `Y` (no carry: the sum is at most 2). -/
-- LABEL: RESTATEMENT of f03 `digits_four_mul_quiet_all` (L206) on gstDigit, re-derived from the PF cell laws
theorem op114_my34_digits_four_mul_quiet_all (Y : Nat) (hQ : op114_my34_quiet Y) :
    gstDigit (4 * Y) 0 = gstDigit Y 0 ∧
      ∀ p, 1 ≤ p → gstDigit (4 * Y) p = gstDigit Y p + gstDigit Y (p - 1) := by
  refine ⟨?_, fun p hp => ?_⟩
  · have h := op114_pf_cell_horizontal Y 0
    rw [op114_pf_carry4_zero, op114_my34_digit3_eq_gstDigit (4 * Y) 0, op114_my34_digit3_eq_gstDigit Y 0] at h
    have h1 : 0 + 4 * gstDigit Y 0 = gstDigit Y 0 + 3 * gstDigit Y 0 := by omega
    rw [h1, Nat.add_mul_mod_self_left] at h
    exact h.trans (Nat.mod_eq_of_lt (op114_my34_digit_lt 0 Y))
  · obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    subst hq
    have h := op114_pf_cell_horizontal Y (q + 1)
    rw [op114_my34_carry4_quiet_succ Y hQ q, op114_my34_digit3_eq_gstDigit (4 * Y) (q + 1),
      op114_my34_digit3_eq_gstDigit Y (q + 1)] at h
    have h1 : gstDigit Y q + 4 * gstDigit Y (q + 1)
        = (gstDigit Y q + gstDigit Y (q + 1)) + 3 * gstDigit Y (q + 1) := by omega
    rw [h1, Nat.add_mul_mod_self_left] at h
    have hlt : gstDigit Y q + gstDigit Y (q + 1) < 3 := by
      have := hQ q
      have := hQ (q + 1)
      have := op114_my34_digit_lt (q + 1) Y
      have := op114_my34_digit_lt q Y
      omega
    rw [h, Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel]
    omega

/-- For quiet `Y`, the digit `2` occurs in `4 * Y` exactly at the columns `p >= 1` where `Y` has the factor
`11` (digits `1` at `p - 1` and `p`): a CREATE of the x4 pass needs the cell `(1, 1)`. -/
-- LABEL: RESTATEMENT of f03 `digit_four_mul_eq_two` (L214) on gstDigit, through the GST digit formula
theorem op114_my34_digit_four_mul_eq_two (Y : Nat) (hQ : op114_my34_quiet Y) (p : Nat) (hp : 1 ≤ p) :
    gstDigit (4 * Y) p = 2 ↔ gstDigit Y p = 1 ∧ gstDigit Y (p - 1) = 1 := by
  obtain ⟨h0, hd⟩ := op114_my34_digits_four_mul_quiet_all Y hQ
  have h1 := hQ p
  have h2 := hQ (p - 1)
  have h3 := op114_my34_digit_lt p Y
  have h4 := op114_my34_digit_lt (p - 1) Y
  rw [hd p hp]
  constructor
  · intro h; omega
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- Column `0` of `4 * Y` never carries a `2` when `Y` is quiet. -/
-- LABEL: RESTATEMENT of f03 `digit_zero_four_mul_ne_two` (L229) on gstDigit
theorem op114_my34_digit_zero_four_mul_ne_two (Y : Nat) (hQ : op114_my34_quiet Y) :
    gstDigit (4 * Y) 0 ≠ 2 := by
  rw [(op114_my34_digits_four_mul_quiet_all Y hQ).1]
  exact hQ 0

/-- **THE QUIET PASS READS THE FACTOR `11`** (F02 T2, the forward half of Paid bridge B): for quiet `Y`,
`4 * Y` is quiet iff the digit word of `Y` contains no factor `11`.  (So the word that tiles by `0` and `11` when
`4 * Y` is quiet is the word of `4 * Y`, not of `Y`: `Y = 3 = 10_3` gives the quiet `12 = 110_3`.) -/
-- LABEL: RESTATEMENT of f03 `quiet_four_mul_iff` (L235) = F02 T2 on gstDigit, through the GST digit formula
theorem op114_my34_quiet_four_mul_iff (Y : Nat) (hQ : op114_my34_quiet Y) :
    op114_my34_quiet (4 * Y) ↔ op114_my34_no11 Y := by
  constructor
  · intro h p hp hpair
    exact h p ((op114_my34_digit_four_mul_eq_two Y hQ p hp).mpr hpair)
  · intro h q
    by_cases hq : q = 0
    · subst hq; exact op114_my34_digit_zero_four_mul_ne_two Y hQ
    · intro h2
      exact h q (by omega) ((op114_my34_digit_four_mul_eq_two Y hQ q (by omega)).mp h2)

-- LABEL: RESTATEMENT of f03 `four_mul_div_three_quiet` (L550) on gstDigit
theorem op114_my34_four_mul_div_three_quiet (Y : Nat) (hQ : op114_my34_quiet Y) :
    4 * Y / 3 = gstDigit Y 0 + 4 * (Y / 3) := by
  have h := op114_my34_digit_zero (4 * Y)
  rw [(op114_my34_digits_four_mul_quiet_all Y hQ).1, op114_my34_digit_zero Y] at h
  rw [op114_my34_digit_zero Y]
  omega

/-! ### The sixteenfold (lean-tree T8): three quiet levels `Y`, `4Y`, `16Y` force `Y = 0` -/

-- LABEL: RESTATEMENT of f03 `div_three_fortyeight` (L293) on gstDigit
theorem op114_my34_div_three_fortyeight (a Z : Nat) : (a + 48 * Z) / 3 = a / 3 + 16 * Z := by
  have h : 48 * Z = 3 * (16 * Z) := by omega
  rw [h, Nat.add_mul_div_left _ _ (by decide)]

/-- The closed carry class for `16 * Z + k`: if `k ∈ {2, 5, 6, 7}` then `16 * Z + k` is never quiet
(for quiet `Z < 3 ^ n`). -/
-- LABEL: RESTATEMENT of f03 `sixteenth_core` (L301) on gstDigit
theorem op114_my34_sixteenth_core : ∀ n Z k, Z < 3 ^ n → op114_my34_quiet Z →
    (k = 2 ∨ k = 5 ∨ k = 6 ∨ k = 7) → op114_my34_quiet (16 * Z + k) → False := by
  intro n
  induction n with
  | zero =>
    intro Z k hZ hQ hk hquiet
    have h0 : Z = 0 := by
      have h1 : (3 : Nat) ^ 0 = 1 := rfl
      omega
    have h0' : 16 * Z + k = k := by omega
    rw [h0'] at hquiet
    rcases hk with rfl | rfl | rfl | rfl
    · exact hquiet 0 (by decide)
    · exact hquiet 0 (by decide)
    · exact hquiet 1 (by decide)
    · exact hquiet 1 (by decide)
  | succ n ih =>
    intro Z k hZ hQ hk hquiet
    have hpow : (3 : Nat) ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
    rw [hpow] at hZ
    have hb : Z % 3 ≤ 1 := by
      have h := hQ 0
      rw [op114_my34_digit_zero] at h
      omega
    have hZ' : Z / 3 < 3 ^ n := by omega
    have hQ' : op114_my34_quiet (Z / 3) := by
      intro q
      have h := hQ (q + 1)
      rwa [← op114_my34_digit_div_three] at h
    have hlow : 16 * Z + k = (16 * (Z % 3) + k) + 48 * (Z / 3) := by omega
    have hdiv : (16 * Z + k) / 3 = (16 * (Z % 3) + k) / 3 + 16 * (Z / 3) := by
      rw [hlow, op114_my34_div_three_fortyeight]
    have hd0 : gstDigit (16 * Z + k) 0 = (16 * (Z % 3) + k) % 3 := by
      rw [op114_my34_digit_zero, hlow]
      omega
    have hd0' : (16 * (Z % 3) + k) % 3 ≠ 2 := by
      rw [← hd0]; exact hquiet 0
    have hquiet' : op114_my34_quiet (16 * (Z / 3) + (16 * (Z % 3) + k) / 3) := by
      intro q
      have h := hquiet (q + 1)
      rwa [op114_my34_digit_succ, hdiv, Nat.add_comm] at h
    have hk' : (16 * (Z % 3) + k) / 3 = 2 ∨ (16 * (Z % 3) + k) / 3 = 5
        ∨ (16 * (Z % 3) + k) / 3 = 6 ∨ (16 * (Z % 3) + k) / 3 = 7 := by
      rcases hk with rfl | rfl | rfl | rfl <;>
      · by_cases hb0 : Z % 3 = 0 <;> omega
    exact ih (Z / 3) _ hZ' hQ' hk' hquiet'

-- LABEL: RESTATEMENT of f03 `quiet_sixteenth_mul` (L349) = F02 T8 on gstDigit
theorem op114_my34_quiet_sixteenth_mul : ∀ n Y, Y < 3 ^ n → op114_my34_quiet Y →
    op114_my34_quiet (16 * Y) → Y = 0 := by
  intro n
  induction n with
  | zero =>
    intro Y hY _ _
    have h1 : (3 : Nat) ^ 0 = 1 := rfl
    omega
  | succ n ih =>
    intro Y hY hQ hquiet
    have hpow : (3 : Nat) ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
    rw [hpow] at hY
    have hb : Y % 3 ≤ 1 := by
      have h := hQ 0
      rw [op114_my34_digit_zero] at h
      omega
    have hY' : Y / 3 < 3 ^ n := by omega
    have hQ' : op114_my34_quiet (Y / 3) := by
      intro q
      have h := hQ (q + 1)
      rwa [← op114_my34_digit_div_three] at h
    have hlow : 16 * Y = 16 * (Y % 3) + 48 * (Y / 3) := by omega
    have hdiv : 16 * Y / 3 = 16 * (Y % 3) / 3 + 16 * (Y / 3) := by
      rw [hlow, op114_my34_div_three_fortyeight]
    have hquiet' : op114_my34_quiet (16 * (Y / 3) + 16 * (Y % 3) / 3) := by
      intro q
      have h := hquiet (q + 1)
      rwa [op114_my34_digit_succ, hdiv, Nat.add_comm] at h
    by_cases hb0 : Y % 3 = 0
    · have h0 : 16 * (Y % 3) / 3 = 0 := by omega
      rw [h0, Nat.add_zero] at hquiet'
      have h1 : Y / 3 = 0 := ih (Y / 3) hY' hQ' hquiet'
      omega
    · have h1 : 16 * (Y % 3) / 3 = 5 := by omega
      rw [h1] at hquiet'
      exact (op114_my34_sixteenth_core n (Y / 3) 5 hY' hQ' (Or.inr (Or.inl rfl)) hquiet').elim

/-- **F02 T8.**  A quiet integer `Y` whose sixteenfold `16 * Y` is also quiet is `0`. -/
-- LABEL: RESTATEMENT of f03 `quiet_sixteenth_mul'` (L392) = F02 T8 on gstDigit
theorem op114_my34_quiet_sixteenth (Y : Nat) (hQ : op114_my34_quiet Y) (h16 : op114_my34_quiet (16 * Y)) :
    Y = 0 :=
  op114_my34_quiet_sixteenth_mul (Y + 1) Y (by
    calc Y < 3 ^ Y := op114_my34_lt_three_pow_self Y
      _ ≤ 3 ^ (Y + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) hQ h16

/-! ## 3. The run theorem — PAID BRIDGE B (AS:29): `quiet (X / 4)` iff every maximal run of `1`s of `X` has even length

Boss's derivation (AS:29): "Read the original rows from the real roof downward by base-3 division. The division cell has
remainder `a ∈ {0,1,2,3}`, original digit `d ∈ {0,1}`, quotient digit `⌊(3a+d)/4⌋`, and next remainder `(3a+d) mod 4`.
State 3 emits a quotient 2 at the next row. From the zero roof the only transitions avoiding state 3 are
`(0 →0 0)`, `(0 →1 1)`, `(1 →1 0)`; ending at state 3 is excluded by divisibility. Thus the quiet pass tiles by `0`
and `11`."  The repository's own kernel-verified proof of this statement is the lean-tree's run theorem
(f04_classification.lean, Lemma A `even_runs_four_mul`, Lemma B `even_runs_four_mul_quiet`, `run_theorem`).  It is
ported here verbatim from the lean-tree's `d` onto the monolith's `gstDigit`; the digit formula of `4 * Y` that
Lemma B consumes is the GST cell law of §2.  The division cell itself is made a theorem in §4. -/

-- LABEL: RESTATEMENT of f04 `word_succ` (L755) on gstDigit
theorem op114_my34_word_succ (N n : Nat) :
    op114_my34_word N (n + 1) = gstDigit N 0 :: op114_my34_word (N / 3) n := rfl

-- LABEL: RESTATEMENT of f04 `word_succ_succ` (L757) on gstDigit
theorem op114_my34_word_succ_succ (N n : Nat) :
    op114_my34_word N (n + 2) = gstDigit N 0 :: gstDigit (N / 3) 0 :: op114_my34_word (N / 3 / 3) n := rfl

-- LABEL: RESTATEMENT of f04 `even_runs_nil` (L760)
theorem op114_my34_even_runs_nil : EvenRuns [] := trivial

-- LABEL: RESTATEMENT of f04 `even_runs_cons_zero` (L762)
theorem op114_my34_even_runs_cons_zero (t : List Nat) : EvenRuns (0 :: t) ↔ EvenRuns t := by
  simp [EvenRuns]

-- LABEL: RESTATEMENT of f04 `even_runs_cons_one_one` (L765)
theorem op114_my34_even_runs_cons_one_one (t : List Nat) : EvenRuns (1 :: 1 :: t) ↔ EvenRuns t := by
  simp [EvenRuns]

-- LABEL: RESTATEMENT of f04 `not_even_runs_singleton_one` (L768)
theorem op114_my34_not_even_runs_singleton_one : ¬ EvenRuns [1] := by simp [EvenRuns]

-- LABEL: RESTATEMENT of f04 `not_even_runs_cons_two` (L770)
theorem op114_my34_not_even_runs_cons_two (t : List Nat) : ¬ EvenRuns (2 :: t) := by simp [EvenRuns]

/-- A `1` followed by anything but a `1` is a run of odd length. -/
-- LABEL: RESTATEMENT of f04 `not_even_runs_cons_one_ne` (L773)
theorem op114_my34_not_even_runs_cons_one_ne (a : Nat) (t : List Nat) (h : a ≠ 1) : ¬ EvenRuns (1 :: a :: t) := by
  by_cases h0 : a = 0
  · subst h0; simp [EvenRuns]
  · by_cases h2 : a = 2
    · subst h2; simp [EvenRuns]
    · obtain ⟨k, hk⟩ : ∃ k, a = k + 3 := ⟨a - 3, by omega⟩
      subst hk; simp [EvenRuns]

/-! ### Lemma A: even runs force a quiet fourfold -/

/-- **Lemma A (construction half of the run theorem), two consecutive lengths at once.** The statement is proved
for lengths `n` and `n + 1` simultaneously by induction on `n`: the case `gstDigit M 0 = 1` drops two digits. -/
-- LABEL: RESTATEMENT of f04 `even_runs_four_mul_aux` (L822) on gstDigit
theorem op114_my34_even_runs_four_mul_aux : ∀ n, (∀ M, M < 3 ^ n → EvenRuns (op114_my34_word M n) →
      ∃ Y, op114_my34_quiet Y ∧ M = 4 * Y)
    ∧ (∀ M, M < 3 ^ (n + 1) → EvenRuns (op114_my34_word M (n + 1)) → ∃ Y, op114_my34_quiet Y ∧ M = 4 * Y) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun M hM _ => ⟨0, op114_my34_quiet_zero, by have h1 : (3 : Nat) ^ 0 = 1 := rfl; omega⟩, ?_⟩
    intro M hM hE
    have hE' : EvenRuns [gstDigit M 0] := hE
    have h0lt : gstDigit M 0 < 3 := op114_my34_digit_lt 0 M
    rcases Nat.lt_or_ge (gstDigit M 0) 1 with hlt1 | hge1
    · have hd0 : gstDigit M 0 = 0 := by omega
      have hm : M % 3 = 0 := by rw [← op114_my34_digit_zero, hd0]
      exact ⟨0, op114_my34_quiet_zero, by omega⟩
    · rcases Nat.lt_or_ge (gstDigit M 0) 2 with hlt2 | hge2
      · rw [show gstDigit M 0 = 1 by omega] at hE'
        exact absurd hE' op114_my34_not_even_runs_singleton_one
      · rw [show gstDigit M 0 = 2 by omega] at hE'
        exact absurd hE' (op114_my34_not_even_runs_cons_two [])
  | succ n ih =>
    obtain ⟨ihA, ihB⟩ := ih
    refine ⟨ihB, ?_⟩
    intro M hM hE
    have hpow : (3 : Nat) ^ (n + 2) = 3 ^ (n + 1) * 3 := Nat.pow_succ 3 (n + 1)
    rw [hpow] at hM
    have hpow2 : (3 : Nat) ^ (n + 2) = 3 ^ n * 3 * 3 := by rw [Nat.pow_succ, Nat.pow_succ]
    have hM2 : M < 3 ^ n * 3 * 3 := by rw [← hpow2]; exact hM
    have hE' : EvenRuns (gstDigit M 0 :: gstDigit (M / 3) 0 :: op114_my34_word (M / 3 / 3) n) := by
      rw [op114_my34_word_succ] at hE
      exact hE
    have h0lt : gstDigit M 0 < 3 := op114_my34_digit_lt 0 M
    rcases Nat.lt_or_ge (gstDigit M 0) 1 with hlt1 | hge1
    · have hd0 : gstDigit M 0 = 0 := by omega
      rw [hd0, op114_my34_even_runs_cons_zero] at hE'
      have hE'' : EvenRuns (op114_my34_word (M / 3) (n + 1)) := hE'
      obtain ⟨Y, hQY, hM'⟩ := ihB (M / 3) (by omega) hE''
      have hm : M % 3 = 0 := by rw [← op114_my34_digit_zero, hd0]
      exact ⟨3 * Y, op114_my34_quiet_three_mul Y hQY, by omega⟩
    · rcases Nat.lt_or_ge (gstDigit M 0) 2 with hlt2 | hge2
      · have hd1 : gstDigit M 0 = 1 := by omega
        rw [hd1] at hE'
        have h1lt : gstDigit (M / 3) 0 < 3 := op114_my34_digit_lt 0 (M / 3)
        by_cases hd1' : gstDigit (M / 3) 0 = 1
        · rw [hd1', op114_my34_even_runs_cons_one_one] at hE'
          obtain ⟨Y, hQY, hM'⟩ := ihA (M / 3 / 3) (by omega) hE'
          have hm : M % 3 = 1 := by rw [← op114_my34_digit_zero, hd1]
          have hm' : (M / 3) % 3 = 1 := by rw [← op114_my34_digit_zero, hd1']
          exact ⟨1 + 9 * Y, op114_my34_quiet_one_add_nine_mul Y hQY, by omega⟩
        · exact absurd hE' (op114_my34_not_even_runs_cons_one_ne _ _ hd1')
      · have hd2 : gstDigit M 0 = 2 := by omega
        rw [hd2] at hE'
        exact absurd hE' (op114_my34_not_even_runs_cons_two _)

/-- **Lemma A (construction half of the run theorem).**  If the length-`n` digit word of `M < 3 ^ n` has even
runs then `M = 4 * Y` for a quiet `Y` (in particular `4 ∣ M` and `M / 4` is quiet). -/
-- LABEL: RESTATEMENT of f04 `even_runs_four_mul` (L876) on gstDigit
theorem op114_my34_even_runs_four_mul (n M : Nat) (hM : M < 3 ^ n) (hE : EvenRuns (op114_my34_word M n)) :
    ∃ Y, op114_my34_quiet Y ∧ M = 4 * Y :=
  (op114_my34_even_runs_four_mul_aux n).1 M hM hE

/-! ### Lemma B: the digit word of a quiet fourfold has even runs -/

/-- **Lemma B (runs half of the run theorem), two consecutive lengths at once.** As in Lemma A, the case
`gstDigit Y 0 = 1` drops two digits, so the statement for lengths `n` and `n + 1` is proved together. -/
-- LABEL: RESTATEMENT of f04 `even_runs_four_mul_quiet_aux` (L884) on gstDigit, through the GST digit formula of §2
theorem op114_my34_even_runs_four_mul_quiet_aux : ∀ n, (∀ Y, op114_my34_quiet Y → op114_my34_quiet (4 * Y) →
      4 * Y < 3 ^ n → EvenRuns (op114_my34_word (4 * Y) n))
    ∧ (∀ Y, op114_my34_quiet Y → op114_my34_quiet (4 * Y) → 4 * Y < 3 ^ (n + 1) →
      EvenRuns (op114_my34_word (4 * Y) (n + 1))) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun Y _ _ _ => trivial, ?_⟩
    intro Y hQ _ hlt
    have h1 : (3 : Nat) ^ 1 = 3 := rfl
    rw [h1] at hlt
    have hY0 : Y = 0 := by omega
    subst hY0
    have hz : gstDigit (4 * 0) 0 = 0 := op114_my34_digits_zero 0
    show EvenRuns (gstDigit (4 * 0) 0 :: op114_my34_word (4 * 0 / 3) 0)
    rw [hz, op114_my34_even_runs_cons_zero]
    trivial
  | succ n ih =>
    obtain ⟨ihA, ihB⟩ := ih
    refine ⟨ihB, ?_⟩
    intro Y hQ hQ4 hlt
    have hpow : (3 : Nat) ^ (n + 2) = 3 ^ (n + 1) * 3 := Nat.pow_succ 3 (n + 1)
    rw [hpow] at hlt
    have hpow2 : (3 : Nat) ^ (n + 2) = 3 ^ n * 3 * 3 := by rw [Nat.pow_succ, Nat.pow_succ]
    have hbound : 4 * Y < 3 ^ n * 3 * 3 := by rw [← hpow2]; exact hlt
    obtain ⟨h0, hd⟩ := op114_my34_digits_four_mul_quiet_all Y hQ
    have hQ' : op114_my34_quiet (Y / 3) := by
      intro q
      have h := hQ (q + 1)
      rwa [← op114_my34_digit_div_three] at h
    have hQ'' : op114_my34_quiet (Y / 3 / 3) := by
      intro q
      have h := hQ' (q + 1)
      rwa [← op114_my34_digit_div_three] at h
    have hdiv : 4 * Y / 3 = gstDigit Y 0 + 4 * (Y / 3) := op114_my34_four_mul_div_three_quiet Y hQ
    have h0lt : gstDigit Y 0 < 3 := op114_my34_digit_lt 0 Y
    have hQdiv : op114_my34_quiet (4 * Y / 3) := ((op114_my34_quiet_iff_zero_div (4 * Y)).mp hQ4).2
    rw [op114_my34_word_succ, h0]
    rcases Nat.lt_or_ge (gstDigit Y 0) 1 with hlt1 | hge1
    · have hd0 : gstDigit Y 0 = 0 := by omega
      rw [hd0, op114_my34_even_runs_cons_zero, hdiv, hd0]
      have hz : 0 + 4 * (Y / 3) = 4 * (Y / 3) := by omega
      rw [hz]
      rw [hdiv, hd0, hz] at hQdiv
      have hlt' : 4 * (Y / 3) < 3 ^ (n + 1) := by omega
      exact ihB (Y / 3) hQ' hQdiv hlt'
    · rcases Nat.lt_or_ge (gstDigit Y 0) 2 with hlt2 | hge2
      · have hd1 : gstDigit Y 0 = 1 := by omega
        rw [hd1, hdiv, hd1, op114_my34_word_succ]
        have hdM : gstDigit (1 + 4 * (Y / 3)) 0 = (gstDigit (Y / 3) 0 + 1) % 3 := by
          rw [op114_my34_digit_zero, op114_my34_digit_zero]
          omega
        have h1lt : gstDigit (Y / 3) 0 < 3 := op114_my34_digit_lt 0 (Y / 3)
        rw [hdiv, hd1] at hQdiv
        by_cases hd1' : gstDigit (Y / 3) 0 = 1
        · exfalso
          rw [hd1'] at hdM
          have hdM2 : gstDigit (1 + 4 * (Y / 3)) 0 = 2 := by rw [hdM] <;> decide
          have h2 : gstDigit (4 * Y) 1 = 2 := by
            rw [← op114_my34_digit_div_three, hdiv, hd1]
            exact hdM2
          exact hQ4 1 h2
        · have hd0' : gstDigit (Y / 3) 0 = 0 := by
            have hq0 := hQ' 0
            omega
          rw [hd0'] at hdM
          have hdM1 : gstDigit (1 + 4 * (Y / 3)) 0 = 1 := by rw [hdM] <;> decide
          have hdMdiv : (1 + 4 * (Y / 3)) / 3 = 4 * (Y / 3 / 3) := by
            have hz : (Y / 3) % 3 = 0 := by rw [← op114_my34_digit_zero, hd0']
            omega
          rw [hdM1, hdMdiv, op114_my34_even_runs_cons_one_one]
          have hQd' : op114_my34_quiet ((1 + 4 * (Y / 3)) / 3) :=
            ((op114_my34_quiet_iff_zero_div (1 + 4 * (Y / 3))).mp hQdiv).2
          rw [hdMdiv] at hQd'
          have hlt' : (1 + 4 * (Y / 3)) / 3 < 3 ^ n := by omega
          rw [hdMdiv] at hlt'
          exact ihA (Y / 3 / 3) hQ'' hQd' hlt'
      · exfalso
        have hd2 : gstDigit Y 0 = 2 := by omega
        exact absurd hd2 (hQ 0)

/-- **Lemma B (runs half of the run theorem).**  If `Y` and `4 * Y` are quiet and `4 * Y < 3 ^ n` then the
length-`n` digit word of `4 * Y` has even runs. -/
-- LABEL: RESTATEMENT of f04 `even_runs_four_mul_quiet` (L965) on gstDigit
theorem op114_my34_even_runs_four_mul_quiet (n Y : Nat) (hQ : op114_my34_quiet Y)
    (hQ4 : op114_my34_quiet (4 * Y)) (hlt : 4 * Y < 3 ^ n) :
    EvenRuns (op114_my34_word (4 * Y) n) :=
  (op114_my34_even_runs_four_mul_quiet_aux n).1 Y hQ hQ4 hlt

/-! ### The run theorem: Paid bridge B as a Lean certificate -/

/-- **PAID BRIDGE B (AS:29; the lean-tree's run theorem, C02 T2).**  Let `X < 3 ^ n` be quiet with `4 ∣ X`.
Then `X / 4` is quiet iff every maximal run of consecutive `1`-digits of `X` has even length, i.e. iff the
length-`n` digit word of `X` (least significant digit first) has even runs: the quiet pass tiles by `0` and `11`. -/
-- LABEL: RESTATEMENT of f04 `run_theorem` (L974) = C02 T2 = Paid bridge B (AS:29) on gstDigit
theorem op114_my34_bridge_B (n X : Nat) (hX : X < 3 ^ n) (hQ : op114_my34_quiet X) (h4 : 4 ∣ X) :
    op114_my34_quiet (X / 4) ↔ EvenRuns (op114_my34_word X n) := by
  constructor
  · intro h
    obtain ⟨Y, hY⟩ : ∃ Y, X = 4 * Y := ⟨X / 4, (Nat.mul_div_cancel' h4).symm⟩
    subst hY
    have hY4 : 4 * Y / 4 = Y := by omega
    rw [hY4] at h
    exact op114_my34_even_runs_four_mul_quiet n Y h hQ hX
  · intro h
    obtain ⟨Y, hQY, hY⟩ := op114_my34_even_runs_four_mul n X hX h
    have h4' : 4 * Y / 4 = Y := by omega
    rw [hY, h4']
    exact hQY

-- LABEL: RESTATEMENT of f04's size bound `Y < 3 ^ (Y + 1)` (the calc at L388) on gstDigit
theorem op114_my34_lt_three_pow_succ (x : Nat) : x < 3 ^ (x + 1) :=
  Nat.lt_of_lt_of_le (op114_my34_lt_three_pow_self x) (Nat.pow_le_pow_right (by decide) (Nat.le_succ x))

/-- **THE PREDECESSOR FORM, WITHOUT A LENGTH.**  For a quiet `X` divisible by 4, `X / 4` is quiet iff the digit
word of `X` has even runs at every length covering `X` (equivalently, at any one such length). -/
-- LABEL: NEW (the length-free form of Paid bridge B: both directions of `op114_my34_bridge_B` at n = X + 1 and at arbitrary n)
theorem op114_my34_bridge_B_runs (X : Nat) (hQ : op114_my34_quiet X) (h4 : 4 ∣ X) :
    op114_my34_quiet (X / 4) ↔ ∀ n, X < 3 ^ n → EvenRuns (op114_my34_word X n) :=
  ⟨fun h n hX => (op114_my34_bridge_B n X hX hQ h4).mp h,
   fun h => (op114_my34_bridge_B (X + 1) X (op114_my34_lt_three_pow_succ X) hQ h4).mpr
     (h (X + 1) (op114_my34_lt_three_pow_succ X))⟩

/-! ### Even runs force quietness; the combined characterization -/

/-- The head of a list with even runs is `0` or `1`. -/
-- LABEL: RESTATEMENT of f04 `even_runs_cons_le_one` (L1005)
theorem op114_my34_even_runs_cons_le_one (a : Nat) (t : List Nat) (h : EvenRuns (a :: t)) : a ≤ 1 := by
  by_cases h1 : a = 1
  · omega
  · by_cases h0 : a = 0
    · omega
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
      rcases k with _ | k
      · rw [hk] at h
        simp [EvenRuns] at h
      · rw [hk] at h
        simp [EvenRuns] at h

/-- Even runs force every digit of the word to be `0` or `1` (two consecutive lengths at once, since the case
`gstDigit N 0 = 1` drops two digits). -/
-- LABEL: RESTATEMENT of f04 `even_runs_digits_le_one_aux` (L1020) on gstDigit
theorem op114_my34_even_runs_digits_le_one_aux : ∀ n, (∀ N, EvenRuns (op114_my34_word N n) → ∀ q, q < n → gstDigit N q ≤ 1)
    ∧ (∀ N, EvenRuns (op114_my34_word N (n + 1)) → ∀ q, q < n + 1 → gstDigit N q ≤ 1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun N _ q hq => by exfalso; omega, ?_⟩
    intro N hE q hq
    have hE' : EvenRuns [gstDigit N 0] := hE
    have h0 : gstDigit N 0 ≤ 1 := op114_my34_even_runs_cons_le_one _ _ hE'
    have hq0 : q = 0 := by omega
    subst hq0
    exact h0
  | succ n ih =>
    obtain ⟨ihA, ihB⟩ := ih
    refine ⟨ihB, ?_⟩
    intro N hE q hq
    have hE' : EvenRuns (gstDigit N 0 :: op114_my34_word (N / 3) (n + 1)) := by
      rw [op114_my34_word_succ] at hE; exact hE
    have h0 : gstDigit N 0 ≤ 1 := op114_my34_even_runs_cons_le_one _ _ hE'
    by_cases hq0 : q = 0
    · subst hq0; exact h0
    · rcases Nat.lt_or_ge (gstDigit N 0) 1 with hlt1 | hge1
      · have hd0 : gstDigit N 0 = 0 := by omega
        rw [hd0, op114_my34_even_runs_cons_zero] at hE'
        have h1 := ihB (N / 3) hE' (q - 1) (by omega)
        rw [op114_my34_digit_div_three, show q - 1 + 1 = q by omega] at h1
        exact h1
      · have hd1 : gstDigit N 0 = 1 := by omega
        rw [hd1] at hE'
        have hE'' : EvenRuns (1 :: gstDigit (N / 3) 0 :: op114_my34_word (N / 3 / 3) n) := by
          rw [op114_my34_word_succ] at hE'
          exact hE'
        have h1lt : gstDigit (N / 3) 0 < 3 := op114_my34_digit_lt 0 (N / 3)
        by_cases hd1' : gstDigit (N / 3) 0 = 1
        · rw [hd1', op114_my34_even_runs_cons_one_one] at hE''
          by_cases hq1 : q = 1
          · subst hq1
            rw [← op114_my34_digit_div_three]
            omega
          · have h2 := ihA (N / 3 / 3) hE'' (q - 2) (by omega)
            rw [op114_my34_digit_div_three, op114_my34_digit_div_three, show q - 2 + 1 + 1 = q by omega] at h2
            exact h2
        · exact absurd hE'' (op114_my34_not_even_runs_cons_one_ne _ _ hd1')

/-- Every digit of a word with even runs is `0` or `1`. -/
-- LABEL: RESTATEMENT of f04 `even_runs_digits_le_one` (L1064) on gstDigit
theorem op114_my34_even_runs_digits_le_one (n N : Nat) (hE : EvenRuns (op114_my34_word N n)) :
    ∀ q, q < n → gstDigit N q ≤ 1 :=
  (op114_my34_even_runs_digits_le_one_aux n).1 N hE

/-- Even runs in the length-`n` word of `N < 3 ^ n` force `N` to be quiet. -/
-- LABEL: RESTATEMENT of f04 `even_runs_quiet` (L1078) on gstDigit
theorem op114_my34_even_runs_quiet (n N : Nat) (hN : N < 3 ^ n) (hE : EvenRuns (op114_my34_word N n)) :
    op114_my34_quiet N := by
  apply op114_my34_quiet_of_digits N n hN
  intro q hq
  have h1 := op114_my34_even_runs_digits_le_one n N hE q hq
  omega

/-- **Combined: the quiet fourfolds are exactly the numbers whose digit word has even runs.**  For `N < 3 ^ n`:
`EvenRuns (word N n)` iff `N` is quiet and `N = 4 * Y` with `Y` quiet. -/
-- LABEL: RESTATEMENT of f04 `even_runs_iff_quiet_four_mul` (L1104) on gstDigit
theorem op114_my34_even_runs_iff_quiet_four_mul (n N : Nat) (hN : N < 3 ^ n) :
    EvenRuns (op114_my34_word N n) ↔ op114_my34_quiet N ∧ ∃ Y, op114_my34_quiet Y ∧ N = 4 * Y := by
  constructor
  · intro h
    obtain ⟨Y, hQY, hY⟩ := op114_my34_even_runs_four_mul n N hN h
    exact ⟨op114_my34_even_runs_quiet n N hN h, Y, hQY, hY⟩
  · intro ⟨hQ, Y, hQY, hY⟩
    subst hY
    exact op114_my34_even_runs_four_mul_quiet n Y hQY hQ hN

/-- **THE CORRECTION OF THE BRIEF'S PHRASING.**  `quiet (4 * Y)` is NOT equivalent to "the word of `Y` tiles by
`0` and `11`": `Y = 3` is a counterexample (`4 * 3 = 12 = 110_3` is quiet, the word `10` of `Y` has an odd run).
The exact statements are `op114_my34_quiet_four_mul_iff` (no factor `11` in the word of `Y`) and
`op114_my34_even_runs_iff_quiet_four_mul` (the word of `4 * Y` tiles). -/
-- LABEL: NEW (counterexample to the literal reading "quiet (4·Y) iff the word of Y tiles by 0 and 11")
theorem op114_my34_literal_reading_false :
    op114_my34_quiet (4 * 3) ∧ ¬ EvenRuns (op114_my34_word 3 2) := by
  refine ⟨op114_my34_quiet_of_digits 12 3 (by decide) (by decide), ?_⟩
  intro h
  have h' : EvenRuns (gstDigit 3 0 :: op114_my34_word (3 / 3) 1) := h
  rw [show gstDigit 3 0 = 0 by decide, op114_my34_even_runs_cons_zero] at h'
  have h'' : EvenRuns (op114_my34_word 1 1) := h'
  have h''' : EvenRuns [gstDigit 1 0] := h''
  rw [show gstDigit 1 0 = 1 by decide] at h'''
  exact op114_my34_not_even_runs_singleton_one h'''

/-! ## 4. Boss's division cell (AS:29) as laws: the backward pass read from the roof

"Read the original rows from the real roof downward by base-3 division. The division cell has remainder `a ∈ {0,1,2,3}`,
original digit `d ∈ {0,1}`, quotient digit `⌊(3a+d)/4⌋`, and next remainder `(3a+d) mod 4`."  The remainder at row
`p` is the roof prefix `X / 3^p` of `X` taken modulo the divisor; the cell law below is exact for every divisor. -/

/-- Dropping the bottom row: the roof prefix `X / 3^p` is three times the roof prefix above it plus the digit. -/
-- LABEL: RESTATEMENT of f03 `carry_succ`'s arithmetic core (L423, `h3`) as a standalone law on gstDigit
theorem op114_my34_div_succ (X p : Nat) : X / 3 ^ p = 3 * (X / 3 ^ (p + 1)) + gstDigit X p := by
  unfold gstDigit
  have hpow : 3 ^ (p + 1) = 3 ^ p * 3 := Nat.pow_succ 3 p
  rw [hpow, ← Nat.div_div_eq_div_mul]
  exact (Nat.div_add_mod (X / 3 ^ p) 3).symm

/-- **THE DIVISION CELL (AS:29), FOR EVERY DIVISOR `B > 0`.**  With `a = (X / 3^(p+1)) % B` the remainder entering
row `p` and `d = gstDigit X p` the original digit: the next remainder is `(3a + d) mod B` and the quotient digit
of `X / B` at row `p` is `⌊(3a + d) / B⌋` (reduced mod 3). -/
-- LABEL: NEW (Boss's paper derivation AS:29 "The division cell has remainder a, original digit d, quotient digit ⌊(3a+d)/4⌋, and next remainder (3a+d) mod 4" as an exact law for every divisor)
theorem op114_my34_division_cell (B X p : Nat) (hB : 0 < B) :
    (X / 3 ^ p) % B = (3 * ((X / 3 ^ (p + 1)) % B) + gstDigit X p) % B ∧
      gstDigit (X / B) p = ((3 * ((X / 3 ^ (p + 1)) % B) + gstDigit X p) / B) % 3 := by
  have h1 := op114_my34_div_succ X p
  have h2 := Nat.mod_add_div (X / 3 ^ (p + 1)) B
  have h3 : 3 * (X / 3 ^ (p + 1)) + gstDigit X p
      = (3 * ((X / 3 ^ (p + 1)) % B) + gstDigit X p) + B * (3 * ((X / 3 ^ (p + 1)) / B)) := by
    calc 3 * (X / 3 ^ (p + 1)) + gstDigit X p
        = 3 * ((X / 3 ^ (p + 1)) % B + B * ((X / 3 ^ (p + 1)) / B)) + gstDigit X p := by rw [h2]
      _ = (3 * ((X / 3 ^ (p + 1)) % B) + gstDigit X p) + B * (3 * ((X / 3 ^ (p + 1)) / B)) := by
          rw [Nat.mul_add, Nat.mul_left_comm]
          omega
  constructor
  · rw [h1, h3, Nat.add_mul_mod_self_left]
  · have hg : gstDigit (X / B) p = (X / B / 3 ^ p) % 3 := rfl
    have hdiv : (X / B) / 3 ^ p = (X / 3 ^ p) / B := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [hg, hdiv, h1, h3]
    have h4 : ((3 * ((X / 3 ^ (p + 1)) % B) + gstDigit X p) + B * (3 * ((X / 3 ^ (p + 1)) / B))) / B
        = (3 * ((X / 3 ^ (p + 1)) % B) + gstDigit X p) / B + 3 * ((X / 3 ^ (p + 1)) / B) :=
      Nat.add_mul_div_left _ _ hB
    rw [h4, Nat.add_mul_mod_self_left]

/-- **THE DIVISION REMAINDER IS THE FORWARD CARRY OF THE PREDECESSOR.**  For `X = 4 * Y` the division remainder
of `X` at row `p` (divisor 4) is the x4 carry of `Y` entering row `p`: Boss's backward cell and the repository's
`carry4` (PFDivisionFCarryGeometryLaw) are the same object. -/
-- LABEL: NEW (AS:29's division remainder identified with PF's `carry4` through `op114_pf_carry4_lt_four`)
theorem op114_my34_remainder_eq_carry4 (Y p : Nat) : ((4 * Y) / 3 ^ p) % 4 = carry4 Y p := by
  have hs := Nat.mod_add_div Y (3 ^ p)
  have h : 4 * Y = 4 * (Y % 3 ^ p) + 3 ^ p * (4 * (Y / 3 ^ p)) := by
    calc 4 * Y = 4 * (Y % 3 ^ p + 3 ^ p * (Y / 3 ^ p)) := by rw [hs]
      _ = 4 * (Y % 3 ^ p) + 3 ^ p * (4 * (Y / 3 ^ p)) := by rw [Nat.mul_add, Nat.mul_left_comm]
  have h1 : 4 * Y / 3 ^ p = 4 * (Y % 3 ^ p) / 3 ^ p + 4 * (Y / 3 ^ p) := by
    rw [h, Nat.add_mul_div_left _ _ (op114_my34_one_le_three_pow p)]
  unfold carry4
  rw [h1, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (op114_pf_carry4_lt_four Y p)

/-- **THE FOUR TRANSITIONS OF THE QUIET DIVISION CELL (AS:29).**  Entering row `p` with remainder `0` or `1`
and reading a digit `0` or `1`: `(0,0) ↦ 0`, `(0,1) ↦ 1`, `(1,1) ↦ 0` and the excluded `(1,0) ↦ 3`, which
emits a quotient 2 at the next row. -/
-- LABEL: NEW (AS:29 "From the zero roof the only transitions avoiding state 3 are (0→0 0), (0→1 1), (1→1 0)")
theorem op114_my34_division_transitions (X p : Nat) (hQ : op114_my34_quiet X)
    (h : (X / 3 ^ (p + 1)) % 4 ≤ 1) :
    (((X / 3 ^ (p + 1)) % 4 = 0 ∧ gstDigit X p = 0 ∧ (X / 3 ^ p) % 4 = 0) ∨
      ((X / 3 ^ (p + 1)) % 4 = 0 ∧ gstDigit X p = 1 ∧ (X / 3 ^ p) % 4 = 1) ∨
      ((X / 3 ^ (p + 1)) % 4 = 1 ∧ gstDigit X p = 1 ∧ (X / 3 ^ p) % 4 = 0)) ∨
      ((X / 3 ^ (p + 1)) % 4 = 1 ∧ gstDigit X p = 0 ∧ (X / 3 ^ p) % 4 = 3) := by
  rw [(op114_my34_division_cell 4 X p (by decide)).1]
  have hd : gstDigit X p ≤ 1 := by
    have h1 := hQ p
    have h2 := op114_my34_digit_lt p X
    omega
  -- abstract the two inputs of the cell as variables (omega handles the flat cell arithmetic)
  obtain ⟨m, hm⟩ : ∃ m, (X / 3 ^ (p + 1)) % 4 = m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, gstDigit X p = e := ⟨_, rfl⟩
  rw [hm] at h
  rw [hm, he]
  rw [he] at hd
  have hm4 : m < 4 := by
    rw [← hm]; exact Nat.mod_lt _ (by decide)
  clear hm he
  rcases Nat.lt_or_ge m 1 with h0 | h1
  · have hm0 : m = 0 := by omega
    subst hm0
    rcases Nat.lt_or_ge e 1 with h0 | h1
    · have he0 : e = 0 := by omega
      subst he0
      left
      left
      omega
    · have he1 : e = 1 := by omega
      subst he1
      left
      right
      left
      omega
  · have hm1 : m = 1 := by omega
    subst hm1
    rcases Nat.lt_or_ge e 1 with h0 | h1
    · have he0 : e = 0 := by omega
      subst he0
      right
      omega
    · have he1 : e = 1 := by omega
      subst he1
      left
      right
      right
      omega

/-- **STATE 3 EMITS A QUOTIENT 2.**  On quiet `X` the quotient digit of `X / 4` at row `p` is 2 exactly when
the division remainder entering that row is 3. -/
-- LABEL: NEW (AS:29 "State 3 emits a quotient 2 at the next row", exact law)
theorem op114_my34_state_three_iff (X : Nat) (hQ : op114_my34_quiet X) (p : Nat) :
    gstDigit (X / 4) p = 2 ↔ (X / 3 ^ (p + 1)) % 4 = 3 := by
  have hd : gstDigit X p ≤ 1 := by
    have h1 := hQ p
    have h2 := op114_my34_digit_lt p X
    omega
  have ha : (X / 3 ^ (p + 1)) % 4 < 4 := Nat.mod_lt _ (by decide)
  have hle : (3 * ((X / 3 ^ (p + 1)) % 4) + gstDigit X p) / 4 < 3 := by omega
  rw [(op114_my34_division_cell 4 X p (by decide)).2, Nat.mod_eq_of_lt hle]
  omega

/-- **THE BACKWARD AUTOMATON.**  For quiet `X` with `4 ∣ X`: `X / 4` is quiet iff every division remainder
`(X / 3^p) % 4` of `X` is `0` or `1` — the backward pass never visits the states 2 or 3.  (Forward direction:
the remainders are the carries of the quiet predecessor; backward direction: a state 3 emits a quotient 2.) -/
-- LABEL: NEW (the automaton form of Paid bridge B: Lemma A of §3 + `op114_my34_remainder_eq_carry4` + `op114_my34_state_three_iff`)
theorem op114_my34_bridge_B_automaton (X : Nat) (hQ : op114_my34_quiet X) (h4 : 4 ∣ X) :
    op114_my34_quiet (X / 4) ↔ ∀ p, (X / 3 ^ p) % 4 ≤ 1 := by
  constructor
  · intro h p
    obtain ⟨Y, hY⟩ : ∃ Y, X = 4 * Y := ⟨X / 4, (Nat.mul_div_cancel' h4).symm⟩
    subst hY
    have hY4 : 4 * Y / 4 = Y := by omega
    rw [hY4] at h
    rw [op114_my34_remainder_eq_carry4]
    exact op114_my34_carry4_quiet_band Y h p
  · intro h q h2
    have h3 := (op114_my34_state_three_iff X hQ q).mp h2
    have h4' := h (q + 1)
    omega

/-! ### The division cell of the Π map: divisor `64 = 4^3` -/

/-- **THE DIVISION CELL AT DIVISOR 64.**  On quiet `X` the quotient digit of `X / 64` at row `p` is 2 exactly
when the remainder `(X / 3^(p+1)) % 64` entering that row is at least 43 (the state `43` is the first that
emits a quotient 2: `3 * 43 + 0 = 129 >= 128 = 2 * 64`). -/
-- LABEL: NEW (Boss's division cell at the scale of the Π map `Y ↦ 64 * Y + 28`, HH:42)
theorem op114_my34_state_64_iff (X : Nat) (hQ : op114_my34_quiet X) (p : Nat) :
    gstDigit (X / 64) p = 2 ↔ 42 < (X / 3 ^ (p + 1)) % 64 := by
  have hd : gstDigit X p ≤ 1 := by
    have h1 := hQ p
    have h2 := op114_my34_digit_lt p X
    omega
  have ha : (X / 3 ^ (p + 1)) % 64 < 64 := Nat.mod_lt _ (by decide)
  have hle : (3 * ((X / 3 ^ (p + 1)) % 64) + gstDigit X p) / 64 < 3 := by omega
  rw [(op114_my34_division_cell 64 X p (by decide)).2, Nat.mod_eq_of_lt hle]
  omega

/-- **THE EXACT LIMIT OF THE RELAXED SCALE-ZERO BACKWARD DIRECTION.**  A relaxed scale-zero state is a quiet
`X` with `X % 64 = 28` (HH:42: `X = 64 * Z + 28`, so `Z = X / 64` is its candidate predecessor).  The candidate
is quiet iff every division-by-64 remainder of `X` stays below 43. -/
-- LABEL: NEW (the exact criterion for the relaxed backward implication `quiet (64 * Z + 28) → quiet Z`)
theorem op114_my34_division64_criterion (X : Nat) (hQ : op114_my34_quiet X) (hX : X % 64 = 28) :
    op114_my34_quiet (X / 64) ↔ ∀ p, (X / 3 ^ p) % 64 < 43 := by
  constructor
  · intro h p
    by_cases hp : p = 0
    · subst hp
      rw [Nat.pow_zero, Nat.div_one]
      omega
    · obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      subst hq
      by_cases hc : (X / 3 ^ (q + 1)) % 64 < 43
      · exact hc
      · exfalso
        have h2 : gstDigit (X / 64) q = 2 := (op114_my34_state_64_iff X hQ q).mpr (by omega)
        exact h q h2
  · intro h q h2
    have := (op114_my34_state_64_iff X hQ q).mp h2
    have := h (q + 1)
    omega

/-! ## 5. The scale-zero Π map and the genuine lift (HH:42) — moves 34 and 44

HH:42: "Unique scale-zero native lift. `(K = 3m + 1)`, `(4^K = 4 + 9 Y_m)`, `(Y_m = 28 (1 + 64 + ⋯ + 64^(m-1)) = (4/9)(64^m - 1))`.
Exact Π map `(Y_(m+1) = 64 Y_m + 28)`. Authentic roof excludes the other representatives modulo `(64^m)`. It does not
establish backward quietness. Relaxed residue-matching counterexample: quiet `(1595164 = 64·24924 + 28)` while `(24924)`
contains 2s; this is not the true lift."  The repository's object behind this is the Worldtrace tail of S5WorldtraceTailLaw:
`4^(1+3m) = 4 + 252 * wtTail m` with `wtTail m = (64^m - 1) / 63` (`op114_s5_dust_chart`, `op114_s5_wtTail_eq`), so
`Y_m = 28 * wtTail m`. -/

/-- The genuine scale-zero state of HH:42: `Y m = 28 * (1 + 64 + ⋯ + 64^(m-1)) = 28 * wtTail m`, so that
`4^(1+3m) = 4 + 9 * Y m`. -/
def op114_my34_Y (m : Nat) : Nat := 28 * op114_s5_wtTail m

/-- **THE DUST CHART IN THE Π COORDINATE.**  `4^(1+3m) = 4 + 9 * Y m` (S5 `op114_s5_dust_chart`: `4^(1+3m) = 4 + 252 * wtTail m`). -/
-- LABEL: RESTATEMENT of S5 `op114_s5_dust_chart` (L48) in the coordinate `Y m = 28 * wtTail m`
theorem op114_my34_dust_chart (m : Nat) : 4 ^ (1 + 3 * m) = 4 + 9 * op114_my34_Y m := by
  have h := op114_s5_dust_chart m
  have h9 : 9 * (28 * op114_s5_wtTail m) = 252 * op114_s5_wtTail m :=
    (Nat.mul_assoc 9 28 (op114_s5_wtTail m)).symm.trans rfl
  unfold op114_my34_Y
  omega

/-- **THE ROW SHIFT IN THE Π COORDINATE.**  Digit `q + 2` of the dust power `4^(1+3m)` is digit `q` of `Y m`
(S5 `op114_s5_dust_row_shift`, which reads the power's rows through the factor 28). -/
-- LABEL: RESTATEMENT of S5 `op114_s5_dust_row_shift` (L77) in the coordinate `Y m = 28 * wtTail m`
theorem op114_my34_dust_row_shift (m q : Nat) :
    gstDigit (4 ^ (1 + 3 * m)) (q + 2) = gstDigit (op114_my34_Y m) q :=
  op114_s5_dust_row_shift m q

/-- Digits `0` and `1` of `4 + 9 * Y` are `1, 1` (the `11_3` of `4 = 11_3`). -/
-- LABEL: NEW (core arithmetic: the two low rows of the chart `4 + 9 * Y`)
theorem op114_my34_digits_low_four_add_nine (Y : Nat) :
    gstDigit (4 + 9 * Y) 0 = 1 ∧ gstDigit (4 + 9 * Y) 1 = 1 := by
  unfold gstDigit
  rw [Nat.pow_zero, show (3 : Nat) ^ 1 = 3 from rfl]
  constructor <;> omega

/-- **QUIETNESS IS CARRIED BY THE Π COORDINATE.**  `4 + 9 * Y` is quiet iff `Y` is quiet: the two low rows
are `1, 1` and row `q + 2` is row `q` of `Y`. -/
-- LABEL: NEW (two applications of `op114_my34_quiet_iff_zero_div` on the chart `4 + 9 * Y`)
theorem op114_my34_quiet_add_four_nine (Y : Nat) : op114_my34_quiet (4 + 9 * Y) ↔ op114_my34_quiet Y := by
  rw [op114_my34_quiet_iff_zero_div (4 + 9 * Y), op114_my34_quiet_iff_zero_div Y]
  have h0 : gstDigit (4 + 9 * Y) 0 ≠ 2 := by
    rw [(op114_my34_digits_low_four_add_nine Y).1]
    decide
  have h1 : gstDigit (1 + 3 * Y) 0 ≠ 2 := by
    rw [op114_my34_digit_zero]
    omega
  have hdiv : (4 + 9 * Y) / 3 = 1 + 3 * Y := by omega
  have hdiv2 : (1 + 3 * Y) / 3 = Y := by omega
  constructor
  · intro h
    have h' : op114_my34_quiet (1 + 3 * Y) := by rw [← hdiv]; exact h.2
    have h'' := ((op114_my34_quiet_iff_zero_div (1 + 3 * Y)).mp h').2
    rw [hdiv2] at h''
    exact (op114_my34_quiet_iff_zero_div Y).mp h''
  · intro h
    have hq : op114_my34_quiet Y := (op114_my34_quiet_iff_zero_div Y).mpr h
    have h' : op114_my34_quiet (1 + 3 * Y) :=
      (op114_my34_quiet_iff_zero_div (1 + 3 * Y)).mpr ⟨h1, by rw [hdiv2]; exact hq⟩
    exact ⟨h0, by rw [hdiv]; exact h'⟩

/-- **QUIETNESS OF THE DUST POWER IS QUIETNESS OF ITS Π STATE.**  `4^(1+3m)` is quiet iff `Y m` is quiet. -/
-- LABEL: NEW (the dust chart of S5 composed with `op114_my34_quiet_add_four_nine`)
theorem op114_my34_dust_quiet_iff (m : Nat) :
    op114_my34_quiet (4 ^ (1 + 3 * m)) ↔ op114_my34_quiet (op114_my34_Y m) := by
  rw [op114_my34_dust_chart m]
  exact op114_my34_quiet_add_four_nine (op114_my34_Y m)

/-- **THE GENUINE LIFT IS A POWER.**  `9 * Y m + 4 = 4 * 64 ^ m = 4^(1 + 3m)`: the genuine scale-zero states are
exactly the numbers `Y` with `9 * Y + 4` a power of four with exponent `1 mod 3`. -/
-- LABEL: NEW (the dust chart of S5 read as the "unique genuine lift" of HH:42)
theorem op114_my34_genuine_eq_power (m : Nat) : 9 * op114_my34_Y m + 4 = 4 * 64 ^ m := by
  have h := op114_my34_dust_chart m
  have hpow : 4 ^ (1 + 3 * m) = 4 * 64 ^ m := by
    calc 4 ^ (1 + 3 * m) = 4 ^ (3 * m + 1) := by rw [Nat.add_comm]
      _ = 4 ^ (3 * m) * 4 := Nat.pow_succ 4 (3 * m)
      _ = (4 ^ 3) ^ m * 4 := by rw [Nat.pow_mul]
      _ = 64 ^ m * 4 := rfl
      _ = 4 * 64 ^ m := Nat.mul_comm _ _
  omega

/-- The genuine lift is unique: the equation `9 * Y + 4 = 4 * 64 ^ m` has the single solution `Y m`. -/
-- LABEL: NEW (uniqueness of the genuine lift from `op114_my34_genuine_eq_power`)
theorem op114_my34_genuine_unique (m Y : Nat) (h : 9 * Y + 4 = 4 * 64 ^ m) : Y = op114_my34_Y m := by
  have hg := op114_my34_genuine_eq_power m
  omega

/-- **THE EXACT Π MAP (HH:42).**  `Y_(m+1) = 64 * Y m + 28`. -/
-- LABEL: NEW (HH:42 "Exact Π map (Y_(m+1) = 64 Y_m + 28)" from S5 `op114_s5_wtTail_eq` `64^m = 1 + 63 * wtTail m`)
theorem op114_my34_pi_map (m : Nat) : op114_my34_Y (m + 1) = 64 * op114_my34_Y m + 28 := by
  have h1 := op114_s5_wtTail_eq (m + 1)
  have h0 := op114_s5_wtTail_eq m
  have hpow : (64 : Nat) ^ (m + 1) = 64 * 64 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hH : op114_s5_wtTail (m + 1) = 64 * op114_s5_wtTail m + 1 := by
    refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 63) ?_
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    omega
  unfold op114_my34_Y
  rw [hH]
  omega

/-- The Π map's backward read: the genuine predecessor is the quotient by 64 (`28 < 64`). -/
-- LABEL: NEW (HH:42: the predecessor of a genuine lift is its quotient by 64)
theorem op114_my34_pi_predecessor (m : Nat) : op114_my34_Y (m + 1) / 64 = op114_my34_Y m := by
  rw [op114_my34_pi_map m]
  omega

/-! ### The relaxed residue-matching counterexample as a theorem (HH:42, move 44) -/

/-- The counterexample's arithmetic, decided: `1595164 = 64 * 24924 + 28`, the ternary words
`1595164 = 10000001011011_3` (quiet) and `24924 = 1021012010_3` (digits 2 at rows 7 and 3). -/
-- LABEL: NEW (closed numerals of HH:42: "quiet (1595164=64·24924+28) while (24924) contains 2s")
theorem op114_my34_counterexample_numerals :
    1595164 = 64 * 24924 + 28 ∧ op114_my34_quiet 1595164 ∧ gstDigit 24924 7 = 2 ∧ gstDigit 24924 3 = 2 := by
  refine ⟨by decide, op114_my34_quiet_of_digits 1595164 14 (by decide) (by decide), ?_, ?_⟩
  · decide
  · decide

/-- `24924 = 28 * 890 + 4` is not a multiple of 28, hence not `28 *` (a base-64 repunit). -/
-- LABEL: NEW (closed numeral)
theorem op114_my34_counterexample_not_multiple_of_28 : ¬ 28 ∣ 24924 := by
  have h : 24924 % 28 = 4 := by decide
  omega

/-- **THE PROPERTY THAT FAILS (2): Boss's own form.**  `9 * 24924 + 4` is not a power of four with exponent
`1 mod 3`: `9 * Y + 4 = 4 * 64 ^ m` has no solution with `Y = 24924`. -/
-- LABEL: NEW (HH:42 "this is not the true lift" in the form `9 Y + 4 = 4 * 64^m` of the genuine lift)
theorem op114_my34_counterexample_not_a_power (m : Nat) : 9 * 24924 + 4 ≠ 4 * 64 ^ m := by
  cases m with
  | zero => decide
  | succ m =>
    intro h
    have hd : 64 ∣ 64 ^ (m + 1) := ⟨64 ^ m, by rw [Nat.pow_succ]; omega⟩
    have hmod : (56080 : Nat) % 64 = 16 := by decide
    omega

/-- **THE PROPERTY THAT FAILS (1): `24924` is not a genuine scale-zero state.**  Through S5's dust chart the
genuine states are exactly the `Y` with `9 * Y + 4 = 4 * 64 ^ m` (`op114_my34_genuine_eq_power`);
`9 * 24924 + 4` is no such power, so `24924` is no `Y m`. -/
-- LABEL: NEW (HH:42 "this is not the true lift": the candidate predecessor is not a genuine state `Y m` — S5's chart + the numeral)
theorem op114_my34_counterexample_not_genuine (m : Nat) : op114_my34_Y m ≠ 24924 := by
  intro h
  have hg := op114_my34_genuine_eq_power m
  rw [h] at hg
  exact op114_my34_counterexample_not_a_power m hg

/-- **THE PROPERTY THAT FAILS (3): the authentic roof.**  The candidate `X = 1595164` matches the genuine
residue `Y 2` modulo `64^2 = 4096` (the relaxed residue-matching) but lies strictly between the genuine
states `Y 3` and `Y 4`, so it is at no genuine scale. -/
-- LABEL: NEW (HH:42 "Authentic roof excludes the other representatives modulo (64^m)")
theorem op114_my34_counterexample_roof :
    op114_my34_Y 2 = 1820 ∧ op114_my34_Y 3 = 116508 ∧ op114_my34_Y 4 = 7456540 ∧
      1595164 % 4096 = 1820 ∧ 116508 < 1595164 ∧ 1595164 < 7456540 := by
  unfold op114_my34_Y
  decide

/-- **THE RELAXED-LIFT COUNTEREXAMPLE AS A THEOREM (HH:42, move 44).**  `1595164 = 64 * 24924 + 28` is quiet
while `24924` has digit 2s (rows 7 and 3); and `24924` is not the genuine lift `Y m` for any `m`. -/
-- LABEL: NEW (HH:42 "Relaxed residue-matching counterexample: quiet (1595164=64·24924+28) while (24924) contains 2s; this is not the true lift" — S5's genuine lift + PA's digit bridge + decide)
theorem op114_my34_relaxed_lift_counterexample :
    1595164 = 64 * 24924 + 28 ∧ op114_my34_quiet 1595164 ∧ ¬ op114_my34_quiet 24924 ∧
      (∀ m, op114_my34_Y m ≠ 24924) ∧ noTernaryTwo 1595164 = true ∧ noTernaryTwo 24924 = false := by
  obtain ⟨h1, h2, h7, h3⟩ := op114_my34_counterexample_numerals
  refine ⟨h1, h2, fun h => h 7 h7, op114_my34_counterexample_not_genuine,
    (op114_my34_quiet_iff_noTernaryTwo 1595164).mp h2, ?_⟩
  rw [← Bool.not_eq_true]
  intro h
  exact ((op114_my34_quiet_iff_noTernaryTwo 24924).mpr h) 3 op114_my34_counterexample_numerals.2.2.2

/-- **THE RELAXED BACKWARD DIRECTION IS FALSE.**  `quiet (64 * Z + 28)` does not imply `quiet Z`. -/
-- LABEL: NEW (the negation of the relaxed backward implication, from the counterexample)
theorem op114_my34_relaxed_backward_false :
    ¬ (∀ Z, op114_my34_quiet (64 * Z + 28) → op114_my34_quiet Z) := by
  intro h
  obtain ⟨h1, h2, h3, _⟩ := op114_my34_relaxed_lift_counterexample
  exact h3 (h 24924 (h1 ▸ h2))

/-- **WHERE THE RELAXED DIRECTION FAILS, EXACTLY.**  By `op114_my34_division64_criterion` the predecessor
`X / 64` of a relaxed state `X ≡ 28 [64]` is quiet iff all division-by-64 remainders of `X` stay below 43.
For `X = 1595164` (a relaxed state: `X % 64 = 28`, `X / 64 = 24924`) exactly the remainders at rows 4 and 8
(`45` and `51`) reach 43 or more: they are the two digit 2s of `X / 64 = 24924` (rows 3 and 7). -/
-- LABEL: NEW (the exact failing states of the counterexample through the division cell at divisor 64)
theorem op114_my34_counterexample_states :
    1595164 % 64 = 28 ∧ 1595164 / 64 = 24924 ∧
      ∀ p, (42 < (1595164 / 3 ^ p) % 64 ↔ p = 4 ∨ p = 8) := by
  refine ⟨by decide, by decide, ?_⟩
  have hlow : ∀ q, q < 14 → (42 < (1595164 / 3 ^ q) % 64 ↔ q = 4 ∨ q = 8) := by decide
  intro p
  by_cases hp : p < 14
  · exact hlow p hp
  · have hlt : 1595164 < 3 ^ 14 := by decide
    have hz : 1595164 / 3 ^ p = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hz]
    omega

/-! ### The scale-zero backward direction on the genuine lift (HH:21, move 34): its exact status -/

/-- The numeral `Y 2 = 28 * 65 = 1820 = 2111102_3`. -/
-- LABEL: NEW (closed numeral)
theorem op114_my34_Y_two_eq : op114_my34_Y 2 = 1820 := by
  unfold op114_my34_Y
  decide

/-- The genuine state `Y 2 = 1820 = 2111102_3` is not quiet (digit 0 is 2); equivalently `4^7 = 211110211_3`
is not quiet (`op114_my34_dust_quiet_iff 2`). -/
-- LABEL: NEW (closed numeral: the first non-quiet genuine state)
theorem op114_my34_not_quiet_Y_two : ¬ op114_my34_quiet (op114_my34_Y 2) := by
  rw [op114_my34_Y_two_eq]
  intro h
  have h0 := h 0
  rw [op114_my34_digit_zero] at h0
  omega

/-- The numerals `Y 0 = 0` and `Y 1 = 28 = 1001_3` (from S5 `op114_s5_wtTail_eq`). -/
-- LABEL: NEW (closed numerals through S5 `op114_s5_wtTail_eq`)
theorem op114_my34_Y_zero_one_eq : op114_my34_Y 0 = 0 ∧ op114_my34_Y 1 = 28 := by
  constructor
  · unfold op114_my34_Y
    have h := op114_s5_wtTail_eq 0
    rw [Nat.pow_zero] at h
    omega
  · unfold op114_my34_Y
    have h := op114_s5_wtTail_eq 1
    rw [show (64 : Nat) ^ 1 = 64 from rfl] at h
    omega

/-- The genuine states `Y 0 = 0` and `Y 1 = 28 = 1001_3` are quiet (they carry the quiet powers `4^1` and `4^4`). -/
-- LABEL: NEW (closed numerals: the two quiet genuine states)
theorem op114_my34_quiet_Y_zero_one : op114_my34_quiet (op114_my34_Y 0) ∧ op114_my34_quiet (op114_my34_Y 1) := by
  constructor
  · rw [op114_my34_Y_zero_one_eq.1]
    exact op114_my34_quiet_zero
  · rw [op114_my34_Y_zero_one_eq.2]
    exact op114_my34_quiet_of_digits 28 4 (by decide) (by decide)

/-- **THE SCALE-ZERO BACKWARD DIRECTION ON THE GENUINE LIFT IS THE TARGET ON ITS CHART (move 34).**  HH:21 asks
for `quiet (Y m) ⇒ quiet (Y (m-1))` on the unique genuine lift.  Exactly: that implication, for all `m ≥ 1`, holds
iff no genuine state `Y m` with `m ≥ 2` is quiet — i.e. (by `op114_my34_dust_quiet_iff`) iff every `4^(1 + 3m)`
with `m ≥ 2` has a ternary digit 2.  The descent from `m` to `2` is the implication itself; `Y 2` is not quiet.
So the backward direction cannot be established without proving that third of the target. -/
-- LABEL: NEW (the exact status of HH:21's backward implication: induction down the genuine lift + `op114_my34_not_quiet_Y_two`; the chart translation through S5)
theorem op114_my34_backward_iff_target :
    (∀ m, 1 ≤ m → op114_my34_quiet (op114_my34_Y m) → op114_my34_quiet (op114_my34_Y (m - 1)))
      ↔ (∀ m, 2 ≤ m → ¬ op114_my34_quiet (op114_my34_Y m)) := by
  constructor
  · intro hb m hm hq
    have key : ∀ n k, k ≤ n → op114_my34_quiet (op114_my34_Y k) → 2 ≤ k →
        op114_my34_quiet (op114_my34_Y 2) := by
      intro n
      induction n with
      | zero =>
        intro k hk _ h2
        omega
      | succ n ih =>
        intro k hk hqk hk2
        rcases Nat.lt_or_ge k 3 with hk3 | hk3
        · have hk' : k = 2 := by omega
          subst hk'
          exact hqk
        · have hq' := hb k (by omega) hqk
          exact ih (k - 1) (by omega) hq' (by omega)
    exact op114_my34_not_quiet_Y_two (key m m (Nat.le_refl m) hq hm)
  · intro h m hm hq
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have hm1 : m = 1 := by omega
      subst hm1
      exact op114_my34_quiet_Y_zero_one.1
    · exact absurd hq (h m hm2)

/-- **The same equivalence in the repository's `noTernaryTwo`, on the powers.**  The backward direction of HH:21
holds iff `noTernaryTwo (4^(1 + 3m)) = false` for every `m ≥ 2`. -/
-- LABEL: NEW (the chart translation of `op114_my34_backward_iff_target` through `op114_my34_dust_quiet_iff` and PA's bridge)
theorem op114_my34_backward_iff_target_noTernaryTwo :
    (∀ m, 1 ≤ m → noTernaryTwo (4 ^ (1 + 3 * m)) = true → noTernaryTwo (4 ^ (1 + 3 * (m - 1))) = true)
      ↔ (∀ m, 2 ≤ m → noTernaryTwo (4 ^ (1 + 3 * m)) = false) := by
  have hchart : ∀ m, (op114_my34_quiet (op114_my34_Y m) ↔ noTernaryTwo (4 ^ (1 + 3 * m)) = true) := by
    intro m
    rw [← op114_my34_dust_quiet_iff m]
    exact op114_my34_quiet_iff_noTernaryTwo _
  constructor
  · intro hb m hm
    rw [← Bool.not_eq_true]
    intro h
    have hq : op114_my34_quiet (op114_my34_Y m) := (hchart m).mpr h
    have key : ∀ n k, k ≤ n → op114_my34_quiet (op114_my34_Y k) → 2 ≤ k →
        op114_my34_quiet (op114_my34_Y 2) := by
      intro n
      induction n with
      | zero =>
        intro k hk _ h2
        omega
      | succ n ih =>
        intro k hk hqk hk2
        rcases Nat.lt_or_ge k 3 with hk3 | hk3
        · have hk' : k = 2 := by omega
          subst hk'
          exact hqk
        · have hk1 : 1 ≤ k := by omega
          have hq' := hb k hk1 ((hchart k).mp hqk)
          exact ih (k - 1) (by omega) ((hchart (k - 1)).mpr hq') (by omega)
    exact op114_my34_not_quiet_Y_two (key m m (Nat.le_refl m) hq hm)
  · intro hT m hm hq
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have hm1 : m = 1 := by omega
      subst hm1
      have h4 : op114_my34_quiet (4 ^ (1 + 3 * (1 - 1))) :=
        op114_my34_quiet_of_digits _ 3 (by decide) (by decide)
      exact (op114_my34_quiet_iff_noTernaryTwo _).mp h4
    · rw [hT m hm2] at hq
      exact Bool.noConfusion hq

/-! ## 6. The quotient-of-quiet-powers obstruction (AS:49, move 45) and the exact closure class

AS:49: "Signed centered exponent or quotient of quiet powers: For the negative representative, inversion changes the first
nonconstant quiet digit from 1 to 2 in the shared window. Two genuine quiet powers (256) and (4) give quotient (64 = 2101_3);
quietness is not closed under that quotient." -/

/-- The digits of `64 = 2101_3` (LSB first `1, 0, 1, 2`). -/
-- LABEL: NEW (closed numeral of AS:49 "64 = 2101_3")
theorem op114_my34_sixty_four_digits :
    gstDigit 64 0 = 1 ∧ gstDigit 64 1 = 0 ∧ gstDigit 64 2 = 1 ∧ gstDigit 64 3 = 2 := by
  decide

/-- **THE OBSTRUCTION (AS:49).**  `256 = 4^4 = 100111_3` and `4 = 4^1 = 11_3` are quiet powers of four; their
quotient `256 / 4 = 64 = 4^3 = 2101_3` has a digit 2.  Quietness is not closed under the quotient of quiet powers. -/
-- LABEL: NEW (AS:49 "Two genuine quiet powers (256) and (4) give quotient (64=2101_3); quietness is not closed under that quotient")
theorem op114_my34_quotient_obstruction :
    op114_my34_quiet (4 ^ 4) ∧ op114_my34_quiet (4 ^ 1) ∧ ¬ op114_my34_quiet (4 ^ 4 / 4 ^ 1) ∧
      4 ^ 4 / 4 ^ 1 = 64 ∧ noTernaryTwo (4 ^ 4) = true ∧ noTernaryTwo (4 ^ 1) = true ∧
      noTernaryTwo (4 ^ 4 / 4 ^ 1) = false := by
  have h256 : op114_my34_quiet 256 := op114_my34_quiet_of_digits 256 7 (by decide) (by decide)
  have h4 : op114_my34_quiet 4 := op114_my34_quiet_of_digits 4 3 (by decide) (by decide)
  have hdiv : 4 ^ 4 / 4 ^ 1 = 64 := by decide
  have h64 : ¬ op114_my34_quiet 64 := fun h => h 3 op114_my34_sixty_four_digits.2.2.2
  refine ⟨by rw [show (4 : Nat) ^ 4 = 256 from rfl]; exact h256, by rw [show (4 : Nat) ^ 1 = 4 from rfl]; exact h4,
    by rw [hdiv]; exact h64, hdiv, ?_, ?_, ?_⟩
  · rw [show (4 : Nat) ^ 4 = 256 from rfl]
    exact (op114_my34_quiet_iff_noTernaryTwo 256).mp h256
  · rw [show (4 : Nat) ^ 1 = 4 from rfl]
    exact (op114_my34_quiet_iff_noTernaryTwo 4).mp h4
  · rw [hdiv, ← Bool.not_eq_true]
    exact fun h => h64 ((op114_my34_quiet_iff_noTernaryTwo 64).mpr h)

/-- The word of `256 = 100111_3` (LSB first) is `1, 1, 1, 0, 0, 1`: its maximal runs of `1`s are `111` and `1`,
both of odd length. -/
-- LABEL: NEW (closed numeral: the word of 256)
theorem op114_my34_word_256 : op114_my34_word 256 6 = [1, 1, 1, 0, 0, 1] := by
  decide

/-- **WHY THE OBSTRUCTION: THE WORD OF `256` HAS ODD RUNS.**  By Paid bridge B the quotient of a quiet fourfold is
quiet iff its word has even runs; `256 = 4 * 64` has the odd maximal runs `111` and `1`. -/
-- LABEL: NEW (Paid bridge B decides the obstruction of AS:49)
theorem op114_my34_obstruction_by_runs : ¬ EvenRuns (op114_my34_word 256 6) ∧ 256 = 4 * 64 := by
  constructor
  · rw [op114_my34_word_256, op114_my34_even_runs_cons_one_one]
    exact op114_my34_not_even_runs_cons_one_ne 0 [0, 1] (by decide)
  · decide

/-- The obstruction of AS:49 derived from Paid bridge B (not from the digits of 64): `256` is quiet, `4 ∣ 256`,
and the word of `256` has an odd run, so `256 / 4` is not quiet. -/
-- LABEL: NEW (AS:49 through `op114_my34_bridge_B` and `op114_my34_obstruction_by_runs`)
theorem op114_my34_obstruction_from_bridge_B : ¬ op114_my34_quiet (4 ^ 4 / 4 ^ 1) := by
  have hQ : op114_my34_quiet 256 := op114_my34_quiet_of_digits 256 7 (by decide) (by decide)
  have h4 : 4 ∣ 256 := ⟨64, rfl⟩
  have hlt : 256 < 3 ^ 6 := by decide
  intro hdiv
  have h64 : op114_my34_quiet (256 / 4) := by
    have h : 4 ^ 4 / 4 ^ 1 = 256 / 4 := by decide
    -- REPAIR (lane run 52945194114): the goal holds `256 / 4`; rewrite it back to the stated form.
    rw [← h]
    exact hdiv
  exact op114_my34_obstruction_by_runs.1 ((op114_my34_bridge_B 6 256 hlt hQ h4).mp h64)

/-- **AS:49 IN THE REPOSITORY'S `noTernaryTwo`, DERIVED THROUGH PAID BRIDGE B.**  `4^4` and `4^1` pass
`noTernaryTwo`; `4^4 / 4^1` fails it — by the odd runs of `256 = 100111_3` (PF's cell laws through bridge B),
converted with PA's digit bridge. -/
-- LABEL: NEW (AS:49 through PF (bridge B's digit formula) and PA (`op114_my34_quiet_iff_noTernaryTwo`))
theorem op114_my34_obstruction_bridge_B_noTernaryTwo :
    noTernaryTwo (4 ^ 4) = true ∧ noTernaryTwo (4 ^ 1) = true ∧ noTernaryTwo (4 ^ 4 / 4 ^ 1) = false := by
  refine ⟨(op114_my34_quiet_iff_noTernaryTwo _).mp (op114_my34_quiet_of_digits _ 7 (by decide) (by decide)),
    (op114_my34_quiet_iff_noTernaryTwo _).mp (op114_my34_quiet_of_digits _ 3 (by decide) (by decide)), ?_⟩
  rw [← Bool.not_eq_true]
  intro h
  have hq : op114_my34_quiet (4 ^ 4 / 4 ^ 1) := (op114_my34_quiet_iff_noTernaryTwo _).mpr h
  exact op114_my34_obstruction_from_bridge_B hq

/-- **THE LARGEST CLASS ON WHICH QUIETNESS IS CLOSED UNDER THE QUOTIENT BY 4.**  For a quiet `X` with `4 ∣ X` the
following agree: (i) `X / 4` is quiet; (ii) the word of `X` has even runs; (iii) `X` is the fourfold of a quiet
`Y` whose word has no factor `11`; (iv) `X` and `X / 4` are both quiet.  Outside this class — a quiet multiple of
4 whose word has an odd maximal run — the quotient has a digit 2, emitted exactly at the rows where the backward
division pass visits state 3. -/
-- LABEL: NEW (the exact closure class: Paid bridge B + `op114_my34_quiet_four_mul_iff` + `op114_my34_state_three_iff`)
theorem op114_my34_quotient_closure_class (X : Nat) (hQ : op114_my34_quiet X) (h4 : 4 ∣ X) :
    (op114_my34_quiet (X / 4) ↔ op114_my34_quiet X ∧ op114_my34_quiet (X / 4)) ∧
      (op114_my34_quiet X ∧ op114_my34_quiet (X / 4) ↔ ∃ Y, op114_my34_quiet Y ∧ op114_my34_no11 Y ∧ X = 4 * Y) ∧
      (∀ n, X < 3 ^ n → (op114_my34_quiet (X / 4) ↔ EvenRuns (op114_my34_word X n))) ∧
      (¬ op114_my34_quiet (X / 4) ↔ ∃ p, (X / 3 ^ (p + 1)) % 4 = 3) := by
  obtain ⟨Y, hY⟩ : ∃ Y, X = 4 * Y := ⟨X / 4, (Nat.mul_div_cancel' h4).symm⟩
  have hY4 : 4 * Y / 4 = Y := by omega
  refine ⟨⟨fun h => ⟨hQ, h⟩, fun h => h.2⟩, ?_, fun n hX => (op114_my34_bridge_B n X hX hQ h4), ?_⟩
  · constructor
    · intro ⟨_, hdiv⟩
      rw [hY, hY4] at hdiv
      exact ⟨Y, hdiv, (op114_my34_quiet_four_mul_iff Y hdiv).mp (hY ▸ hQ), hY⟩
    · intro ⟨Y', hQY', hno11, hY'⟩
      have hq4 : op114_my34_quiet (4 * Y') := (op114_my34_quiet_four_mul_iff Y' hQY').mpr hno11
      rw [← hY'] at hq4
      refine ⟨hq4, ?_⟩
      rw [hY', Nat.mul_div_cancel_left Y' (by decide : 0 < 4)]
      exact hQY'
  · constructor
    · intro h
      -- the quotient has a digit 2; the division cell says its state is 3
      have h' : ¬ (∀ p, gstDigit (X / 4) p ≠ 2) := h
      have hex : ∃ p, gstDigit (X / 4) p = 2 :=
        Classical.byContradiction fun hc => h' fun p hp => hc ⟨p, hp⟩
      obtain ⟨p, hp⟩ := hex
      exact ⟨p, (op114_my34_state_three_iff X hQ p).mp hp⟩
    · intro ⟨p, hp⟩
      intro hdiv
      exact hdiv p ((op114_my34_state_three_iff X hQ p).mpr hp)

/-! ### The powers of four: two consecutive, never three -/

/-- **TWO CONSECUTIVE QUIET POWERS OF FOUR ARE EXACTLY THE QUIET POWERS WITHOUT THE FACTOR `11`.**  For every `K`:
`4^K` and `4^(K+1)` are both quiet iff `4^K` is quiet and its word has no factor `11` (so that `X / 4` is quiet for the
quiet fourfold `X = 4^(K+1)` exactly in this case — the closure class of AS:49 on the powers). -/
-- LABEL: NEW (`op114_my34_quiet_four_mul_iff` on `4 ^ (K + 1) = 4 * 4 ^ K`)
theorem op114_my34_consecutive_powers (K : Nat) :
    (op114_my34_quiet (4 ^ K) ∧ op114_my34_quiet (4 ^ (K + 1))) ↔
      (op114_my34_quiet (4 ^ K) ∧ op114_my34_no11 (4 ^ K)) := by
  have hpow : 4 ^ (K + 1) = 4 * 4 ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  exact ⟨fun h => ⟨h.1, (op114_my34_quiet_four_mul_iff _ h.1).mp h.2⟩,
    fun h => ⟨h.1, (op114_my34_quiet_four_mul_iff _ h.1).mpr h.2⟩⟩

/-- **NO THREE CONSECUTIVE QUIET POWERS OF FOUR.**  For every `K` the three numbers `4^K`, `4^(K+1)`, `4^(K+2)`
are never all quiet: a quiet `Y` with `16 * Y` quiet is `0` (lean-tree T8, `op114_my34_quiet_sixteenth`) and `4^K > 0`. -/
-- LABEL: NEW (lean-tree T8 `op114_my34_quiet_sixteenth` on the powers of four)
theorem op114_my34_no_three_consecutive_powers (K : Nat) :
    ¬ (op114_my34_quiet (4 ^ K) ∧ op114_my34_quiet (4 ^ (K + 1)) ∧ op114_my34_quiet (4 ^ (K + 2))) := by
  intro h
  have hp : 16 * 4 ^ K = 4 ^ (K + 2) := by
    calc 16 * 4 ^ K = 4 ^ 2 * 4 ^ K := by rfl
      _ = 4 ^ (2 + K) := (Nat.pow_add 4 2 K).symm
      _ = 4 ^ (K + 2) := by rw [Nat.add_comm]
  have hY := op114_my34_quiet_sixteenth (4 ^ K) h.1 (by rw [hp]; exact h.2.2)
  have hpos : 0 < 4 ^ K := Nat.pow_pos (by decide)
  rw [hY] at hpos
  omega

/-- **A QUIET POWER OF FOUR HAS A DIGIT 2 TWO EXPONENTS BELOW.**  For every `K`: if `4^(K+2)` is quiet then `4^K`
is not quiet (`4^(K+2) = 16 * 4^K` and a quiet number with a quiet sixteenfold is `0`).  So the quotient by `16` of a
quiet power of four (exponent at least 2) is never quiet: the obstruction of AS:49 (`256 / 4 = 64`) is the instance
`K = 2` read one level deeper (`256 / 16 = 16 = 121_3`). -/
-- LABEL: NEW (lean-tree T8 on the powers of four: the exact limit of the backward descent by two)
theorem op114_my34_two_below_not_quiet (K : Nat) (h : op114_my34_quiet (4 ^ (K + 2))) :
    ¬ op114_my34_quiet (4 ^ K) := by
  intro hK
  have hp : 16 * 4 ^ K = 4 ^ (K + 2) := by
    calc 16 * 4 ^ K = 4 ^ 2 * 4 ^ K := by rfl
      _ = 4 ^ (2 + K) := (Nat.pow_add 4 2 K).symm
      _ = 4 ^ (K + 2) := by rw [Nat.add_comm]
  have hY := op114_my34_quiet_sixteenth (4 ^ K) hK (by rw [hp]; exact h)
  have hpos : 0 < 4 ^ K := Nat.pow_pos (by decide)
  rw [hY] at hpos
  omega

/-- **THE DESCENT FROM A QUIET POWER TO THE NEXT LOWER ONE IS EXACTLY BRIDGE B.**  If `4^(K+1)` is quiet, then
`4^K` is quiet iff the word of `4^(K+1)` has even runs (`4^(K+1) = 4 * 4^K`, `4^K = 4^(K+1) / 4`). -/
-- LABEL: NEW (Paid bridge B on the powers of four)
theorem op114_my34_power_descent (K : Nat) (h : op114_my34_quiet (4 ^ (K + 1))) (n : Nat)
    (hn : 4 ^ (K + 1) < 3 ^ n) :
    op114_my34_quiet (4 ^ K) ↔ EvenRuns (op114_my34_word (4 ^ (K + 1)) n) := by
  have hpow : 4 ^ (K + 1) = 4 * 4 ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
  have h4 : 4 ∣ 4 ^ (K + 1) := ⟨4 ^ K, hpow⟩
  have hdiv : 4 ^ (K + 1) / 4 = 4 ^ K := by
    rw [hpow, Nat.mul_div_cancel_left (4 ^ K) (by decide : 0 < 4)]
  rw [← hdiv]
  exact op114_my34_bridge_B n (4 ^ (K + 1)) hn h h4

/-- **THE DESCENT STOPS AFTER ONE STEP.**  If `K ≥ 1`, `4^(K+1)` and `4^K` are quiet, then `4^(K-1)` is not quiet:
three consecutive quiet powers of four do not exist. -/
-- LABEL: NEW (`op114_my34_two_below_not_quiet` one level up)
theorem op114_my34_power_descent_stops (K : Nat) (hK : 1 ≤ K) (h : op114_my34_quiet (4 ^ (K + 1))) :
    ¬ op114_my34_quiet (4 ^ (K - 1)) := by
  have h2 : op114_my34_quiet (4 ^ ((K - 1) + 2)) := by
    rw [show (K - 1) + 2 = K + 1 by omega]
    exact h
  exact op114_my34_two_below_not_quiet (K - 1) h2

/-! ### The limit of the bridge-B descent on the genuine lift (move 34, corrected statement) -/

/-- **ONE DIVISION STEP OF A QUIET POWER OF FOUR IS EXACTLY BRIDGE B.**  For a quiet `4 ^ (j + 1) = 4 * 4 ^ j`:
`4 ^ j` is quiet iff the word of `4 ^ (j + 1)` has even runs. -/
-- LABEL: NEW (Paid bridge B on `4 ^ (j + 1) = 4 * 4 ^ j`, length-free form)
theorem op114_my34_descent_step (j : Nat) (h : op114_my34_quiet (4 ^ (j + 1))) :
    op114_my34_quiet (4 ^ j) ↔ ∀ n, 4 ^ (j + 1) < 3 ^ n → EvenRuns (op114_my34_word (4 ^ (j + 1)) n) := by
  have hpow : 4 ^ (j + 1) = 4 * 4 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have h4 : 4 ∣ 4 ^ (j + 1) := ⟨4 ^ j, hpow⟩
  have hdiv : 4 ^ (j + 1) / 4 = 4 ^ j := by
    rw [hpow, Nat.mul_div_cancel_left (4 ^ j) (by decide : 0 < 4)]
  rw [← hdiv]
  exact op114_my34_bridge_B_runs (4 ^ (j + 1)) h h4

/-- **THE LIMIT OF THE BRIDGE-B DESCENT ON THE GENUINE LIFT.**  The genuine step `Y (m + 1) → Y m` is a division
of the powers by `4^3`: `Y (m + 1 ↔ 4 ^ (3m + 4)` and `Y m ↔ 4 ^ (3m + 1)`.  If `Y (m + 1)` is quiet then
(1) `4 ^ (3m + 3)` is quiet iff the word of `4 ^ (3m + 4)` has even runs (bridge B, one step);
(2) `4 ^ (3m + 2)` — two divisions below — is NEVER quiet (a quiet number with a quiet sixteenfold is `0`);
(3) so if `4 ^ (3m + 3)` is quiet its word has an odd maximal run: the chain of quiet quotients stops after one
step, and `Y m` (three divisions below) can be reached, if at all, only through a non-quiet intermediate
`4 ^ (3m + 2)`.  Together with `op114_my34_backward_iff_target` this is the exact status of HH:21's implication. -/
-- LABEL: NEW (S5 chart `op114_my34_dust_quiet_iff` + PF bridge B `op114_my34_descent_step` + lean-tree T8 `op114_my34_two_below_not_quiet`)
theorem op114_my34_descent_limit (m : Nat) (h : op114_my34_quiet (op114_my34_Y (m + 1))) :
    (op114_my34_quiet (4 ^ (3 * m + 3)) ↔
      ∀ n, 4 ^ (3 * m + 4) < 3 ^ n → EvenRuns (op114_my34_word (4 ^ (3 * m + 4)) n)) ∧
      ¬ op114_my34_quiet (4 ^ (3 * m + 2)) ∧
      (op114_my34_quiet (4 ^ (3 * m + 3)) →
        ¬ ∀ n, 4 ^ (3 * m + 3) < 3 ^ n → EvenRuns (op114_my34_word (4 ^ (3 * m + 3)) n)) := by
  have he : 1 + 3 * (m + 1) = 3 * m + 4 := by omega
  have hq4 : op114_my34_quiet (4 ^ (3 * m + 4)) := by
    have hq := (op114_my34_dust_quiet_iff (m + 1)).mpr h
    rw [he] at hq
    exact hq
  have he2 : 3 * m + 4 = 3 * m + 3 + 1 := by omega
  have hq3 : op114_my34_quiet (4 ^ (3 * m + 3 + 1)) := by rw [← he2]; exact hq4
  have step := op114_my34_descent_step (3 * m + 3) hq3
  rw [← he2] at step
  refine ⟨step, ?_, ?_⟩
  · have hq2 : op114_my34_quiet (4 ^ ((3 * m + 2) + 2)) := by
      have h' : (3 * m + 2) + 2 = 3 * m + 4 := by omega
      rw [h']
      exact hq4
    exact op114_my34_two_below_not_quiet (3 * m + 2) hq2
  · intro hq3' hruns
    have he4 : 3 * m + 2 + 1 = 3 * m + 3 := by omega
    have hq3'' : op114_my34_quiet (4 ^ (3 * m + 2 + 1)) := by
      rw [he4]
      exact hq3'
    have hruns' : ∀ n, 4 ^ (3 * m + 2 + 1) < 3 ^ n →
        EvenRuns (op114_my34_word (4 ^ (3 * m + 2 + 1)) n) := by
      rw [he4]
      exact hruns
    have hq2 : op114_my34_quiet (4 ^ (3 * m + 2)) :=
      (op114_my34_descent_step (3 * m + 2) hq3'').mpr hruns'
    have hq4' : op114_my34_quiet (4 ^ ((3 * m + 2) + 2)) := by
      have h' : (3 * m + 2) + 2 = 3 * m + 4 := by omega
      rw [h']
      exact hq4
    exact op114_my34_two_below_not_quiet (3 * m + 2) hq4' hq2

#print axioms op114_my34_one_le_three_pow
#print axioms op114_my34_digit_lt
#print axioms op114_my34_digit_zero
#print axioms op114_my34_digit_succ
#print axioms op114_my34_digit_div_three
#print axioms op114_my34_digits_zero
#print axioms op114_my34_digits_ge
#print axioms op114_my34_digits_ge_quiet
#print axioms op114_my34_lt_three_pow_self
#print axioms op114_my34_quiet_iff_zero_div
#print axioms op114_my34_quiet_zero
#print axioms op114_my34_digit_zero_add_three_mul
#print axioms op114_my34_div_add_three_mul
#print axioms op114_my34_quiet_add_three_mul
#print axioms op114_my34_quiet_three_mul
#print axioms op114_my34_quiet_three_mul_iff
#print axioms op114_my34_quiet_one_add_nine_mul
#print axioms op114_my34_quiet_one_add_nine_mul_iff
#print axioms op114_my34_quiet_of_digits
#print axioms op114_my34_quiet_iff_noTernaryTwo
#print axioms op114_my34_digit3_eq_gstDigit
#print axioms op114_my34_carry4_quiet_band
#print axioms op114_my34_carry4_quiet_succ
#print axioms op114_my34_digits_four_mul_quiet_all
#print axioms op114_my34_digit_four_mul_eq_two
#print axioms op114_my34_digit_zero_four_mul_ne_two
#print axioms op114_my34_quiet_four_mul_iff
#print axioms op114_my34_four_mul_div_three_quiet
#print axioms op114_my34_div_three_fortyeight
#print axioms op114_my34_sixteenth_core
#print axioms op114_my34_quiet_sixteenth_mul
#print axioms op114_my34_quiet_sixteenth
#print axioms op114_my34_word_succ
#print axioms op114_my34_word_succ_succ
#print axioms op114_my34_even_runs_nil
#print axioms op114_my34_even_runs_cons_zero
#print axioms op114_my34_even_runs_cons_one_one
#print axioms op114_my34_not_even_runs_singleton_one
#print axioms op114_my34_not_even_runs_cons_two
#print axioms op114_my34_not_even_runs_cons_one_ne
#print axioms op114_my34_even_runs_four_mul_aux
#print axioms op114_my34_even_runs_four_mul
#print axioms op114_my34_even_runs_four_mul_quiet_aux
#print axioms op114_my34_even_runs_four_mul_quiet
#print axioms op114_my34_bridge_B
#print axioms op114_my34_lt_three_pow_succ
#print axioms op114_my34_bridge_B_runs
#print axioms op114_my34_even_runs_cons_le_one
#print axioms op114_my34_even_runs_digits_le_one_aux
#print axioms op114_my34_even_runs_digits_le_one
#print axioms op114_my34_even_runs_quiet
#print axioms op114_my34_even_runs_iff_quiet_four_mul
#print axioms op114_my34_literal_reading_false
#print axioms op114_my34_div_succ
#print axioms op114_my34_division_cell
#print axioms op114_my34_remainder_eq_carry4
#print axioms op114_my34_division_transitions
#print axioms op114_my34_state_three_iff
#print axioms op114_my34_bridge_B_automaton
#print axioms op114_my34_state_64_iff
#print axioms op114_my34_division64_criterion
#print axioms op114_my34_dust_chart
#print axioms op114_my34_dust_row_shift
#print axioms op114_my34_digits_low_four_add_nine
#print axioms op114_my34_quiet_add_four_nine
#print axioms op114_my34_dust_quiet_iff
#print axioms op114_my34_genuine_eq_power
#print axioms op114_my34_genuine_unique
#print axioms op114_my34_pi_map
#print axioms op114_my34_pi_predecessor
#print axioms op114_my34_counterexample_numerals
#print axioms op114_my34_counterexample_not_multiple_of_28
#print axioms op114_my34_counterexample_not_a_power
#print axioms op114_my34_counterexample_not_genuine
#print axioms op114_my34_counterexample_roof
#print axioms op114_my34_relaxed_lift_counterexample
#print axioms op114_my34_relaxed_backward_false
#print axioms op114_my34_counterexample_states
#print axioms op114_my34_Y_two_eq
#print axioms op114_my34_not_quiet_Y_two
#print axioms op114_my34_Y_zero_one_eq
#print axioms op114_my34_quiet_Y_zero_one
#print axioms op114_my34_backward_iff_target
#print axioms op114_my34_backward_iff_target_noTernaryTwo
#print axioms op114_my34_sixty_four_digits
#print axioms op114_my34_quotient_obstruction
#print axioms op114_my34_word_256
#print axioms op114_my34_obstruction_by_runs
#print axioms op114_my34_obstruction_from_bridge_B
#print axioms op114_my34_obstruction_bridge_B_noTernaryTwo
#print axioms op114_my34_quotient_closure_class
#print axioms op114_my34_consecutive_powers
#print axioms op114_my34_no_three_consecutive_powers
#print axioms op114_my34_two_below_not_quiet
#print axioms op114_my34_power_descent
#print axioms op114_my34_power_descent_stops
#print axioms op114_my34_descent_step
#print axioms op114_my34_descent_limit
