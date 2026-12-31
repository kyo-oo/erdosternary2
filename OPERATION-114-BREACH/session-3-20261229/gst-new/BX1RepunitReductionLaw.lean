-- Operation 114, seat BX1 (wave 19, session 3): THE REPUNIT REDUCTION — the target on the classes `K ≡ 0, 1 (mod 3)`
-- is EXACTLY two statements about the single 3-adic isometric family `Z_m = 7 * H_m = (64^m - 1) / 9`, and the two
-- survivor trees of that family, exactly.  Repository mathematics only (GST framework): the Worldtrace tail of
-- S5WorldtraceTailLaw (`op114_s5_wtTail`, `op114_s5_wtTail_eq`), the sheet-zero rows of MY10WorldProjectionLaw, the Π
-- coordinate and the digit lemmas of MY34BackwardQuietLaw, the sheet-zero odometer / survivor count / two-sided no-11
-- law of SZ2QuietPassLaw (and its restatements `op114_sz2_geom_apply`, `op114_sz2_coeff_mod` of MY49's scaled LTE
-- identity), the 3-adic valuation `op114_my11_v3` of MY11CardinalChainLaw, the target `sz1Target` of
-- SZ1ResidualFaceLaw, and the monolith's `hasTernaryTwo` lemmas (`hasTernaryTwo_of_digit`, `has_two_imp_not_no_two`,
-- `no_two_false_digit_witness`, `even_case_a_mod3_2`).
-- Every theorem is preceded by a `-- LABEL:` line: RESTATEMENT of a repository theorem, or NEW (what it combines).
-- Tactics: exact, apply, refine, obtain/rcases, induction, rw, simp only (core lemmas), omega, decide on closed
-- numerals.  No sorry / admit / axiom / native_decide / set_option.  No Mathlib lemma is used.
-- CONTENTS:
--   §0 the repunit state `Z_m` (recursion), the closed form `Z_m = 7 * H_m`, `9 * Z_m + 1 = 64 ^ m`
--   §1 THE TWO DISPLAYS `4 ^ (3m) = 1 + 9 * Z_m`, `4 ^ (3m + 1) = 4 + 36 * Z_m`; THE ROW IDENTIFICATIONS;
--      the `hasTernaryTwo` and `op114_my34_quiet` forms of quietness transfer
--   §2 THE MASTER REDUCTION `op114_bx1_target_iff_A_and_B` (target ⟺ (A) ∧ (B)) and `op114_bx1_master`
--      (`sz1Target` ⟺ (A) ∧ (B))
--   §3 the geometric law `Z_(a + b) = 64 ^ a * Z_b + Z_a`, the lift `Z_(t * 3 ^ r) = 3 ^ r * c_t`, `c_t ≡ t [MOD 3]`,
--      THE ODOMETER LAW of `Z`, the lift-digits law, THE (A)-TREE COUNT `2 ^ r`, the two-lifts law
--   §4 THE ISOMETRY: `3 ^ L ∣ Z_t ↔ 3 ^ L ∣ t`, `Z_m % 3 ^ L = Z_n % 3 ^ L ↔ m % 3 ^ L = n % 3 ^ L`,
--      `v3 (Z_m - Z_n) = v3 (m - n)`, `v3 (Z_t) = v3 (t)` (MY11 style)
--   §5 THE TWO SURVIVOR TREES: the (B)-tree count (RESTATEMENT of SZ2 through `Y_m = 4 * Z_m`), the two-sided
--      characterization of the intersection (quiet ∧ no-11), the kernel witnesses that neither tree contains the other
-- THE TARGET (every `4^K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE: §2 is an equivalence, and §5 states
-- exactly why the two trees do not collapse into one.
-- Harness: operation-114/wave-19/BX1 (byte-exact definitions + verbatim ingredient statements; core Lean 4.33).
import ErdosTernary2
import PFDivisionFCarryGeometryLaw
import S5WorldtraceTailLaw
import MY10WorldProjectionLaw
import MY11CardinalChainLaw
import MY34BackwardQuietLaw
import SZ1ResidualFaceLaw
import SZ2QuietPassLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)

/-! ## 0. The repunit state `Z_m` -/

/-- **THE REPUNIT STATE**, by its recursion: `Z_0 = 0`, `Z_(m+1) = 64 * Z_m + 7` (a base-64 repunit times 7). -/
def op114_bx1_Z : Nat → Nat
  | 0 => 0
  | m + 1 => 64 * op114_bx1_Z m + 7

-- LABEL: NEW (definitional)
theorem op114_bx1_Z_zero : op114_bx1_Z 0 = 0 := rfl

-- LABEL: NEW (definitional)
theorem op114_bx1_Z_succ (m : Nat) : op114_bx1_Z (m + 1) = 64 * op114_bx1_Z m + 7 := rfl

/-- The base-64 repunit recurrence for the Worldtrace tail, `H_(m+1) = 64 * H_m + 1`, derived from S5
`op114_s5_wtTail_eq` (the method of MY34 `op114_my34_pi_map`).
LABEL: RESTATEMENT of SZ2 `op114_sz2_tail_rec` (L805), from S5. -/
-- LABEL: RESTATEMENT of SZ2 `op114_sz2_tail_rec` (L805), from S5 `op114_s5_wtTail_eq`
theorem op114_bx1_tail_rec (m : Nat) : op114_s5_wtTail (m + 1) = 64 * op114_s5_wtTail m + 1 := by
  have h1 := op114_s5_wtTail_eq (m + 1)
  have h0 := op114_s5_wtTail_eq m
  have hpow : (64 : Nat) ^ (m + 1) = 64 * 64 ^ m := by rw [Nat.pow_succ]; omega
  rw [hpow] at h1
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 63) ?_
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
  omega

/-- **THE CLOSED FORM.**  `Z_m = 7 * H_m` with `H_m = (64 ^ m - 1) / 63` the Worldtrace tail (the base-64 repunit).
LABEL: NEW (the recursion + the tail recurrence). -/
-- LABEL: NEW (op114_bx1_Z_succ + op114_bx1_tail_rec)
theorem op114_bx1_Z_closed_form (m : Nat) : op114_bx1_Z m = 7 * op114_s5_wtTail m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [op114_bx1_Z_succ, ih, op114_bx1_tail_rec m]
      omega

/-- The closed form against the power: `9 * Z_m + 1 = 64 ^ m`, i.e. `Z_m = (64 ^ m - 1) / 9`.
LABEL: NEW (the closed form + S5 `op114_s5_wtTail_eq`). -/
-- LABEL: NEW (op114_bx1_Z_closed_form + op114_s5_wtTail_eq)
theorem op114_bx1_Z_pow (m : Nat) : 9 * op114_bx1_Z m + 1 = 64 ^ m := by
  rw [op114_bx1_Z_closed_form m, op114_s5_wtTail_eq m]
  omega

/-- `4 ^ (3 * m) = 64 ^ m` (definitional: `64 = 4 ^ 3`).
LABEL: NEW (core `Nat.pow_mul`). -/
-- LABEL: NEW (core Nat.pow_mul)
theorem op114_bx1_pow_three_mul (m : Nat) : 4 ^ (3 * m) = 64 ^ m :=
  (Nat.pow_mul 4 3 m).trans rfl

/-! ## 1. The two displays and the row identifications -/

/-- Rows of `1 + 9 * Y`: rows `0, 1` are `1, 0` (the `1_3` of `1`), and row `q + 2` is row `q` of `Y`.
LABEL: NEW (core arithmetic + MY34 `op114_my34_digit_succ`; the `1 + 9 * Y` analogue of MY34
`op114_my34_digits_low_four_add_nine`). -/
-- LABEL: NEW (core arithmetic + MY34 op114_my34_digit_succ)
theorem op114_bx1_rows_one_add_nine (Y : Nat) :
    digit3 (1 + 9 * Y) 0 = 1 ∧ digit3 (1 + 9 * Y) 1 = 0 ∧
      ∀ q, digit3 (1 + 9 * Y) (q + 2) = digit3 Y q := by
  have h1 : (1 + 9 * Y) / 3 = 3 * Y := by omega
  have h2 : 3 * Y / 3 = Y := by omega
  refine ⟨?_, ?_, fun q => ?_⟩
  · show (1 + 9 * Y) / 3 ^ 0 % 3 = 1
    rw [Nat.pow_zero, Nat.div_one]
    omega
  · show (1 + 9 * Y) / 3 ^ 1 % 3 = 0
    rw [show (3 : Nat) ^ 1 = 3 from rfl, h1]
    omega
  · show gstDigit (1 + 9 * Y) (q + 2) = gstDigit Y q
    have hq2 : q + 2 = (q + 1) + 1 := rfl
    rw [hq2, op114_my34_digit_succ (q + 1) (1 + 9 * Y), h1, op114_my34_digit_succ q (3 * Y), h2]

/-- Rows of `4 + 9 * Y`: rows `0, 1` are `1, 1` (the `11_3` of `4`), and row `q + 2` is row `q` of `Y`.
LABEL: RESTATEMENT of MY34 `op114_my34_digits_low_four_add_nine` (L963) with the row shift. -/
-- LABEL: RESTATEMENT of MY34 `op114_my34_digits_low_four_add_nine` (L963), with the row shift
theorem op114_bx1_rows_four_add_nine (Y : Nat) :
    digit3 (4 + 9 * Y) 0 = 1 ∧ digit3 (4 + 9 * Y) 1 = 1 ∧
      ∀ q, digit3 (4 + 9 * Y) (q + 2) = digit3 Y q := by
  have h1 : (4 + 9 * Y) / 3 = 1 + 3 * Y := by omega
  have h2 : (1 + 3 * Y) / 3 = Y := by omega
  refine ⟨?_, ?_, fun q => ?_⟩
  · show (4 + 9 * Y) / 3 ^ 0 % 3 = 1
    rw [Nat.pow_zero, Nat.div_one]
    omega
  · show (4 + 9 * Y) / 3 ^ 1 % 3 = 1
    rw [show (3 : Nat) ^ 1 = 3 from rfl, h1]
    omega
  · show gstDigit (4 + 9 * Y) (q + 2) = gstDigit Y q
    have hq2 : q + 2 = (q + 1) + 1 := rfl
    rw [hq2, op114_my34_digit_succ (q + 1) (4 + 9 * Y), h1, op114_my34_digit_succ q (1 + 3 * Y), h2]

/-- **THE FIRST DISPLAY.**  `4 ^ (3m) = 1 + 9 * Z_m`.
LABEL: NEW (`9 * Z_m + 1 = 64 ^ m` × `4 ^ (3m) = 64 ^ m`). -/
-- LABEL: NEW (op114_bx1_Z_pow + op114_bx1_pow_three_mul)
theorem op114_bx1_display_zero (m : Nat) : 4 ^ (3 * m) = 1 + 9 * op114_bx1_Z m := by
  have h := op114_bx1_Z_pow m
  rw [op114_bx1_pow_three_mul m]
  omega

/-- **THE SECOND DISPLAY**, in the chart form `4 + 9 * (4 * Z_m)`.
LABEL: RESTATEMENT of MY34 `op114_my34_dust_chart` (L947) in the coordinate `Y_m = 4 * Z_m`. -/
-- LABEL: RESTATEMENT of MY34 `op114_my34_dust_chart` (L947) in the coordinate `Y_m = 4 * Z_m`
theorem op114_bx1_display_one (m : Nat) : 4 ^ (3 * m + 1) = 4 + 9 * (4 * op114_bx1_Z m) := by
  have h0 := op114_bx1_display_zero m
  have hpow : 4 ^ (3 * m + 1) = 4 ^ (3 * m) * 4 := Nat.pow_succ 4 (3 * m)
  rw [hpow, h0]
  omega

/-- **THE SECOND DISPLAY**, Command's form: `4 ^ (3m + 1) = 4 + 36 * Z_m`.
LABEL: NEW (the chart form above, rearranged). -/
-- LABEL: NEW (op114_bx1_display_one rearranged)
theorem op114_bx1_display_one' (m : Nat) : 4 ^ (3 * m + 1) = 4 + 36 * op114_bx1_Z m := by
  rw [op114_bx1_display_one m]
  omega

/-- The Π coordinate of MY34 is the quadruple of the repunit state: `Y_m = 28 * H_m = 4 * Z_m`.
LABEL: NEW (the closed form). -/
-- LABEL: NEW (op114_bx1_Z_closed_form)
theorem op114_bx1_Y_eq (m : Nat) : op114_my34_Y m = 4 * op114_bx1_Z m := by
  unfold op114_my34_Y
  rw [op114_bx1_Z_closed_form m]
  omega

/-- **THE ROW IDENTIFICATION FOR `K ≡ 0 (mod 3)`.**  Rows `0, 1` of `4 ^ (3m)` are `1, 0`; row `q + 2` is row `q`
of `Z_m`.  So rows `≥ 2` of `4 ^ (3m)` ARE the rows of `Z_m`.
LABEL: NEW (the first display × the rows of `1 + 9 * Y`). -/
-- LABEL: NEW (op114_bx1_display_zero + op114_bx1_rows_one_add_nine)
theorem op114_bx1_rows_zero (m : Nat) :
    digit3 (4 ^ (3 * m)) 0 = 1 ∧ digit3 (4 ^ (3 * m)) 1 = 0 ∧
      ∀ q, digit3 (4 ^ (3 * m)) (q + 2) = digit3 (op114_bx1_Z m) q := by
  rw [op114_bx1_display_zero m]
  exact op114_bx1_rows_one_add_nine (op114_bx1_Z m)

/-- **THE ROW IDENTIFICATION FOR `K ≡ 1 (mod 3)`.**  Rows `0, 1` of `4 ^ (3m + 1)` are `1, 1`; row `q + 2` is row `q`
of `4 * Z_m`.  So rows `≥ 2` of `4 ^ (3m + 1)` ARE the rows of `4 * Z_m`.
LABEL: RESTATEMENT of MY10 `op114_my10_sheet_zero_rows` (L425) / MY34 `op114_my34_dust_row_shift` (L957),
through `Y_m = 4 * Z_m`. -/
-- LABEL: RESTATEMENT of MY10 `op114_my10_sheet_zero_rows` (L425) through `Y_m = 4 * Z_m`
theorem op114_bx1_rows_one (m : Nat) :
    digit3 (4 ^ (3 * m + 1)) 0 = 1 ∧ digit3 (4 ^ (3 * m + 1)) 1 = 1 ∧
      ∀ q, digit3 (4 ^ (3 * m + 1)) (q + 2) = digit3 (4 * op114_bx1_Z m) q := by
  rw [op114_bx1_display_one m]
  exact op114_bx1_rows_four_add_nine (4 * op114_bx1_Z m)

/-- A digit two is a `hasTernaryTwo` (the monolith's lemma on `digit3`).
LABEL: RESTATEMENT of the monolith `hasTernaryTwo_of_digit` (L3414). -/
-- LABEL: RESTATEMENT of ErdosTernary2.lean `hasTernaryTwo_of_digit` (L3414)
theorem op114_bx1_has_two_of_digit (x : Nat) (q : Nat) (h : digit3 x q = 2) : hasTernaryTwo x = true :=
  hasTernaryTwo_of_digit x q h

/-- Every `hasTernaryTwo` number has a digit two.
LABEL: RESTATEMENT of the monolith `has_two_imp_not_no_two` (L661) × `no_two_false_digit_witness` (L18354). -/
-- LABEL: RESTATEMENT of ErdosTernary2.lean `has_two_imp_not_no_two` (L661) × `no_two_false_digit_witness` (L18354)
theorem op114_bx1_digit_of_has_two (x : Nat) (h : hasTernaryTwo x = true) : ∃ q, digit3 x q = 2 :=
  no_two_false_digit_witness x (has_two_imp_not_no_two x h)

/-- **QUIETNESS IS CARRIED BY ROWS `≥ 2`.**  If row `q + 2` of `x` is row `q` of `y` and rows `0, 1` of `x` are not
two, then `x` has a digit two iff `y` has one (`hasTernaryTwo` form).
LABEL: NEW (the monolith's two hasTernaryTwo lemmas). -/
-- LABEL: NEW (hasTernaryTwo_of_digit + no_two_false_digit_witness)
theorem op114_bx1_has_two_of_rows {x y : Nat} (rows : ∀ q, digit3 x (q + 2) = digit3 y q)
    (h0 : digit3 x 0 ≠ 2) (h1 : digit3 x 1 ≠ 2) : hasTernaryTwo x = true ↔ hasTernaryTwo y = true := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := op114_bx1_digit_of_has_two x h
    rcases Nat.lt_or_ge q 2 with hq2 | hq2
    · rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · exact absurd hq h0
      · exact absurd hq h1
    · have hq' : q = (q - 2) + 2 := by omega
      rw [hq'] at hq
      exact op114_bx1_has_two_of_digit y (q - 2) (by rw [← rows (q - 2)]; exact hq)
  · intro h
    obtain ⟨q, hq⟩ := op114_bx1_digit_of_has_two y h
    exact op114_bx1_has_two_of_digit x (q + 2) (by rw [rows q]; exact hq)

/-- The same in the quiet predicate of MY34 (`op114_my34_quiet`).
LABEL: NEW (definitional). -/
-- LABEL: NEW (definitional)
theorem op114_bx1_quiet_of_rows {x y : Nat} (rows : ∀ q, digit3 x (q + 2) = digit3 y q)
    (h0 : digit3 x 0 ≠ 2) (h1 : digit3 x 1 ≠ 2) : op114_my34_quiet x ↔ op114_my34_quiet y := by
  constructor
  · intro h q
    show digit3 y q ≠ 2
    rw [← rows q]
    exact h (q + 2)
  · intro h q
    show digit3 x q ≠ 2
    rcases Nat.lt_or_ge q 2 with hq | hq
    · rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · exact h0
      · exact h1
    · have hq' : q = (q - 2) + 2 := by omega
      rw [hq', rows (q - 2)]
      exact h (q - 2)

/-- `4 ^ (3m)` has a digit two iff `Z_m` has one.
LABEL: NEW (the row identification for `K ≡ 0`). -/
-- LABEL: NEW (op114_bx1_rows_zero + op114_bx1_has_two_of_rows)
theorem op114_bx1_has_two_zero_iff (m : Nat) :
    hasTernaryTwo (4 ^ (3 * m)) = true ↔ hasTernaryTwo (op114_bx1_Z m) = true := by
  have h := op114_bx1_rows_zero m
  exact op114_bx1_has_two_of_rows h.2.2 (by rw [h.1]; decide) (by rw [h.2.1]; decide)

/-- `4 ^ (3m + 1)` has a digit two iff `4 * Z_m` has one.
LABEL: RESTATEMENT of MY34 `op114_my34_dust_quiet_iff` (L996) in `hasTernaryTwo`, through `Y_m = 4 * Z_m`. -/
-- LABEL: RESTATEMENT of MY34 `op114_my34_dust_quiet_iff` (L996) in hasTernaryTwo, through `Y_m = 4 * Z_m`
theorem op114_bx1_has_two_one_iff (m : Nat) :
    hasTernaryTwo (4 ^ (3 * m + 1)) = true ↔ hasTernaryTwo (4 * op114_bx1_Z m) = true := by
  have h := op114_bx1_rows_one m
  exact op114_bx1_has_two_of_rows h.2.2 (by rw [h.1]; decide) (by rw [h.2.1]; decide)

/-- `4 ^ (3m)` is quiet iff `Z_m` is quiet (MY34's quiet predicate).
LABEL: RESTATEMENT of MY34 `op114_my34_quiet_one_add_nine_mul_iff` (L167) through the first display. -/
-- LABEL: RESTATEMENT of MY34 `op114_my34_quiet_one_add_nine_mul_iff` (L167) through the first display
theorem op114_bx1_quiet_zero_iff (m : Nat) :
    op114_my34_quiet (4 ^ (3 * m)) ↔ op114_my34_quiet (op114_bx1_Z m) := by
  have h := op114_bx1_rows_zero m
  exact op114_bx1_quiet_of_rows h.2.2 (by rw [h.1]; decide) (by rw [h.2.1]; decide)

/-- `4 ^ (3m + 1)` is quiet iff `4 * Z_m` is quiet.
LABEL: RESTATEMENT of MY34 `op114_my34_dust_quiet_iff` (L996) through `Y_m = 4 * Z_m`. -/
-- LABEL: RESTATEMENT of MY34 `op114_my34_dust_quiet_iff` (L996) through `Y_m = 4 * Z_m`
theorem op114_bx1_quiet_one_iff (m : Nat) :
    op114_my34_quiet (4 ^ (3 * m + 1)) ↔ op114_my34_quiet (4 * op114_bx1_Z m) := by
  have h := op114_bx1_rows_one m
  exact op114_bx1_quiet_of_rows h.2.2 (by rw [h.1]; decide) (by rw [h.2.1]; decide)

/-! ## 2. The master reduction -/

/-- The target in the monolith's `hasTernaryTwo`: every `4 ^ K` with `K ≥ 5` has a ternary digit two. -/
def op114_bx1_target : Prop := ∀ K : Nat, 5 ≤ K → hasTernaryTwo (4 ^ K) = true

/-- **(A)** — the classes `K ≡ 0 (mod 3)`: every `Z_m` with `m ≥ 1` has a ternary digit two. -/
def op114_bx1_A : Prop := ∀ m : Nat, 1 ≤ m → hasTernaryTwo (op114_bx1_Z m) = true

/-- **(B)** — the classes `K ≡ 1 (mod 3)`: every `4 * Z_m` with `m ≥ 2` has a ternary digit two. -/
def op114_bx1_B : Prop := ∀ m : Nat, 2 ≤ m → hasTernaryTwo (4 * op114_bx1_Z m) = true

/-- The target in the form of SZ1 (`∃ p ≥ 1` with a digit two) is the `hasTernaryTwo` form: row `0` of a power of
four is `1` (SZ1 `sz1_row_zero`).
LABEL: NEW bridge (SZ1 `sz1_row_zero` × the monolith's `hasTernaryTwo` lemmas). -/
-- LABEL: NEW (SZ1 sz1_row_zero × hasTernaryTwo_of_digit × no_two_false_digit_witness)
theorem op114_bx1_sz1_target_iff : sz1Target ↔ op114_bx1_target := by
  constructor
  · intro h K hK
    obtain ⟨p, _, hd⟩ := h K hK
    exact op114_bx1_has_two_of_digit _ p hd
  · intro h K hK
    obtain ⟨q, hq⟩ := op114_bx1_digit_of_has_two _ (h K hK)
    have hq1 : 1 ≤ q := by
      rcases Nat.lt_or_ge q 1 with hq0 | hq1
      · exfalso
        have hq0' : q = 0 := by omega
        subst hq0'
        rw [sz1_row_zero K] at hq
        exact absurd hq (by decide)
      · exact hq1
    exact ⟨q, hq1, hq⟩

/-- **THE MASTER REDUCTION.**  The target (every `4 ^ K`, `K ≥ 5`, has a ternary digit two) is EQUIVALENT to
(A) ∧ (B) for the single family `Z_m`.  `K ≡ 2 (mod 3)` is dead unconditionally (the monolith
`even_case_a_mod3_2`); `K = 3m` is `1 + 9 * Z_m`; `K = 3m + 1` is `4 + 9 * (4 * Z_m)`.
LABEL: NEW (the two displays × the row identifications × the monolith's dead class). -/
-- LABEL: NEW (op114_bx1_has_two_zero_iff + op114_bx1_has_two_one_iff + even_case_a_mod3_2)
theorem op114_bx1_target_iff_A_and_B : op114_bx1_target ↔ op114_bx1_A ∧ op114_bx1_B := by
  constructor
  · intro h
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · by_cases hm1 : m = 1
      · subst hm1
        exact op114_bx1_has_two_of_digit _ 1 (by decide)
      · exact (op114_bx1_has_two_zero_iff m).mp (h (3 * m) (by omega))
    · exact (op114_bx1_has_two_one_iff m).mp (h (3 * m + 1) (by omega))
  · rintro ⟨hA, hB⟩ K hK
    rcases (by omega : K % 3 = 0 ∨ K % 3 = 1 ∨ K % 3 = 2) with h0 | h1 | h2
    · obtain ⟨k, hk⟩ : ∃ k, K = 3 * k := ⟨K / 3, by have := Nat.div_add_mod K 3; omega⟩
      subst hk
      exact (op114_bx1_has_two_zero_iff k).mpr (hA k (by omega))
    · obtain ⟨k, hk⟩ : ∃ k, K = 3 * k + 1 := ⟨K / 3, by have := Nat.div_add_mod K 3; omega⟩
      subst hk
      exact (op114_bx1_has_two_one_iff k).mpr (hB k (by omega))
    · exact even_case_a_mod3_2 K h2

/-- The master reduction on the operation's target `sz1Target`.
LABEL: NEW (the two theorems above). -/
-- LABEL: NEW (op114_bx1_sz1_target_iff + op114_bx1_target_iff_A_and_B)
theorem op114_bx1_master : sz1Target ↔ op114_bx1_A ∧ op114_bx1_B :=
  op114_bx1_sz1_target_iff.trans op114_bx1_target_iff_A_and_B

/-- The exception `K = 4` is `(B)` at `m = 1`: `Z_1 = 7 = 21_3` (a digit two) while `4 * Z_1 = 28 = 1001_3` is
quiet — this is why `(B)` starts at `m = 2` and `(A)` at `m = 1`.  Closed numerals.
LABEL: NEW (kernel computation). -/
-- LABEL: NEW (kernel computation)
theorem op114_bx1_exception_four :
    hasTernaryTwo (op114_bx1_Z 1) = true ∧ op114_my34_quiet (4 * op114_bx1_Z 1) ∧ op114_bx1_Z 1 = 7 := by
  refine ⟨op114_bx1_has_two_of_digit _ 1 (by decide), ?_, by decide⟩
  have h28 : 4 * op114_bx1_Z 1 = 28 := by decide
  rw [h28]
  unfold op114_my34_quiet
  intro q
  rcases Nat.lt_or_ge q 4 with hq | hq
  · rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
    <;> decide
  · have hlt : (28 : Nat) < 3 ^ q :=
      Nat.lt_of_lt_of_le (by decide : (28 : Nat) < 3 ^ 4) (Nat.pow_le_pow_right (by decide) hq)
    show 28 / 3 ^ q % 3 ≠ 2
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
    decide


/-! ## 3. The geometric law, the odometer law of `Z`, and the (A)-tree count -/

/-- **THE GEOMETRIC LAW.**  `Z_(a + b) = 64 ^ a * Z_b + Z_a`: the family is a geometric progression.
LABEL: NEW (the recursion, by induction on `a`; the analogue of SZ2 `op114_sz2_Y_add` for `Y`). -/
-- LABEL: NEW (op114_bx1_Z_succ, by induction on a)
theorem op114_bx1_Z_add : ∀ a b, op114_bx1_Z (a + b) = 64 ^ a * op114_bx1_Z b + op114_bx1_Z a := by
  intro a
  induction a with
  | zero =>
      intro b
      rw [Nat.zero_add, Nat.pow_zero, Nat.one_mul, op114_bx1_Z_zero, Nat.add_zero]
  | succ a ih =>
      intro b
      have hcomm : a + 1 + b = a + b + 1 := by omega
      have hpow : 64 ^ (a + 1) = 64 * 64 ^ a := by rw [Nat.pow_succ]; omega
      rw [hcomm, op114_bx1_Z_succ (a + b), op114_bx1_Z_succ a, hpow, ih b, Nat.mul_add, Nat.mul_assoc]
      omega

/-- **THE LIFT OF THE FAMILY IS A POWER OF THREE TIMES A UNIT MODULO THREE.**  For `t ≥ 1`:
`Z_(t * 3 ^ r) = 3 ^ r * c_t` with `c_t = lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t` (MY49's scaled LTE quotient).
LABEL: NEW (the closed form × SZ2 `op114_sz2_geom_apply`, MY49's scaled LTE identity for the base 64, cancelling 63). -/
-- LABEL: NEW (op114_bx1_Z_closed_form + op114_sz2_geom_apply, cancelling 63)
theorem op114_bx1_Z_pow_three (r t : Nat) (ht : 1 ≤ t) :
    op114_bx1_Z (t * 3 ^ r) = 3 ^ r * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t) := by
  have h1 := op114_s5_wtTail_eq (t * 3 ^ r)
  have h2 := op114_sz2_geom_apply r t ht
  have hp : 3 ^ (r + 2) = 9 * 3 ^ r := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  rw [hp] at h2
  have h5 : 63 * op114_s5_wtTail (t * 3 ^ r) = 9 * 3 ^ r * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t) := by omega
  rw [op114_bx1_Z_closed_form]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 63 by decide)
  generalize hc : lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t = c at h5 ⊢
  calc 63 * (7 * op114_s5_wtTail (t * 3 ^ r)) = 7 * (63 * op114_s5_wtTail (t * 3 ^ r)) := by omega
    _ = 7 * (9 * 3 ^ r * c) := by rw [h5]
    _ = 63 * (3 ^ r * c) := by
        rw [Nat.mul_assoc 9 (3 ^ r) c, Nat.mul_assoc 7 9 (3 ^ r * c)] <;> rfl

/-- The unit of the lift is `t` modulo three: `c_t ≡ t [MOD 3]`.
LABEL: NEW (SZ2 `op114_sz2_coeff_mod` with the factor 4 removed). -/
-- LABEL: NEW (op114_sz2_coeff_mod)
theorem op114_bx1_coeff_mod (r t : Nat) :
    (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t) % 3 = t % 3 := by
  have h := op114_sz2_coeff_mod r t
  rw [Nat.mul_mod, show (4 : Nat) % 3 = 1 from rfl, Nat.one_mul, Nat.mod_mod] at h
  exact h

/-- **THE ODOMETER LAW OF THE REPUNIT FAMILY.**  For all `r`, `t`, `m`:
`Z_(m + t * 3 ^ r) ≡ Z_m + t * 3 ^ r [MOD 3 ^ (r + 1)]`.  Lifting the index by `t * 3 ^ r` leaves rows `0..r-1`
unchanged and advances row `r` by exactly `t`.  The unit of the odometer is `u = 1` — the same odometer as the
sheet-zero family `Y_m = 4 * Z_m` (SZ2 `op114_sz2_odometer`).
LABEL: NEW (op114_bx1_Z_pow_three + op114_bx1_Z_add + op114_bx1_coeff_mod; the `Z`-analogue of SZ2
`op114_sz2_odometer`). -/
-- LABEL: NEW (op114_bx1_Z_pow_three + op114_bx1_Z_add + op114_bx1_coeff_mod)
theorem op114_bx1_odometer (r t m : Nat) :
    op114_bx1_Z (m + t * 3 ^ r) % 3 ^ (r + 1) = (op114_bx1_Z m + t * 3 ^ r) % 3 ^ (r + 1) := by
  by_cases ht : 1 ≤ t
  · have hZ := op114_bx1_Z_pow_three r t ht
    have hadd := op114_bx1_Z_add m (t * 3 ^ r)
    rw [hZ] at hadd
    generalize hc : lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t = c at hadd
    have hA : (64 ^ m * c) % 3 = t % 3 := by
      rw [← hc]
      calc (64 ^ m * (lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t)) % 3
          = (64 ^ m % 3 * ((lteq (r + 1) * gp (4 ^ (3 ^ (r + 1))) t) % 3)) % 3 := Nat.mul_mod _ _ _
        _ = t % 3 := by
            rw [op114_bx1_coeff_mod r t, Nat.pow_mod]
            have h1 : (64 % 3) ^ m = 1 := by rw [show (64 : Nat) % 3 = 1 from rfl, Nat.one_pow]
            rw [h1]
            omega
    have hcomm : 64 ^ m * (3 ^ r * c) = 3 ^ r * (64 ^ m * c) := by
      calc 64 ^ m * (3 ^ r * c) = 64 ^ m * (c * 3 ^ r) := by rw [Nat.mul_comm (3 ^ r) c]
        _ = (64 ^ m * c) * 3 ^ r := (Nat.mul_assoc (64 ^ m) c (3 ^ r)).symm
        _ = 3 ^ r * (64 ^ m * c) := Nat.mul_comm _ _
    have hkey : (64 ^ m * (3 ^ r * c)) % 3 ^ (r + 1) = (t * 3 ^ r) % 3 ^ (r + 1) := by
      have hp : 3 ^ (r + 1) = 3 ^ r * 3 := Nat.pow_succ 3 r
      rw [hp, hcomm, Nat.mul_mod_mul_left, hA, Nat.mul_comm t (3 ^ r), Nat.mul_mod_mul_left]
    calc op114_bx1_Z (m + t * 3 ^ r) % 3 ^ (r + 1) = (64 ^ m * (3 ^ r * c) + op114_bx1_Z m) % 3 ^ (r + 1) := by
          rw [hadd]
      _ = ((64 ^ m * (3 ^ r * c)) % 3 ^ (r + 1) + op114_bx1_Z m % 3 ^ (r + 1)) % 3 ^ (r + 1) := Nat.add_mod _ _ _
      _ = ((t * 3 ^ r) % 3 ^ (r + 1) + op114_bx1_Z m % 3 ^ (r + 1)) % 3 ^ (r + 1) := by rw [hkey]
      _ = (op114_bx1_Z m + t * 3 ^ r) % 3 ^ (r + 1) := by
          rw [Nat.add_comm (op114_bx1_Z m) (t * 3 ^ r), ← Nat.add_mod]
  · have h0 : t = 0 := by omega
    rw [h0, Nat.zero_mul]
    simp only [Nat.add_zero]

/-- **THE ODOMETER LAW ON THE DIGITS.**  The lift `Z_(m + t * 3 ^ r)` agrees with `Z_m` on rows `0..r-1` and its
row `r` is the row `r` of `Z_m` advanced by `t`.
LABEL: NEW (op114_bx1_odometer + MY49 `my49_digit3_congr` + SZ2 `sz2_digit_add_pow(_lt)`). -/
-- LABEL: NEW (op114_bx1_odometer + my49_digit3_congr + sz2_digit_add_pow + sz2_digit_add_pow_lt)
theorem op114_bx1_lift_digits (r t m : Nat) :
    (∀ q, q < r → digit3 (op114_bx1_Z (m + t * 3 ^ r)) q = digit3 (op114_bx1_Z m) q) ∧
      digit3 (op114_bx1_Z (m + t * 3 ^ r)) r = (digit3 (op114_bx1_Z m) r + t) % 3 := by
  have h := op114_bx1_odometer r t m
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [my49_digit3_congr (op114_bx1_Z (m + t * 3 ^ r)) (op114_bx1_Z m + t * 3 ^ r) (r + 1) q h (by omega)]
    exact sz2_digit_add_pow_lt (op114_bx1_Z m) t r q hq
  · rw [my49_digit3_congr (op114_bx1_Z (m + t * 3 ^ r)) (op114_bx1_Z m + t * 3 ^ r) (r + 1) r h (by omega)]
    exact sz2_digit_add_pow (op114_bx1_Z m) t r

/-- Quietness below row `r` of `Z_m` depends only on the class `m [MOD 3 ^ r]` (so the (A)-tree is a tree of
classes).  LABEL: NEW (op114_bx1_lift_digits + SZ2 `sz2_quiet_congr`). -/
-- LABEL: NEW (op114_bx1_lift_digits + sz2_quiet_congr)
theorem op114_bx1_quiet_periodic (m t r : Nat) :
    sz2Quiet (op114_bx1_Z (m + t * 3 ^ r)) r = sz2Quiet (op114_bx1_Z m) r :=
  sz2_quiet_congr _ _ r (op114_bx1_lift_digits r t m).1

/-- **THE (A)-TREE COUNT.**  The number of indices `m < 3 ^ r` whose repunit state `Z_m` is quiet on rows `0..r-1`
is exactly `2 ^ r`: exactly two of the three lifts of a survivor survive.  Density `(2 / 3) ^ r`.
LABEL: NEW (op114_bx1_lift_digits × the odometer count SZ2 `sz2_count_exchange`; the `Z`-analogue of SZ2
`op114_sz2_survivor_count`). -/
-- LABEL: NEW (op114_bx1_lift_digits + sz2_count_exchange + sz2_count_three_blocks)
theorem op114_bx1_A_count : ∀ r, sz2Count (fun m => sz2Quiet (op114_bx1_Z m) r) (3 ^ r) = 2 ^ r := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
      have hg : ∀ m, digit3 (op114_bx1_Z m) r < 3 := fun m => op114_pf_digit3_lt_three (op114_bx1_Z m) r
      have hex := sz2_count_exchange (fun m => sz2Quiet (op114_bx1_Z m) r) (fun m => digit3 (op114_bx1_Z m) r) hg (3 ^ r)
      have hb (t : Nat) : sz2Count (fun m => sz2Quiet (op114_bx1_Z (m + t * 3 ^ r)) (r + 1)) (3 ^ r) =
          sz2Count (fun m => sz2Quiet (op114_bx1_Z m) r && ((digit3 (op114_bx1_Z m) r + t) % 3 != 2)) (3 ^ r) := by
        apply sz2_count_congr
        intro m _
        apply sz2_bool_eq_of_iff
        have hd := op114_bx1_lift_digits r t m
        rw [sz2Quiet, hd.2]
        simp only [Bool.and_eq_true, bne_iff_ne, sz2_quiet_iff]
        constructor
        · rintro ⟨hC, hB⟩
          exact ⟨fun q hq => by
            rw [← hd.1 q hq]
            exact hB q hq, hC⟩
        · rintro ⟨hA, hC⟩
          exact ⟨hC, fun q hq => by
            rw [hd.1 q hq]
            exact hA q hq⟩
      have hsplit : 3 ^ (r + 1) = 3 ^ r + (3 ^ r + 3 ^ r) := by
        rw [Nat.pow_succ]
        omega
      rw [hsplit, sz2_count_three_blocks, hb 0, hb 1, hb 2, hex, ih, Nat.pow_succ]
      omega

/-- **THE LIFT LAW OF THE (A)-TREE.**  Above every class `m [MOD 3 ^ r]` with `Z_m` quiet below row `r` there are
exactly two lifts `m + a * 3 ^ r`, `m + b * 3 ^ r` (`a < b < 3`) whose state is quiet below row `r + 1`.
LABEL: NEW (op114_bx1_lift_digits + SZ2 `sz2_two_lifts`). -/
-- LABEL: NEW (op114_bx1_lift_digits + sz2_two_lifts)
theorem op114_bx1_two_lifts (r m : Nat) (h : sz2QuietBelow (op114_bx1_Z m) r) :
    ∃ a b, a < b ∧ b < 3 ∧ ∀ t, t < 3 →
      (sz2QuietBelow (op114_bx1_Z (m + t * 3 ^ r)) (r + 1) ↔ t = a ∨ t = b) := by
  obtain ⟨a, b, hab, hb3, hl⟩ := sz2_two_lifts (digit3 (op114_bx1_Z m) r) (op114_pf_digit3_lt_three _ r)
  refine ⟨a, b, hab, hb3, fun t ht => ?_⟩
  have hd := op114_bx1_lift_digits r t m
  constructor
  · intro hq
    have h1 : (digit3 (op114_bx1_Z m) r + t) % 3 ≠ 2 := by
      rw [← hd.2]; exact hq r (by omega)
    exact (hl t ht).mp h1
  · intro ht'
    intro q hq
    rcases Nat.lt_or_ge q r with hq' | hq'
    · rw [hd.1 q hq']; exact h q hq'
    · have hqr : q = r := by omega
      subst hqr
      rw [hd.2]
      exact (hl t ht).mpr ht'


/-! ## 4. The isometry: `m ↦ Z_m` preserves the 3-adic valuation of differences -/

/-- Divisibility by `3 ^ (L + 1)` of `3 ^ L * c` is divisibility of `c` by three.  LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem op114_bx1_dvd_pow_mul (L c : Nat) : 3 ^ (L + 1) ∣ 3 ^ L * c ↔ 3 ∣ c := by
  have hp : 3 ^ (L + 1) = 3 ^ L * 3 := Nat.pow_succ 3 L
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    rw [hp, Nat.mul_assoc (3 ^ L) 3 k] at hk
    exact ⟨k, Nat.eq_of_mul_eq_mul_left (op114_my11_pow3_pos L) hk⟩
  · intro h
    obtain ⟨k, hk⟩ := h
    rw [hp, hk, ← Nat.mul_assoc]
    exact ⟨k, rfl⟩

/-- **DIVISIBILITY ISOMETRY.**  `3 ^ L ∣ Z_t ↔ 3 ^ L ∣ t` for all `L`, `t` (the lift `Z_(u * 3 ^ L) = 3 ^ L * c_u`
with `c_u ≡ u [MOD 3]`).  LABEL: NEW (op114_bx1_Z_pow_three + op114_bx1_coeff_mod, by induction on `L`). -/
-- LABEL: NEW (op114_bx1_Z_pow_three + op114_bx1_coeff_mod + op114_bx1_dvd_pow_mul, by induction on L)
theorem op114_bx1_Z_dvd_iff : ∀ L t, 3 ^ L ∣ op114_bx1_Z t ↔ 3 ^ L ∣ t := by
  intro L
  induction L with
  | zero =>
      intro t
      rw [Nat.pow_zero]
      exact ⟨fun _ => Nat.one_dvd _, fun _ => Nat.one_dvd _⟩
  | succ L ih =>
      intro t
      constructor
      · intro h
        have hL : 3 ^ L ∣ op114_bx1_Z t := Nat.dvd_trans (Nat.pow_dvd_pow 3 (Nat.le_succ L)) h
        obtain ⟨u, hu⟩ := (ih t).mp hL
        rcases Nat.eq_zero_or_pos u with h0 | h0
        · subst h0
          rw [Nat.mul_zero] at hu
          subst hu
          exact Nat.dvd_zero _
        · rw [hu, Nat.mul_comm (3 ^ L) u, op114_bx1_Z_pow_three L u h0] at h
          have hc : 3 ∣ lteq (L + 1) * gp (4 ^ (3 ^ (L + 1))) u := (op114_bx1_dvd_pow_mul L _).mp h
          have hu3 : 3 ∣ u := by
            rw [Nat.dvd_iff_mod_eq_zero, ← op114_bx1_coeff_mod L u]
            exact Nat.dvd_iff_mod_eq_zero.mp hc
          obtain ⟨k, hk⟩ := hu3
          refine ⟨k, ?_⟩
          rw [hu, hk, ← Nat.mul_assoc, ← Nat.pow_succ]
      · intro h
        obtain ⟨u, hu⟩ := h
        rcases Nat.eq_zero_or_pos u with h0 | h0
        · subst h0
          rw [Nat.mul_zero] at hu
          subst hu
          exact Nat.dvd_zero _
        · have e : 3 ^ (L + 1) * u = 3 * u * 3 ^ L := by
            rw [Nat.pow_succ, Nat.mul_comm (3 ^ L) 3, Nat.mul_assoc 3 (3 ^ L) u, Nat.mul_comm (3 ^ L) u,
              ← Nat.mul_assoc 3 u (3 ^ L)]
          rw [hu, e, op114_bx1_Z_pow_three L (3 * u) (by omega)]
          apply (op114_bx1_dvd_pow_mul L _).mpr
          rw [Nat.dvd_iff_mod_eq_zero, op114_bx1_coeff_mod L (3 * u)]
          omega

/-- The family is increasing.  LABEL: NEW (the geometric law). -/
-- LABEL: NEW (op114_bx1_Z_add)
theorem op114_bx1_Z_mono (a b : Nat) (h : a ≤ b) : op114_bx1_Z a ≤ op114_bx1_Z b := by
  have ha := op114_bx1_Z_add a (b - a)
  have hb : a + (b - a) = b := Nat.add_sub_cancel' h
  rw [hb] at ha
  omega

/-- Differences of the family: `Z_n - Z_n' = 64 ^ n' * Z_(n - n')` for `n' ≤ n`.
LABEL: NEW (the geometric law). -/
-- LABEL: NEW (op114_bx1_Z_add)
theorem op114_bx1_Z_sub (n n' : Nat) (hle : n' ≤ n) :
    op114_bx1_Z n - op114_bx1_Z n' = 64 ^ n' * op114_bx1_Z (n - n') := by
  have h : n' + (n - n') = n := Nat.add_sub_cancel' hle
  have ha := op114_bx1_Z_add n' (n - n')
  rw [h] at ha
  omega

/-- Divisibility of a difference is equality of residues (MY11's two bridges).  LABEL: NEW (definitional). -/
-- LABEL: NEW (MY11 op114_my11_res_eq_of_dvd_sub + op114_my11_dvd_sub_of_mod)
theorem op114_bx1_dvd_sub_iff_mod (L a b : Nat) (h : b ≤ a) :
    (3 ^ L ∣ a - b) ↔ a % 3 ^ L = b % 3 ^ L :=
  ⟨op114_my11_res_eq_of_dvd_sub (3 ^ L) a b h, op114_my11_dvd_sub_of_mod (3 ^ L) a b (op114_my11_pow3_pos L) h⟩

/-- **THE ISOMETRY, RESIDUE FORM, ORDERED.**  For `n' ≤ n`: `Z_n ≡ Z_n' [MOD 3 ^ L]` iff `n ≡ n' [MOD 3 ^ L]`.
LABEL: NEW (op114_bx1_Z_sub + op114_bx1_Z_dvd_iff + MY11 `op114_my11_unit_cancel` + the odometer law). -/
-- LABEL: NEW (op114_bx1_Z_sub + op114_bx1_Z_dvd_iff + op114_my11_unit_cancel + op114_bx1_odometer)
theorem op114_bx1_Z_isometry_of_le (L n n' : Nat) (hle : n' ≤ n) :
    op114_bx1_Z n % 3 ^ L = op114_bx1_Z n' % 3 ^ L ↔ n % 3 ^ L = n' % 3 ^ L := by
  have h64 : 4 ^ (3 * n') = 64 ^ n' := op114_bx1_pow_three_mul n'
  constructor
  · intro h
    have hd : 3 ^ L ∣ 64 ^ n' * op114_bx1_Z (n - n') := by
      rw [← op114_bx1_Z_sub n n' hle]
      exact op114_my11_dvd_sub_of_mod (3 ^ L) _ _ (op114_my11_pow3_pos L) (op114_bx1_Z_mono n' n hle) h
    have h0 : 64 ^ n' * op114_bx1_Z (n - n') % 3 ^ L = 64 ^ n' * 0 % 3 ^ L := by
      rw [Nat.mod_eq_zero_of_dvd hd, Nat.mul_zero] <;> rw [Nat.zero_mod]
    rw [← h64] at h0
    have hu := op114_my11_unit_cancel (3 * n') L _ _ h0
    rw [Nat.zero_mod] at hu
    have hdZ : 3 ^ L ∣ op114_bx1_Z (n - n') := Nat.dvd_of_mod_eq_zero hu
    exact op114_my11_res_eq_of_dvd_sub (3 ^ L) n n' hle ((op114_bx1_Z_dvd_iff L _).mp hdZ)
  · intro h
    have hdd : 3 ^ L ∣ n - n' := op114_my11_dvd_sub_of_mod (3 ^ L) n n' (op114_my11_pow3_pos L) hle h
    obtain ⟨t, ht⟩ := hdd
    have hn : n = n' + t * 3 ^ L := by
      rw [Nat.mul_comm] at ht
      omega
    have hdvd : 3 ^ L ∣ 3 ^ (L + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ L)
    rw [hn, ← Nat.mod_mod_of_dvd (op114_bx1_Z (n' + t * 3 ^ L)) hdvd, op114_bx1_odometer L t n',
      Nat.mod_mod_of_dvd (op114_bx1_Z n' + t * 3 ^ L) hdvd, Nat.mul_comm t (3 ^ L), Nat.add_mul_mod_self_left]

/-- **THE ISOMETRY, RESIDUE FORM** (MY11's permutation law for the family): `Z_m ≡ Z_n [MOD 3 ^ L]` iff
`m ≡ n [MOD 3 ^ L]`, for all `L`, `m`, `n`.  The map `m ↦ Z_m` is a bijection of the classes mod `3 ^ L`.
LABEL: NEW (the ordered form, by symmetry). -/
-- LABEL: NEW (op114_bx1_Z_isometry_of_le, by symmetry)
theorem op114_bx1_Z_isometry (L n n' : Nat) :
    op114_bx1_Z n % 3 ^ L = op114_bx1_Z n' % 3 ^ L ↔ n % 3 ^ L = n' % 3 ^ L := by
  rcases Nat.le_total n n' with hle | hle
  · have h := op114_bx1_Z_isometry_of_le L n' n hle
    constructor
    · intro h'; exact (h.mp h'.symm).symm
    · intro h'; exact (h.mpr h'.symm).symm
  · exact op114_bx1_Z_isometry_of_le L n n' hle

/-- **THE ISOMETRY, VALUATION FORM** (MY11 style): `v3 (Z_m − Z_n) = v3 (m − n)` for all `m`, `n`.
LABEL: NEW (op114_bx1_Z_isometry × MY11 `op114_my11_v3_eq_of_dvd`). -/
-- LABEL: NEW (op114_bx1_Z_isometry + op114_bx1_Z_mono + op114_my11_v3_eq_of_dvd)
theorem op114_bx1_Z_isometry_v3 (n n' : Nat) :
    op114_my11_v3 (op114_bx1_Z n - op114_bx1_Z n') = op114_my11_v3 (n - n') := by
  apply op114_my11_v3_eq_of_dvd
  intro L
  rcases Nat.lt_trichotomy n' n with h | h | h
  · have hle : n' ≤ n := Nat.le_of_lt h
    rw [op114_bx1_dvd_sub_iff_mod L n n' hle,
      op114_bx1_dvd_sub_iff_mod L (op114_bx1_Z n) (op114_bx1_Z n') (op114_bx1_Z_mono n' n hle)]
    exact op114_bx1_Z_isometry L n n'
  · subst h
    rw [Nat.sub_self, Nat.sub_self]
  · have hle : n ≤ n' := Nat.le_of_lt h
    rw [Nat.sub_eq_zero_of_le hle, Nat.sub_eq_zero_of_le (op114_bx1_Z_mono n n' hle)]

/-- **THE VALUATION OF THE FAMILY.**  `v3 (Z_t) = v3 (t)` for every `t` (in particular `Z_t ≠ 0` for `t ≠ 0`).
LABEL: NEW (the isometry at `n' = 0`). -/
-- LABEL: NEW (op114_bx1_Z_isometry_v3 at n' = 0)
theorem op114_bx1_Z_valuation (t : Nat) : op114_my11_v3 (op114_bx1_Z t) = op114_my11_v3 t := by
  have h := op114_bx1_Z_isometry_v3 t 0
  rw [op114_bx1_Z_zero, Nat.sub_zero, Nat.sub_zero] at h
  exact h


/-! ## 5. The two survivor trees, exactly -/

/-- **THE (B)-TREE COUNT.**  The number of indices `m < 3 ^ r` whose sheet `4 * Z_m` is quiet on rows `0..r-1` is
exactly `2 ^ r` — the same count as the (A)-tree.  This is SZ2's survivor count for `Y_m = 28 * H_m`, read through
`Y_m = 4 * Z_m`.
LABEL: RESTATEMENT of SZ2 `op114_sz2_survivor_count` (L1040) through `op114_bx1_Y_eq`. -/
-- LABEL: RESTATEMENT of SZ2 `op114_sz2_survivor_count` (L1040) through op114_bx1_Y_eq
theorem op114_bx1_B_count : ∀ r, sz2Count (fun m => sz2Quiet (4 * op114_bx1_Z m) r) (3 ^ r) = 2 ^ r := by
  intro r
  rw [← op114_sz2_survivor_count r]
  apply sz2_count_congr
  intro m _
  rw [← op114_bx1_Y_eq m]

/-- The (A)-tree on the powers: `4 ^ (3m)` is quiet below row `r + 2` iff `Z_m` is quiet below row `r`.
LABEL: NEW (op114_bx1_rows_zero; the `K ≡ 0` analogue of SZ2 `op114_sz2_sheet_zero_quiet`). -/
-- LABEL: NEW (op114_bx1_rows_zero + sz2_quiet_iff + sz2_bool_eq_of_iff)
theorem op114_bx1_sheet_quiet_zero (m : Nat) : ∀ r,
    sz2Quiet (4 ^ (3 * m)) (r + 2) = sz2Quiet (op114_bx1_Z m) r := by
  have hrows := op114_bx1_rows_zero m
  intro r
  apply sz2_bool_eq_of_iff
  rw [sz2_quiet_iff, sz2_quiet_iff]
  constructor
  · intro h q hq
    have hq' : digit3 (4 ^ (3 * m)) (q + 2) ≠ 2 := h (q + 2) (by omega)
    rw [hrows.2.2 q] at hq'
    exact hq'
  · intro h p hp
    by_cases hp2 : p < 2
    · have hpc : p = 0 ∨ p = 1 := by omega
      rcases hpc with rfl | rfl
      · rw [hrows.1]; decide
      · rw [hrows.2.1]; decide
    · obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
      subst hq
      rw [hrows.2.2 q]
      exact h q (by omega)

/-- The (B)-tree on the powers: `4 ^ (3m + 1)` is quiet below row `r + 2` iff `4 * Z_m` is quiet below row `r`.
LABEL: RESTATEMENT of SZ2 `op114_sz2_sheet_zero_quiet` (L1119) through `Y_m = 4 * Z_m`. -/
-- LABEL: RESTATEMENT of SZ2 `op114_sz2_sheet_zero_quiet` (L1119) through op114_bx1_Y_eq
theorem op114_bx1_sheet_quiet_one (m : Nat) : ∀ r,
    sz2Quiet (4 ^ (3 * m + 1)) (r + 2) = sz2Quiet (4 * op114_bx1_Z m) r := by
  have hrows := op114_bx1_rows_one m
  intro r
  apply sz2_bool_eq_of_iff
  rw [sz2_quiet_iff, sz2_quiet_iff]
  constructor
  · intro h q hq
    have hq' : digit3 (4 ^ (3 * m + 1)) (q + 2) ≠ 2 := h (q + 2) (by omega)
    rw [hrows.2.2 q] at hq'
    exact hq'
  · intro h p hp
    by_cases hp2 : p < 2
    · have hpc : p = 0 ∨ p = 1 := by omega
      rcases hpc with rfl | rfl
      · rw [hrows.1]; decide
      · rw [hrows.2.1]; decide
    · obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
      subst hq
      rw [hrows.2.2 q]
      exact h q (by omega)

/-- **THE (A)-TREE ON THE POWERS.**  The number of `m < 3 ^ r` with `4 ^ (3m)` quiet below column `r + 2` is `2 ^ r`.
LABEL: NEW (op114_bx1_A_count + op114_bx1_sheet_quiet_zero). -/
-- LABEL: NEW (op114_bx1_A_count + op114_bx1_sheet_quiet_zero)
theorem op114_bx1_A_count_power : ∀ r,
    sz2Count (fun m => sz2Quiet (4 ^ (3 * m)) (r + 2)) (3 ^ r) = 2 ^ r := by
  intro r
  rw [← op114_bx1_A_count r]
  apply sz2_count_congr
  intro m _
  exact op114_bx1_sheet_quiet_zero m r

/-- **THE (B)-TREE ON THE POWERS** (SZ2's survivor power): the number of `m < 3 ^ r` with `4 ^ (3m + 1)` quiet
below column `r + 2` is `2 ^ r`.
LABEL: RESTATEMENT of SZ2 `op114_sz2_survivor_power` (L1145). -/
-- LABEL: RESTATEMENT of SZ2 `op114_sz2_survivor_power` (L1145)
theorem op114_bx1_B_count_power : ∀ r,
    sz2Count (fun m => sz2Quiet (4 ^ (3 * m + 1)) (r + 2)) (3 ^ r) = 2 ^ r := by
  intro r
  rw [← op114_bx1_B_count r]
  apply sz2_count_congr
  intro m _
  exact op114_bx1_sheet_quiet_one m r

/-- The (B)-tree is a tree of classes: quietness of `4 * Z_m` below row `r` depends only on `m [MOD 3 ^ r]`.
LABEL: NEW (the odometer law + MY49 `my49_digit3_congr` + SZ2 `sz2_quiet_congr`). -/
-- LABEL: NEW (op114_bx1_odometer + my49_digit3_congr + sz2_quiet_congr)
theorem op114_bx1_quiet_four_periodic (m t r : Nat) :
    sz2Quiet (4 * op114_bx1_Z (m + t * 3 ^ r)) r = sz2Quiet (4 * op114_bx1_Z m) r := by
  apply sz2_quiet_congr
  intro q hq
  have h := op114_bx1_odometer r t m
  have hdvd : 3 ^ r ∣ 3 ^ (r + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ r)
  have h' : op114_bx1_Z (m + t * 3 ^ r) % 3 ^ r = op114_bx1_Z m % 3 ^ r := by
    rw [← Nat.mod_mod_of_dvd (op114_bx1_Z (m + t * 3 ^ r)) hdvd, h,
      Nat.mod_mod_of_dvd (op114_bx1_Z m + t * 3 ^ r) hdvd, Nat.mul_comm t (3 ^ r), Nat.add_mul_mod_self_left]
  have h4 : (4 * op114_bx1_Z (m + t * 3 ^ r)) % 3 ^ r = (4 * op114_bx1_Z m) % 3 ^ r := by
    rw [Nat.mul_mod 4 (op114_bx1_Z (m + t * 3 ^ r)) (3 ^ r), Nat.mul_mod 4 (op114_bx1_Z m) (3 ^ r), h']
  exact my49_digit3_congr _ _ r q h4 hq

/-- **THE INTERSECTION OF THE TWO TREES IS THE NO-11 TREE.**  If `Z_m` is quiet below row `r` (the class is in the
(A)-tree at level `r`), then `4 * Z_m` is quiet below row `r` (the class is in the (B)-tree) if and only if the
digit word of `Z_m` on rows `0..r-1` has no factor `11`.  So a class is in BOTH trees exactly when its `Z`-word is
a binary word without adjacent ones.
LABEL: NEW (SZ2 `op114_sz2_two_sided_no11` on the truncation `Z_m % 3 ^ r`). -/
-- LABEL: NEW (op114_sz2_two_sided_no11 on the truncation Z_m % 3 ^ r)
theorem op114_bx1_two_sided (m r : Nat) (hA : sz2QuietBelow (op114_bx1_Z m) r) :
    sz2QuietBelow (4 * op114_bx1_Z m) r ↔ sz2No11 (op114_bx1_Z m) r := by
  have hR : op114_bx1_Z m % 3 ^ r < 3 ^ r := Nat.mod_lt _ (op114_my11_pow3_pos r)
  have hrowsZ : ∀ q, q < r → digit3 (op114_bx1_Z m % 3 ^ r) q = digit3 (op114_bx1_Z m) q := by
    intro q hq
    exact my49_digit3_congr _ _ r q (Nat.mod_mod _ _) hq
  have hrows4 : ∀ q, q < r → digit3 (4 * (op114_bx1_Z m % 3 ^ r)) q = digit3 (4 * op114_bx1_Z m) q := by
    intro q hq
    refine my49_digit3_congr _ _ r q ?_ hq
    rw [Nat.mul_mod 4 (op114_bx1_Z m % 3 ^ r) (3 ^ r), Nat.mul_mod 4 (op114_bx1_Z m) (3 ^ r), Nat.mod_mod]
  have hRq : sz2QuietBelow (op114_bx1_Z m % 3 ^ r) r := by
    intro q hq
    rw [hrowsZ q hq]; exact hA q hq
  have h := op114_sz2_two_sided_no11 (op114_bx1_Z m % 3 ^ r) r hR hRq
  constructor
  · intro hB p hp hpr hpair
    have hBR : sz2QuietBelow (4 * (op114_bx1_Z m % 3 ^ r)) r := by
      intro q hq
      rw [hrows4 q hq]; exact hB q hq
    apply (h.mp hBR) p hp hpr
    refine ⟨by rw [hrowsZ p hpr]; exact hpair.1, ?_⟩
    rw [hrowsZ (p - 1) (by omega)]
    exact hpair.2
  · intro hN q hq
    have hNR : sz2No11 (op114_bx1_Z m % 3 ^ r) r := by
      intro p hp hpr hpair
      apply hN p hp hpr
      refine ⟨by rw [← hrowsZ p hpr]; exact hpair.1, ?_⟩
      rw [← hrowsZ (p - 1) (by omega)]
      exact hpair.2
    rw [← hrows4 q hq]
    exact (h.mpr hNR) q hq

/-- **THE TWO TREES ARE DIFFERENT TREES** (kernel numerals).  At level `2`, the class `1` is in the (B)-tree and not
in the (A)-tree: `Z_1 = 7 = 21_3` has a digit two while `4 * Z_1 = 28 = 1001_3` is quiet (the exception `K = 4`);
and the class `7` is in the (A)-tree and not in the (B)-tree: `Z_7 ≡ 4 = 11_3 [MOD 9]` is quiet below row 2 while
`4 * Z_7 ≡ 7 = 21_3 [MOD 9]` has a digit two at row 1.  Neither tree contains the other.
LABEL: NEW (kernel computation). -/
-- LABEL: NEW (kernel computation)
theorem op114_bx1_trees_differ :
    sz2QuietBelow (op114_bx1_Z 7) 2 ∧ ¬ sz2QuietBelow (4 * op114_bx1_Z 7) 2 ∧
      sz2QuietBelow (4 * op114_bx1_Z 1) 2 ∧ ¬ sz2QuietBelow (op114_bx1_Z 1) 2 := by
  refine ⟨?_, fun h => absurd (h 1 (by decide)) (by decide), ?_, fun h => absurd (h 1 (by decide)) (by decide)⟩
  · intro p hp
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · decide
    · decide
  · intro p hp
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · decide
    · decide

/-- The zero class is on an infinite path of BOTH trees: `Z_0 = 0` and `4 * Z_0 = 0` are quiet below every row.
LABEL: NEW (definitional). -/
-- LABEL: NEW (definitional)
theorem op114_bx1_class_zero : ∀ r, sz2QuietBelow (op114_bx1_Z 0) r ∧ sz2QuietBelow (4 * op114_bx1_Z 0) r := by
  intro r
  exact ⟨fun q _ => by rw [op114_bx1_Z_zero, digit3, Nat.zero_div, Nat.zero_mod]; decide,
         fun q _ => by rw [op114_bx1_Z_zero, Nat.mul_zero, digit3, Nat.zero_div, Nat.zero_mod]; decide⟩

/-- A number that is not quiet below row `r` has a digit two below row `r` (by induction on `r`).
LABEL: NEW (definitional). -/
-- LABEL: NEW (definitional)
theorem op114_bx1_digit_of_not_quiet : ∀ (x r : Nat), ¬ sz2QuietBelow x r → ∃ q, q < r ∧ digit3 x q = 2
  | x, 0, h => absurd (fun q hq => absurd hq (Nat.not_lt_zero q)) h
  | x, r + 1, h => by
      by_cases hd : digit3 x r = 2
      · exact ⟨r, Nat.lt_succ_self r, hd⟩
      · have h' : ¬ sz2QuietBelow x r := by
          intro hq
          apply h
          intro q hq1
          rcases Nat.lt_or_ge q r with hqr | hqr
          · exact hq q hqr
          · have hqe : q = r := by omega
            subst hqe
            exact hd
        obtain ⟨q, hq, hd'⟩ := op114_bx1_digit_of_not_quiet x r h'
        exact ⟨q, by omega, hd'⟩

/-- `(A)` and `(B)` in the language of the trees: every natural index `m ≥ 1` (resp. `≥ 2`) leaves the (A)-tree
(resp. the (B)-tree) at some finite level — while both trees have `2 ^ r` classes at every level `r` and an
infinite path through the zero class.  This is the exact obstruction: the tree laws (lift law, counts) are
identical for the two trees and cannot separate the natural indices from the classes.
LABEL: NEW (op114_bx1_has_two_of_digit + op114_bx1_digit_of_has_two + sz2_quiet_iff + op114_bx1_digit_of_not_quiet). -/
-- LABEL: NEW (op114_bx1_has_two_of_digit + op114_bx1_digit_of_has_two + sz2_quiet_iff + op114_bx1_digit_of_not_quiet)
theorem op114_bx1_A_iff_leaves_tree :
    op114_bx1_A ↔ ∀ m, 1 ≤ m → ∃ r, ¬ sz2QuietBelow (op114_bx1_Z m) r := by
  constructor
  · intro h m hm
    obtain ⟨q, hq⟩ := op114_bx1_digit_of_has_two _ (h m hm)
    exact ⟨q + 1, fun hq' => absurd hq (hq' q (by omega))⟩
  · intro h m hm
    obtain ⟨r, hr⟩ := h m hm
    obtain ⟨q, _, hq⟩ := op114_bx1_digit_of_not_quiet _ r hr
    exact op114_bx1_has_two_of_digit _ q hq

/-- `(B)` in the language of the trees: every natural index `m ≥ 2` leaves the (B)-tree at some finite level.
LABEL: NEW (the same, for the sheet). -/
-- LABEL: NEW (op114_bx1_has_two_of_digit + op114_bx1_digit_of_has_two + op114_bx1_digit_of_not_quiet)
theorem op114_bx1_B_iff_leaves_tree :
    op114_bx1_B ↔ ∀ m, 2 ≤ m → ∃ r, ¬ sz2QuietBelow (4 * op114_bx1_Z m) r := by
  constructor
  · intro h m hm
    obtain ⟨q, hq⟩ := op114_bx1_digit_of_has_two _ (h m hm)
    exact ⟨q + 1, fun hq' => absurd hq (hq' q (by omega))⟩
  · intro h m hm
    obtain ⟨r, hr⟩ := h m hm
    obtain ⟨q, _, hq⟩ := op114_bx1_digit_of_not_quiet _ r hr
    exact op114_bx1_has_two_of_digit _ q hq

#print axioms op114_bx1_Z_zero
#print axioms op114_bx1_Z_succ
#print axioms op114_bx1_tail_rec
#print axioms op114_bx1_Z_closed_form
#print axioms op114_bx1_Z_pow
#print axioms op114_bx1_pow_three_mul
#print axioms op114_bx1_rows_one_add_nine
#print axioms op114_bx1_rows_four_add_nine
#print axioms op114_bx1_display_zero
#print axioms op114_bx1_display_one
#print axioms op114_bx1_display_one
#print axioms op114_bx1_Y_eq
#print axioms op114_bx1_rows_zero
#print axioms op114_bx1_rows_one
#print axioms op114_bx1_has_two_of_digit
#print axioms op114_bx1_digit_of_has_two
#print axioms op114_bx1_has_two_of_rows
#print axioms op114_bx1_quiet_of_rows
#print axioms op114_bx1_has_two_zero_iff
#print axioms op114_bx1_has_two_one_iff
#print axioms op114_bx1_quiet_zero_iff
#print axioms op114_bx1_quiet_one_iff
#print axioms op114_bx1_sz1_target_iff
#print axioms op114_bx1_target_iff_A_and_B
#print axioms op114_bx1_master
#print axioms op114_bx1_exception_four
#print axioms op114_bx1_Z_add
#print axioms op114_bx1_Z_pow_three
#print axioms op114_bx1_coeff_mod
#print axioms op114_bx1_odometer
#print axioms op114_bx1_lift_digits
#print axioms op114_bx1_quiet_periodic
#print axioms op114_bx1_A_count
#print axioms op114_bx1_two_lifts
#print axioms op114_bx1_dvd_pow_mul
#print axioms op114_bx1_Z_dvd_iff
#print axioms op114_bx1_Z_mono
#print axioms op114_bx1_Z_sub
#print axioms op114_bx1_dvd_sub_iff_mod
#print axioms op114_bx1_Z_isometry_of_le
#print axioms op114_bx1_Z_isometry
#print axioms op114_bx1_Z_isometry_v3
#print axioms op114_bx1_Z_valuation
#print axioms op114_bx1_B_count
#print axioms op114_bx1_sheet_quiet_zero
#print axioms op114_bx1_sheet_quiet_one
#print axioms op114_bx1_A_count_power
#print axioms op114_bx1_B_count_power
#print axioms op114_bx1_quiet_four_periodic
#print axioms op114_bx1_two_sided
#print axioms op114_bx1_trees_differ
#print axioms op114_bx1_class_zero
#print axioms op114_bx1_digit_of_not_quiet
#print axioms op114_bx1_A_iff_leaves_tree
#print axioms op114_bx1_B_iff_leaves_tree
