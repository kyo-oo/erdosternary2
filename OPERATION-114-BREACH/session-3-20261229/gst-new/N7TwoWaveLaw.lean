/-
N7TwoWaveLaw.lean — OPERATION 114, seat N7 (wave 20): THE TWO-WAVE PRODUCT SPACE ON CONSECUTIVE POWERS OF FOUR —
the overlap law, the exact comparison of the monolith's two two-wave statements, the forced low rows of a power of
four, and what the two-wave thinning buys for the climb (pair demand) versus the target (digit demand).

Boss's move 5 (BOSS-PALETTE §5): "the two-wave product space: 16 carry states, ρ₂ ≈ 2.23669, strictly thinner than the
one-wave bad space" (modules/0035_docs_GST_GRAPH_OMEGA_INFINITY_INTEGRATED.md L644-680: "For the two-wave product
graph, track both carries (C₀,C₁) for R → 4R → 16R.  A product edge is allowed only when neither adjacent wave has a
Happy Gate.  The resulting product bad-space graph has 16 carry states.").  The monolith's own words (L16911-16912):
"The two consecutive power waves overlap at a Happy Gate.  The left branch gives a digit two in `4^a`; the right
branch gives a digit two shared by `4^(a-1)` and `4^a`."

STATUS, STATED PLAINLY.  Nothing in this file proves the target (every `4^K`, `K ≥ 5`, has a ternary digit two), the
climb (`four_power_happy_climb`), or residual termination.  What is proved:
  §0  the two-wave state (C₀, C₁) on the repository's definitions: 16 carry states; the product-edge law (both carries
      advance by `gstStepCarry`); "a product edge is allowed only when neither adjacent wave has a Happy Gate" as an
      iff on the physical cells; the two-wave bad trace IS the all-edges-allowed statement; two-wave bad ⊂ one-wave
      bad at every row (both projections).
  §1  THE OVERLAP: a Happy Gate of the lower wave is a digit two of the upper wave at the same row (shared digit
      two), with the gate-or-cascade alternative of `gst_pure_lift_or_forced_cascade` on `4^(a-1)`, `4^a`; the
      product-space statement ¬`GSTTwoWaveBadTrace (4^(a-1))` is exactly "one of the two consecutive powers owns a
      Happy Gate"; it implies the monolith's `GSTPowerTwoWave a` and hence the digit two of `4^a` (the target).
  §2  kernel-decided facts about the powers: `4^0..4^4` are complete bad forever (so `4^0..4^3` are two-wave bad and
      the product-space statement on powers fails at a = 1..4); `4^7` has a digit two and no Happy Gate at any row;
      `4^8` and `4^6` own gates.
  §3  the forced low rows of a power of four: `4^(K+9) ≡ 4^K (mod 27)`; row 2 of `4^K` is a Happy Gate exactly when
      K ≡ 5 or 6 (mod 9); rows 0 and 1 never are; `4^5` and `4^6` are witnessed ONLY at row 2 (the climb's row
      floor 3 is exact).
  §4  the climb versus the target: the climb pays the product-space statement from a = 8; the product-space statement
      pays the target (digit demand) on its range but NOT the climb (pair demand) -- the alternation gap (pure logic)
      and its realization at K = 7; the one-wave statement at the NEXT power does not give the pair at this power
      (`4^8` is witnessed, `4^7` has no gate at any row); the target does not give the climb (`4^7`).
  §5  kernel-decided climb base: the climb holds for 8 ≤ K ≤ 30 (one exhibited gate row per exponent).  A finite fact.
  §6  the finite-row survivor counts: two-wave bad ⊂ one-wave bad counted (`bₙ ≤ aₙ`, strict from row 3, witness
      13 = 111₃); the two tables through row 24; the growth ratios as exact integer bounds for rows 12..23 and the
      two-wave growth strictly below the one-wave growth at each of those rows.

Repository mathematics only: the monolith ErdosTernary2.lean (gstCarry L4766, gstDigit L4769, gstStepCarry L4871,
gstOutputDigit L4874, GSTBadPair L4996, GSTNavigationWitness L5108, gst_pure_lift_or_forced_cascade L4940,
GSTCompleteBadTrace L8484, GSTPowerTwoWave L16914, GSTTwoWaveBadTrace L16921, gst_four_pow_adjacent L16937,
hasTernaryTwo L195), the root files GSTU2DEventTransport (HappyCell L11), GSTCanonicalSevenAxisBridge (digit3 L22,
carry4 L25), GSTInfiniteFourPowerNavigation (four_power_happy_climb L141), and the law file MY5TwoWaveProductLaw
(my5Cell, my5Next, my5Walk, my5B, my5A, my5_orbit, my5_trace_iff_no_navigation, my5_b_recursion, my5_a_recursion,
my5_thin, my5_thin_strict).  The characteristic polynomial and the Perron roots ρ₂ ≈ 2.23669, ρ₁ ≈ 2.48119 of module
0035 are NOT used here (no real analysis); "thinner" is stated as exact integer facts.
No sorry / admit / axiom / native_decide / set_option.  Every theorem carries a LABEL line: RESTATEMENT (of which
repository theorem) or NEW (which modules it combines).  Tactics: exact, refine, intro, rintro, obtain, rcases, cases,
rw, unfold, induction, omega, decide on closed numerals, Classical (for one propositional rewrite).  No Mathlib tactic.
The numbers 4^7 and below are decided by the kernel on their ternary rows; every universal law is proved by the
repository's lemmas, `decide` only evaluates closed numerals.
-/

import ErdosTernary2
import MY5TwoWaveProductLaw

open GSTU2DEventTransport (HappyCell)
open GSTCanonicalSevenAxisBridge (digit3 carry4)

/-! ## §0 The two-wave state on the repository's definitions -/

/-- **THE TWO-WAVE STATE** of `R` at row `j`: the pair of carries of the two consecutive waves `R → 4·R`
(module 0035 §18: "track both carries (C₀,C₁) for R → 4R → 16R").  Both coordinates are the repository's `gstCarry`
(L4766); the state space is the 16 carry pairs.  LABEL: NEW (definition; transparent). -/
def op114_n7_state (R : Nat) (j : Nat) : Nat × Nat := (gstCarry R j, gstCarry (4 * R) j)

/-- The carry at row zero is zero (both waves start in NULL).  LABEL: NEW (the monolith's `gstCarry` L4766 at `p = 0`). -/
theorem op114_n7_carry_zero (R : Nat) : gstCarry R 0 = 0 := by
  unfold gstCarry
  rw [show (3:Nat) ^ 0 = 1 from rfl, Nat.mod_one, Nat.mul_zero, Nat.zero_div]

/-- The carry bound at every row, zero included (L4889 is stated for rows ≥ 1).  LABEL: RESTATEMENT of
`gstCarry_lt_four` L4889 with row 0 added. -/
theorem op114_n7_carry_lt_four_all (R : Nat) (p : Nat) : gstCarry R p < 4 := by
  cases p with
  | zero => rw [op114_n7_carry_zero]; decide
  | succ p => exact gstCarry_lt_four R (p + 1) (Nat.succ_pos p)

/-- **16 CARRY STATES.**  At every row the two-wave state is a pair of legal carries.  LABEL: NEW (L4889 on both waves). -/
theorem op114_n7_state_lt_four (R : Nat) (j : Nat) :
    (op114_n7_state R j).1 < 4 ∧ (op114_n7_state R j).2 < 4 :=
  ⟨op114_n7_carry_lt_four_all R j, op114_n7_carry_lt_four_all (4 * R) j⟩

/-- The origin of the product walk is the NULL pair.  LABEL: NEW. -/
theorem op114_n7_state_zero (R : Nat) : op114_n7_state R 0 = (0, 0) := by
  show (gstCarry R 0, gstCarry (4 * R) 0) = (0, 0)
  rw [op114_n7_carry_zero R, op114_n7_carry_zero (4 * R)]

/-- **THE PRODUCT-EDGE LAW.**  Both carries of the two consecutive waves advance by the repository's own step
`gstStepCarry` (L4871): wave 0 on the digit of `R`, wave 1 on the OUTPUT digit of wave 0's cell.
LABEL: RESTATEMENT of `my5_product_orbit` / `my5_orbit` (MY5TwoWaveProductLaw L130, L142) through
`gstCarry_forward_exact_all` L6057 and `my5_output_digit` L119. -/
theorem op114_n7_product_edge (R : Nat) (j : Nat) :
    op114_n7_state R (j + 1) = my5Next (op114_n7_state R j) (gstDigit R j) := by
  show (gstCarry R (j + 1), gstCarry (4 * R) (j + 1)) =
    (gstStepCarry (gstCarry R j) (gstDigit R j),
      gstStepCarry (gstCarry (4 * R) j) (gstOutputDigit (gstCarry R j) (gstDigit R j)))
  rw [gstCarry_forward_exact_all R j, gstCarry_forward_exact_all (4 * R) j, my5_output_digit R j]

/-- The digit of the upper wave at row `j` is the output digit of the lower wave's cell: the two waves read the
same ternary position.  LABEL: RESTATEMENT of `my5_output_digit` L119 (= `gstOutputDigit_forward_exact` L4884). -/
theorem op114_n7_upper_digit (R : Nat) (j : Nat) :
    gstDigit (4 * R) j = gstOutputDigit (gstCarry R j) (gstDigit R j) :=
  my5_output_digit R j

/-- **"A PRODUCT EDGE IS ALLOWED ONLY WHEN NEITHER ADJACENT WAVE HAS A HAPPY GATE"** (module 0035 L656): the product
cell of the state is allowed exactly when the two physical cells of the waves `R` and `4·R` at that row are both
`GSTBadPair` (L4996), i.e. neither is the Happy Gate `digit = 2 ∧ carry ∈ {0, 3}`.
LABEL: RESTATEMENT of `my5_cell_iff_happy` L84 on the physical state. -/
theorem op114_n7_edge_allowed_iff (R : Nat) (j : Nat) :
    my5Cell (op114_n7_state R j) (gstDigit R j) ↔
      (GSTBadPair (gstCarry R j) (gstDigit R j) ∧ GSTBadPair (gstCarry (4 * R) j) (gstDigit (4 * R) j)) := by
  constructor
  · intro h
    have h2 : GSTBadPair (gstCarry (4 * R) j) (gstDigit (4 * R) j) := by
      rw [my5_output_digit R j]
      exact h.2
    exact ⟨h.1, h2⟩
  · intro h
    have h2 : GSTBadPair (gstCarry (4 * R) j) (gstOutputDigit (gstCarry R j) (gstDigit R j)) := by
      rw [← my5_output_digit R j]
      exact h.2
    exact ⟨h.1, h2⟩

/-- The repository's two-wave bad trace IS the statement that every product edge of `R` is allowed.
LABEL: NEW (L16921 through the product-edge law). -/
theorem op114_n7_two_wave_bad_trace_iff_edges (R : Nat) :
    GSTTwoWaveBadTrace R ↔ ∀ j, my5Cell (op114_n7_state R j) (gstDigit R j) :=
  ⟨fun h j => (op114_n7_edge_allowed_iff R j).2 (h j), fun h j => (op114_n7_edge_allowed_iff R j).1 (h j)⟩

/-- The two-wave state equals MY5's walk of the product automaton.  LABEL: RESTATEMENT of `my5_orbit` L142. -/
theorem op114_n7_state_eq_walk (R : Nat) (j : Nat) :
    op114_n7_state R j = my5Walk my5Next (0, 0) R j :=
  (my5_orbit R j).symm

/-- The exact reading of the product space: a two-wave bad trace is a pair of Navigation-free waves.
LABEL: RESTATEMENT of `my5_trace_iff_no_navigation` L267 (the monolith's L16928 and L5127 underneath). -/
theorem op114_n7_two_wave_bad_trace_iff (R : Nat) :
    GSTTwoWaveBadTrace R ↔ ¬ GSTNavigationWitness R ∧ ¬ GSTNavigationWitness (4 * R) :=
  my5_trace_iff_no_navigation R

/-- **THE OVERLAP IN WITNESS FORM.**  The product space is left as soon as ONE of the two consecutive waves owns a
Happy Gate.  LABEL: NEW (pure logic on L267). -/
theorem op114_n7_no_two_wave_bad_trace_iff (R : Nat) :
    ¬ GSTTwoWaveBadTrace R ↔ (GSTNavigationWitness R ∨ GSTNavigationWitness (4 * R)) := by
  constructor
  · intro h
    rcases Classical.em (GSTNavigationWitness R) with w | w
    · exact Or.inl w
    · exact Or.inr (Classical.byContradiction fun h4 =>
        h ((op114_n7_two_wave_bad_trace_iff R).2 ⟨w, h4⟩))
  · intro hw h
    have h' := (op114_n7_two_wave_bad_trace_iff R).1 h
    rcases hw with u | u
    · exact h'.1 u
    · exact h'.2 u

/-- **TWO-WAVE BAD ⊂ ONE-WAVE BAD AT EVERY ROW** (lower wave).  LABEL: NEW (first projection of L16921). -/
theorem op114_n7_two_wave_subset_one_wave (R : Nat) (h : GSTTwoWaveBadTrace R) : GSTCompleteBadTrace R :=
  fun j => (h j).1

/-- The same inclusion for the upper wave.  LABEL: NEW (second projection of L16921). -/
theorem op114_n7_two_wave_subset_one_wave_upper (R : Nat) (h : GSTTwoWaveBadTrace R) :
    GSTCompleteBadTrace (4 * R) :=
  fun j => (h j).2

/-- A Happy Gate of either wave kills the product edge at every row.  LABEL: NEW. -/
theorem op114_n7_no_two_wave_bad_of_witness (R : Nat) (w : GSTNavigationWitness R) : ¬ GSTTwoWaveBadTrace R :=
  fun h => ((op114_n7_two_wave_bad_trace_iff R).1 h).1 w

/-- A Happy Gate of the upper wave kills the product space.  LABEL: NEW. -/
theorem op114_n7_no_two_wave_bad_of_upper_witness (R : Nat) (w : GSTNavigationWitness (4 * R)) :
    ¬ GSTTwoWaveBadTrace R :=
  fun h => ((op114_n7_two_wave_bad_trace_iff R).1 h).2 w

/-- The climb's cell is the repository's Happy Gate (the definitions coincide).  LABEL: NEW (`rfl`). -/
theorem op114_n7_happy_cell_iff_gate (X : Nat) (p : Nat) :
    HappyCell (carry4 X p) (digit3 X p) ↔
      (gstDigit X p = 2 ∧ (gstCarry X p = 0 ∨ gstCarry X p = 3)) := Iff.rfl

/-! ## §1 The overlap of two consecutive waves: a Happy Gate of the lower wave is a digit two of both -/

/-- A Navigation witness is a digit two whose carry is legal and in {0, 3}.  LABEL: RESTATEMENT of
`gstGoodSpace_carry_mod3_zero` L4828 with the carry bound. -/
theorem op114_n7_witness_carry (R : Nat) (p : Nat) (_hd : gstDigit R p = 2)
    (hs : gstSpaceAt R p = .gstPlus ∨ gstSpaceAt R p = .null) : gstCarry R p = 0 ∨ gstCarry R p = 3 := by
  have hmod := gstGoodSpace_carry_mod3_zero R p hs
  have hlt := op114_n7_carry_lt_four_all R p
  omega

/-- **THE OVERLAP (shared digit two).**  A digit two of the lower wave sitting in NULL or GST+ is a digit two of the
upper wave at the SAME row: `gstDigit (4·R) p = (gstCarry R p + 4·2) % 3 = 2`.  This is the digit statement of
`gst_pure_lift_or_forced_cascade` L4940 (row 0 included).  LABEL: RESTATEMENT of L4940 (first conjunct) via L4884. -/
theorem op114_n7_overlap_shared_digit_two (R : Nat) (p : Nat) (hd : gstDigit R p = 2)
    (hgood : gstCarry R p = 0 ∨ gstCarry R p = 3) : gstDigit (4 * R) p = 2 := by
  rw [my5_output_digit R p, hd, gstOutputDigit]
  cases hgood with
  | inl h => rw [h]
  | inr h => rw [h]

/-- **THE OVERLAP IS EXACTLY THE HAPPY GATE.**  A digit two of the lower wave at row `p` is a digit two of the
upper wave at the same row IF AND ONLY IF the lower cell is a Happy Gate (carry 0 or 3): a digit two in ALT- (carry
1 or 2) is destroyed by the multiplication (`(C + 8) % 3` is 0 or 1).  So the two consecutive waves share a digit
two exactly at the lower wave's gates.  LABEL: RESTATEMENT of `op114_qw3_survive_iff_carry`
(QW3DualityCriterionLaw L121) in the monolith's vocabulary, proved from `my5_output_digit` L119. -/
theorem op114_n7_overlap_iff_gate (R : Nat) (p : Nat) (hd : gstDigit R p = 2) :
    gstDigit (4 * R) p = 2 ↔ (gstCarry R p = 0 ∨ gstCarry R p = 3) := by
  rw [my5_output_digit R p, hd, gstOutputDigit]
  have hlt := op114_n7_carry_lt_four_all R p
  omega

/-- A Navigation witness of a number is a digit two of that number (L3414).  LABEL: RESTATEMENT of
`hasTernaryTwo_of_digit` L3414. -/
theorem op114_n7_witness_has_digit_two (R : Nat) (h : GSTNavigationWitness R) : hasTernaryTwo R = true := by
  obtain ⟨p, hd, _⟩ := h
  exact hasTernaryTwo_of_digit R p hd

/-- A Navigation witness of the lower wave is a digit two of the upper wave.  LABEL: NEW (L4940 + L3414). -/
theorem op114_n7_witness_lifts_digit_two (R : Nat) (h : GSTNavigationWitness R) : hasTernaryTwo (4 * R) = true := by
  obtain ⟨p, hd, hs⟩ := h
  exact hasTernaryTwo_of_digit (4 * R) p
    (op114_n7_overlap_shared_digit_two R p hd (op114_n7_witness_carry R p hd hs))

/-- **THE OVERLAP ON CONSECUTIVE POWERS, with the forced cascade.**  A Happy Gate of `4^(a-1)` at row `p ≥ 1` is a
digit two of `4^a` at row `p`, and in `4^a` it is either itself a Happy Gate, or it lies in ALT- (carry 1 or 2) and
forces the carry 3 at the next row.  LABEL: RESTATEMENT of `gst_pure_lift_or_forced_cascade` L4940 on
`R = 4^(a-1)` through `gst_four_pow_adjacent` L16937. -/
theorem op114_n7_overlap_gate_or_cascade (a : Nat) (ha : 1 ≤ a) (p : Nat) (hp : 1 ≤ p)
    (hd : gstDigit (4 ^ (a - 1)) p = 2)
    (hgood : gstCarry (4 ^ (a - 1)) p = 0 ∨ gstCarry (4 ^ (a - 1)) p = 3) :
    (gstDigit (4 ^ a) p = 2 ∧ (gstCarry (4 ^ a) p = 0 ∨ gstCarry (4 ^ a) p = 3)) ∨
      (gstDigit (4 ^ a) p = 2 ∧ (gstCarry (4 ^ a) p = 1 ∨ gstCarry (4 ^ a) p = 2) ∧
        gstCarry (4 ^ a) (p + 1) = 3) := by
  have h := gst_pure_lift_or_forced_cascade (4 ^ (a - 1)) p hp hd hgood
  rw [gst_four_pow_adjacent a ha] at h
  exact h

/-- The monolith's two-wave statement of a power gives the digit two of the upper power.
LABEL: RESTATEMENT of the proof body of `erdos_ternary_2_even_universal` L16963. -/
theorem op114_n7_power_two_wave_forces_digit_two (a : Nat) (ha : 1 ≤ a) (h : GSTPowerTwoWave a) :
    hasTernaryTwo (4 ^ a) = true := by
  have h' : hasTernaryTwo (4 ^ a) = true ∨ GSTNavigationWitness (4 ^ (a - 1)) := h
  cases h' with
  | inl hd => exact hd
  | inr hw =>
      rw [← gst_four_pow_adjacent a ha]
      exact op114_n7_witness_lifts_digit_two (4 ^ (a - 1)) hw

/-- `4 * 4^k = 4^(k+1)` (the monolith's identity L16937 at `a = k+1`, here from `Nat.pow_succ`).  LABEL: NEW. -/
theorem op114_n7_four_pow_succ (k : Nat) : 4 * 4 ^ k = 4 ^ (k + 1) := by
  rw [Nat.pow_succ, Nat.mul_comm 4 (4 ^ k)]

/-- **THE PRODUCT-SPACE STATEMENT ON CONSECUTIVE POWERS**: `4^(a-1)` leaves the two-wave product space exactly when
one of the two consecutive powers owns a Happy Gate.  LABEL: NEW (L16921 + L16937 + L5127). -/
theorem op114_n7_no_bad_trace_iff_witness_pair (a : Nat) (ha : 1 ≤ a) :
    ¬ GSTTwoWaveBadTrace (4 ^ (a - 1)) ↔
      (GSTNavigationWitness (4 ^ (a - 1)) ∨ GSTNavigationWitness (4 ^ a)) := by
  rw [← gst_four_pow_adjacent a ha]
  exact op114_n7_no_two_wave_bad_trace_iff (4 ^ (a - 1))

/-- The product-space statement implies the monolith's `GSTPowerTwoWave a`: a gate of the lower power is a digit two
of the upper power (the overlap).  LABEL: NEW. -/
theorem op114_n7_no_bad_trace_forces_power_two_wave (a : Nat) (ha : 1 ≤ a)
    (h : ¬ GSTTwoWaveBadTrace (4 ^ (a - 1))) : GSTPowerTwoWave a := by
  have hp := (op114_n7_no_bad_trace_iff_witness_pair a ha).1 h
  cases hp with
  | inl w => exact Or.inr w
  | inr w => exact Or.inl (op114_n7_witness_has_digit_two (4 ^ a) w)

/-- Hence the product-space statement gives the digit two of `4^a`: the two-wave thinning pays the TARGET (digit
demand).  LABEL: NEW. -/
theorem op114_n7_no_bad_trace_forces_digit_two (a : Nat) (ha : 1 ≤ a)
    (h : ¬ GSTTwoWaveBadTrace (4 ^ (a - 1))) : hasTernaryTwo (4 ^ a) = true :=
  op114_n7_power_two_wave_forces_digit_two a ha (op114_n7_no_bad_trace_forces_power_two_wave a ha h)

/-! ## §2 Kernel-decided facts about the powers of four -/

/-- Above its ternary length every digit of `T` is zero.  LABEL: NEW. -/
theorem op114_n7_digit_zero_of_length (T : Nat) (n j : Nat) (hT : T < 3 ^ n) (hj : n ≤ j) : gstDigit T j = 0 := by
  have hpow : 3 ^ n ≤ 3 ^ j := Nat.pow_le_pow_of_le (by decide : 1 < 3) hj
  rw [gstDigit, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hT hpow)]

/-- Above its ternary length every cell of `T` is a bad pair.  LABEL: NEW. -/
theorem op114_n7_bad_pair_of_length (T : Nat) (n j : Nat) (hT : T < 3 ^ n) (hj : n ≤ j) :
    GSTBadPair (gstCarry T j) (gstDigit T j) := by
  have hz := op114_n7_digit_zero_of_length T n j hT hj
  intro hc
  rw [hz] at hc
  exact absurd hc.1 (by decide)

/-- `4^0` is one-wave complete bad at every row (kernel-decided on its 1 ternary rows; above them the
digits are zero).  LABEL: NEW. -/
theorem op114_n7_pow0_complete_bad : GSTCompleteBadTrace (4 ^ 0) := by
  intro j
  rcases Nat.lt_or_ge j 1 with hj | hj
  · have hd : j = 0 := by omega
    rcases hd with rfl
    · unfold GSTBadPair; decide
  · exact op114_n7_bad_pair_of_length (4 ^ 0) 1 j (by decide : 4 ^ 0 < 3 ^ 1) hj

/-- `4^1` is one-wave complete bad at every row (kernel-decided on its 2 ternary rows; above them the
digits are zero).  LABEL: NEW. -/
theorem op114_n7_pow1_complete_bad : GSTCompleteBadTrace (4 ^ 1) := by
  intro j
  rcases Nat.lt_or_ge j 2 with hj | hj
  · have hd : j = 0 ∨ j = 1 := by omega
    rcases hd with rfl | rfl
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
  · exact op114_n7_bad_pair_of_length (4 ^ 1) 2 j (by decide : 4 ^ 1 < 3 ^ 2) hj

/-- `4^2` is one-wave complete bad at every row (kernel-decided on its 3 ternary rows; above them the
digits are zero).  LABEL: NEW. -/
theorem op114_n7_pow2_complete_bad : GSTCompleteBadTrace (4 ^ 2) := by
  intro j
  rcases Nat.lt_or_ge j 3 with hj | hj
  · have hd : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hd with rfl | rfl | rfl
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
  · exact op114_n7_bad_pair_of_length (4 ^ 2) 3 j (by decide : 4 ^ 2 < 3 ^ 3) hj

/-- `4^3` is one-wave complete bad at every row (kernel-decided on its 4 ternary rows; above them the
digits are zero).  LABEL: NEW. -/
theorem op114_n7_pow3_complete_bad : GSTCompleteBadTrace (4 ^ 3) := by
  intro j
  rcases Nat.lt_or_ge j 4 with hj | hj
  · have hd : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hd with rfl | rfl | rfl | rfl
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
  · exact op114_n7_bad_pair_of_length (4 ^ 3) 4 j (by decide : 4 ^ 3 < 3 ^ 4) hj

/-- `4^4` is one-wave complete bad at every row (kernel-decided on its 6 ternary rows; above them the
digits are zero).  LABEL: NEW. -/
theorem op114_n7_pow4_complete_bad : GSTCompleteBadTrace (4 ^ 4) := by
  intro j
  rcases Nat.lt_or_ge j 6 with hj | hj
  · have hd : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
  · exact op114_n7_bad_pair_of_length (4 ^ 4) 6 j (by decide : 4 ^ 4 < 3 ^ 6) hj

/-- `4^7` is one-wave complete bad at every row (kernel-decided on its 9 ternary rows; above them the
digits are zero).  LABEL: NEW. -/
theorem op114_n7_pow7_complete_bad : GSTCompleteBadTrace (4 ^ 7) := by
  intro j
  rcases Nat.lt_or_ge j 9 with hj | hj
  · have hd : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
  · exact op114_n7_bad_pair_of_length (4 ^ 7) 9 j (by decide : 4 ^ 7 < 3 ^ 9) hj

/-- `4^0` is two-wave bad (`4^0` and `4^1` are both complete bad).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_two_wave_bad_trace_pow0 : GSTTwoWaveBadTrace (4 ^ 0) := by
  intro j
  refine ⟨op114_n7_pow0_complete_bad j, ?_⟩
  rw [show (4:Nat) * 4 ^ 0 = 4 ^ 1 from rfl]
  exact op114_n7_pow1_complete_bad j

/-- `4^1` is two-wave bad (`4^1` and `4^2` are both complete bad).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_two_wave_bad_trace_pow1 : GSTTwoWaveBadTrace (4 ^ 1) := by
  intro j
  refine ⟨op114_n7_pow1_complete_bad j, ?_⟩
  rw [show (4:Nat) * 4 ^ 1 = 4 ^ 2 from rfl]
  exact op114_n7_pow2_complete_bad j

/-- `4^2` is two-wave bad (`4^2` and `4^3` are both complete bad).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_two_wave_bad_trace_pow2 : GSTTwoWaveBadTrace (4 ^ 2) := by
  intro j
  refine ⟨op114_n7_pow2_complete_bad j, ?_⟩
  rw [show (4:Nat) * 4 ^ 2 = 4 ^ 3 from rfl]
  exact op114_n7_pow3_complete_bad j

/-- `4^3` is two-wave bad (`4^3` and `4^4` are both complete bad).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_two_wave_bad_trace_pow3 : GSTTwoWaveBadTrace (4 ^ 3) := by
  intro j
  refine ⟨op114_n7_pow3_complete_bad j, ?_⟩
  rw [show (4:Nat) * 4 ^ 3 = 4 ^ 4 from rfl]
  exact op114_n7_pow4_complete_bad j

/-- `4^0, 4^1, 4^2, 4^3` are two-wave bad: the next power is complete bad too.  So the product-space statement on
consecutive powers FAILS at `a = 1, 2, 3, 4` and its natural floor is `a = 5` (the target's floor).
LABEL: NEW, kernel-decided. -/
theorem op114_n7_two_wave_bad_trace_pow_le_three (k : Nat) (hk : k ≤ 3) : GSTTwoWaveBadTrace (4 ^ k) := by
  have hd : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hd with rfl | rfl | rfl | rfl
  · exact op114_n7_two_wave_bad_trace_pow0
  · exact op114_n7_two_wave_bad_trace_pow1
  · exact op114_n7_two_wave_bad_trace_pow2
  · exact op114_n7_two_wave_bad_trace_pow3

/-- `4^7 = 211110211₃` has a digit two (row 2, carry 1) and NO Happy Gate at any row: the target holds at 7 and the
pair demand fails.  LABEL: NEW, kernel-decided on its 9 ternary rows. -/
theorem op114_n7_pow_seven_complete_bad : GSTCompleteBadTrace (4 ^ 7) := by
  intro j
  rcases Nat.lt_or_ge j 9 with hj | hj
  · have hd : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
    · unfold GSTBadPair; decide
  · exact op114_n7_bad_pair_of_length (4 ^ 7) 9 j (by decide : 4 ^ 7 < 3 ^ 9) hj

/-- `4^7` has a digit two at row 2 with carry 1 (so the digit demand is met at a row where the pair demand is not).
LABEL: NEW, kernel-decided. -/
theorem op114_n7_pow_seven_digit_row_two : gstDigit (4 ^ 7) 2 = 2 ∧ gstCarry (4 ^ 7) 2 = 1 := by decide

/-- No Happy Gate of `4^7` at any row.  LABEL: NEW (L8488 on the kernel-decided complete-bad trace). -/
theorem op114_n7_pow_seven_no_gate : ¬ GSTNavigationWitness (4 ^ 7) :=
  gst_no_navigation_of_complete_bad (4 ^ 7) op114_n7_pow_seven_complete_bad

/-- `4^8` owns the Happy Gate (carry 0, digit 2) at row 4.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_pow_eight_gate_row_four : gstDigit (4 ^ 8) 4 = 2 ∧ gstCarry (4 ^ 8) 4 = 0 := by decide

/-- `4^8` is witnessed (at a row ≥ 3).  LABEL: NEW. -/
theorem op114_n7_witness_of_pow_eight : GSTNavigationWitness (4 ^ 8) :=
  ⟨4, op114_n7_pow_eight_gate_row_four.1, Or.inr (gstSpaceAt_of_carry_zero (4 ^ 8) 4 op114_n7_pow_eight_gate_row_four.2)⟩

/-- `4^6` owns the Happy Gate (carry 0, digit 2) at row 2.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_pow_six_gate_row_two : gstDigit (4 ^ 6) 2 = 2 ∧ gstCarry (4 ^ 6) 2 = 0 := by decide

/-- `4^6` is witnessed (only at row 2).  LABEL: NEW. -/
theorem op114_n7_witness_of_pow_six : GSTNavigationWitness (4 ^ 6) :=
  ⟨2, op114_n7_pow_six_gate_row_two.1, Or.inr (gstSpaceAt_of_carry_zero (4 ^ 6) 2 op114_n7_pow_six_gate_row_two.2)⟩

/-- `4^7` is NOT two-wave bad: its upper wave `4^8` owns a gate.  LABEL: NEW. -/
theorem op114_n7_pow_seven_not_two_wave_bad : ¬ GSTTwoWaveBadTrace (4 ^ 7) :=
  op114_n7_no_two_wave_bad_of_upper_witness (4 ^ 7) op114_n7_witness_of_pow_eight


/-- **The converse fails**: the monolith's `GSTPowerTwoWave a` is strictly weaker than the product-space statement.
At `a = 3` the monolith's statement holds (`4^3 = 2101₃` has a digit two at row 3) while `4^2` IS two-wave bad
(`4^2 = 121₃` and `4^3` are both complete bad).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_power_two_wave_not_converse : GSTPowerTwoWave 3 ∧ GSTTwoWaveBadTrace (4 ^ 2) :=
  ⟨Or.inl (hasTernaryTwo_of_digit (4 ^ 3) 3 (by decide : gstDigit (4 ^ 3) 3 = 2)), op114_n7_two_wave_bad_trace_pow2⟩

/-! ## §3 The forced low rows of a power of four: the climb's row floor -/

/-- The powers of four are periodic modulo 27 with period 9 in the exponent.  LABEL: NEW. -/
theorem op114_n7_four_pow_mod_27_period (K : Nat) : 4 ^ (K + 9) % 27 = 4 ^ K % 27 := by
  rw [Nat.add_comm, Nat.pow_add, Nat.mul_mod, show 4 ^ 9 % 27 = 1 by decide, Nat.one_mul, Nat.mod_mod]

/-- `4^(9q) ≡ 1 (mod 27)`.  LABEL: NEW. -/
theorem op114_n7_four_pow_nine_mul (q : Nat) : 4 ^ (9 * q) % 27 = 1 := by
  induction q with
  | zero => decide
  | succ q ih => rw [Nat.mul_succ, op114_n7_four_pow_mod_27_period, ih]

/-- The residue of `4^K` modulo 27 is decided by `K mod 9`.  LABEL: NEW. -/
theorem op114_n7_four_pow_mod_27 (K : Nat) : 4 ^ K % 27 = 4 ^ (K % 9) % 27 := by
  have hdm : 9 * (K / 9) + K % 9 = K := Nat.div_add_mod K 9
  have hsplit : 4 ^ K = 4 ^ (9 * (K / 9)) * 4 ^ (K % 9) := by
    rw [← congrArg (fun k : Nat => 4 ^ k) hdm, Nat.pow_add]
  rw [hsplit, Nat.mul_mod, op114_n7_four_pow_nine_mul, Nat.one_mul, Nat.mod_mod]

/-- Digit 2 of `X` is read off `X mod 27`.  LABEL: NEW. -/
theorem op114_n7_div_nine_mod_three (X : Nat) : X / 9 % 3 = X % 27 / 9 % 3 := by
  have hX : X % 27 + 9 * (3 * (X / 27)) = X := by
    have h := Nat.div_add_mod X 27
    omega
  rw [← congrArg (fun x : Nat => x / 9 % 3) hX, Nat.add_mul_div_left _ _ (by decide : 0 < 9),
    Nat.add_mul_mod_self_left]

/-- **ROW 2 OF A POWER OF FOUR.**  Row 2 of `4^K` is a Happy Gate exactly when `K ≡ 5` or `K ≡ 6` (mod 9): the
gate at row 2 is automatic on two residue classes of the exponent.  LABEL: NEW (kernel-decided on the nine residues). -/
theorem op114_n7_gate_row_two_iff (K : Nat) :
    (gstDigit (4 ^ K) 2 = 2 ∧ (gstCarry (4 ^ K) 2 = 0 ∨ gstCarry (4 ^ K) 2 = 3)) ↔
      (K % 9 = 5 ∨ K % 9 = 6) := by
  have hres := op114_n7_four_pow_mod_27 K
  have hd2 : gstDigit (4 ^ K) 2 = 4 ^ (K % 9) % 27 / 9 % 3 := by
    unfold gstDigit
    try rw [show (3 : Nat) ^ 2 = 9 by decide]
    rw [op114_n7_div_nine_mod_three (4 ^ K), op114_n7_div_nine_mod_three (4 ^ (K % 9) % 27), hres,
      Nat.mod_mod_of_dvd _ (dvd_refl 27)]
  have hc2 : gstCarry (4 ^ K) 2 = 4 * (4 ^ (K % 9) % 27 % 9) / 9 := by
    unfold gstCarry
    try rw [show (3 : Nat) ^ 2 = 9 by decide]
    rw [← Nat.mod_mod_of_dvd (4 ^ K) (by decide : 9 ∣ 27), hres]
  rw [hd2, hc2]
  have hr : K % 9 < 9 := Nat.mod_lt _ (by decide)
  have hc : K % 9 = 0 ∨ K % 9 = 1 ∨ K % 9 = 2 ∨ K % 9 = 3 ∨ K % 9 = 4 ∨ K % 9 = 5 ∨ K % 9 = 6 ∨
      K % 9 = 7 ∨ K % 9 = 8 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide

/-- `4^K ≡ 1 (mod 3)`.  LABEL: NEW. -/
theorem op114_n7_four_pow_mod_three (K : Nat) : 4 ^ K % 3 = 1 := by
  rw [Nat.pow_mod, show (4:Nat) % 3 = 1 by decide, Nat.one_pow, Nat.mod_eq_of_lt (by decide : (1:Nat) < 3)]

/-- **ROWS 0 AND 1 OF A POWER OF FOUR ARE NEVER A HAPPY GATE.**  Row 0 carries digit 1; row 1 carries carry 1.
LABEL: NEW (kernel-decided structure of the first two rows). -/
theorem op114_n7_no_gate_rows_zero_one (K : Nat) :
    gstDigit (4 ^ K) 0 = 1 ∧ gstCarry (4 ^ K) 1 = 1 := by
  have h1 := op114_n7_four_pow_mod_three K
  constructor
  · show 4 ^ K / 3 ^ 0 % 3 = 1
    rw [Nat.pow_zero, Nat.div_one, h1]
  · show (4 * (4 ^ K % 3 ^ 1)) / 3 ^ 1 = 1
    rw [Nat.pow_one, h1]

/-- Hence a Navigation witness of a power of four sits at row ≥ 2, and a witness at row 2 is exactly the gate of the
two residue classes.  LABEL: NEW. -/
theorem op114_n7_witness_row_two_iff (K : Nat) (hd : gstDigit (4 ^ K) 2 = 2)
    (hs : gstSpaceAt (4 ^ K) 2 = .gstPlus ∨ gstSpaceAt (4 ^ K) 2 = .null) : K % 9 = 5 ∨ K % 9 = 6 :=
  (op114_n7_gate_row_two_iff K).1 ⟨hd, op114_n7_witness_carry (4 ^ K) 2 hd hs⟩

/-- From row 3 upward every cell of `4^5 = 1101221₃` and of `4^6 = 12121201₃` is a bad pair.
LABEL: NEW, kernel-decided (rows 3..6 and 3..7; above the lengths 7 and 8 the digits are zero). -/
theorem op114_n7_pow_five_six_bad_from_row_three :
    (∀ p : Nat, 3 ≤ p → GSTBadPair (gstCarry (4 ^ 5) p) (gstDigit (4 ^ 5) p)) ∧
      (∀ p : Nat, 3 ≤ p → GSTBadPair (gstCarry (4 ^ 6) p) (gstDigit (4 ^ 6) p)) := by
  constructor <;> intro p hp
  · rcases Nat.lt_or_ge p 7 with hpp | hpp
    · have hd : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
      rcases hd with rfl | rfl | rfl | rfl
      · unfold GSTBadPair; decide
      · unfold GSTBadPair; decide
      · unfold GSTBadPair; decide
      · unfold GSTBadPair; decide
    · exact op114_n7_bad_pair_of_length (4 ^ 5) 7 p (by decide : 4 ^ 5 < 3 ^ 7) hpp
  · rcases Nat.lt_or_ge p 8 with hpp | hpp
    · have hd : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · unfold GSTBadPair; decide
      · unfold GSTBadPair; decide
      · unfold GSTBadPair; decide
      · unfold GSTBadPair; decide
      · unfold GSTBadPair; decide
    · exact op114_n7_bad_pair_of_length (4 ^ 6) 8 p (by decide : 4 ^ 6 < 3 ^ 8) hpp

/-- **`4^5` and `4^6` ARE WITNESSED ONLY AT ROW 2**: they own a Happy Gate at row 2 and none at any row ≥ 3.  The
row floor 3 of the climb is exact: it removes precisely the automatic row-2 gates.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_pow_five_six_row_two_only :
    GSTNavigationWitness (4 ^ 5) ∧ GSTNavigationWitness (4 ^ 6) ∧
      (¬ ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 5) p) (digit3 (4 ^ 5) p)) ∧
      (¬ ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 6) p) (digit3 (4 ^ 6) p)) := by
  have hb := op114_n7_pow_five_six_bad_from_row_three
  refine ⟨⟨2, (by decide : gstDigit (4 ^ 5) 2 = 2), Or.inl (gstSpaceAt_of_carry_three (4 ^ 5) 2 (by decide))⟩,
    ⟨2, (by decide : gstDigit (4 ^ 6) 2 = 2), Or.inr (gstSpaceAt_of_carry_zero (4 ^ 6) 2 (by decide))⟩, ?_, ?_⟩
  · intro hc
    obtain ⟨p, hp, hcell⟩ := hc
    exact (hb.1 p hp) ((op114_n7_happy_cell_iff_gate (4 ^ 5) p).1 hcell)
  · intro hc
    obtain ⟨p, hp, hcell⟩ := hc
    exact (hb.2 p hp) ((op114_n7_happy_cell_iff_gate (4 ^ 6) p).1 hcell)

/-! ## §4 The climb (pair demand) versus the target (digit demand) -/

/-- THE CLIMB, in the monolith's vocabulary: every power from 8 owns a Happy Gate at a row ≥ 3.
LABEL: RESTATEMENT of `GSTInfiniteFourPowerNavigation.four_power_happy_climb` (GSTInfiniteFourPowerNavigation L141). -/
theorem op114_n7_climb_iff :
    GSTInfiniteFourPowerNavigation.four_power_happy_climb ↔
      ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧
        (gstDigit (4 ^ K) p = 2 ∧ (gstCarry (4 ^ K) p = 0 ∨ gstCarry (4 ^ K) p = 3)) := by
  constructor
  · intro h K hK
    obtain ⟨p, hp, hc⟩ := h K hK
    exact ⟨p, hp, (op114_n7_happy_cell_iff_gate (4 ^ K) p).1 hc⟩
  · intro h
    show ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (digit3 (4 ^ K) p)
    intro K hK
    obtain ⟨p, hp, hc⟩ := h K hK
    exact ⟨p, hp, (op114_n7_happy_cell_iff_gate (4 ^ K) p).2 hc⟩

/-- The climb gives every power from 8 a Navigation witness: the pair demand contains the gate demand.
LABEL: NEW. -/
theorem op114_n7_witness_of_climb (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) (K : Nat) (hK : 8 ≤ K) :
    GSTNavigationWitness (4 ^ K) := by
  obtain ⟨p, hp, hc⟩ :=
    (show ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (digit3 (4 ^ K) p) from hClimb) K hK
  obtain ⟨hd, hC⟩ := (op114_n7_happy_cell_iff_gate (4 ^ K) p).1 hc
  cases hC with
  | inl h => exact gstNavigationWitness_of_digit_carry_zero (4 ^ K) p hd h
  | inr h => exact gstNavigationWitness_of_digit_carry_three (4 ^ K) p hd h

/-- **THE CLIMB PAYS THE PRODUCT-SPACE STATEMENT FROM `a = 8`**: under the climb no power `4^(a-1)` with `a ≥ 8`
is two-wave bad (the upper wave alone already carries a gate).  LABEL: NEW. -/
theorem op114_n7_no_bad_trace_of_climb (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) (a : Nat) (ha : 8 ≤ a) :
    ¬ GSTTwoWaveBadTrace (4 ^ (a - 1)) := by
  have ha1 : 1 ≤ a := by omega
  exact (op114_n7_no_bad_trace_iff_witness_pair a ha1).2 (Or.inr (op114_n7_witness_of_climb hClimb a ha))

/-- **The exact implication that HOLDS for the target**: the product-space statement on consecutive powers gives the
digit two of every power in its range.  LABEL: NEW (composition of §1). -/
theorem op114_n7_target_of_two_wave_statement
    (h : ∀ a : Nat, 5 ≤ a → ¬ GSTTwoWaveBadTrace (4 ^ (a - 1))) : ∀ a : Nat, 5 ≤ a → hasTernaryTwo (4 ^ a) = true :=
  fun a ha => op114_n7_no_bad_trace_forces_digit_two a (by omega) (h a ha)

/-- **The implication that DOES NOT HOLD (pure logic)**: the product-space statement only forbids two CONSECUTIVE
gate-free powers; a witness pattern that alternates satisfies it while failing the climb's demand that EVERY power
owns a gate.  LABEL: NEW, kernel-decided on the pattern `K ↦ K % 2 = 1`. -/
theorem op114_n7_alternation_gap :
    ∃ w : Nat → Prop, (∀ a : Nat, 8 ≤ a → w (a - 1) ∨ w a) ∧ ¬ ∀ K : Nat, 8 ≤ K → w K := by
  refine ⟨fun K => K % 2 = 1, ?_, ?_⟩
  · intro a ha
    show (a - 1) % 2 = 1 ∨ a % 2 = 1
    have hpar : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hpar with h | h
    · left; omega
    · right; exact h
  · intro h
    have h8 : (8:Nat) % 2 = 1 := h 8 (by decide)
    omega

/-- **The alternation is REALIZED by the powers below the floor**: `4^6` and `4^8` own a Happy Gate, `4^7` owns none
at any row; so the product-space statement holds at `a = 7` and `a = 8` while the pair demand fails at `K = 7`.
LABEL: NEW, kernel-decided (`4^6 = 12121201₃`, `4^8`, `4^7 = 211110211₃`). -/
theorem op114_n7_alternation_at_seven :
    ¬ GSTTwoWaveBadTrace (4 ^ 6) ∧ ¬ GSTTwoWaveBadTrace (4 ^ 7) ∧ ¬ GSTNavigationWitness (4 ^ 7) := by
  refine ⟨?_, ?_, op114_n7_pow_seven_no_gate⟩
  · exact op114_n7_no_two_wave_bad_of_witness (4 ^ 6) (op114_n7_witness_of_pow_six)
  · exact op114_n7_no_two_wave_bad_of_upper_witness (4 ^ 7) (op114_n7_witness_of_pow_eight)

/-- **THE ONE-WAVE STATEMENT AT THE NEXT POWER DOES NOT GIVE THE PAIR AT THIS POWER**: `4^8` is witnessed (row 4,
carry 0) and `4^7` has no Happy Gate at any row.  The lift of §1 runs from the lower wave to the upper wave only.
LABEL: NEW, kernel-decided. -/
theorem op114_n7_next_power_witness_not_pair :
    GSTNavigationWitness (4 ^ 8) ∧ ¬ GSTNavigationWitness (4 ^ 7) :=
  ⟨op114_n7_witness_of_pow_eight, op114_n7_pow_seven_no_gate⟩

/-- **The target does not give the climb**: `4^7` owns a digit two (row 2, carry 1) and no Happy Gate at any row.
LABEL: RESTATEMENT of the content of `no_happy_row_at_seven` (GSTClimbTruthValue L110) in the monolith's vocabulary,
proved here from scratch. -/
theorem op114_n7_digit_without_pair :
    hasTernaryTwo (4 ^ 7) = true ∧ ¬ GSTNavigationWitness (4 ^ 7) ∧
      ¬ ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 7) p) (digit3 (4 ^ 7) p) := by
  refine ⟨hasTernaryTwo_of_digit (4 ^ 7) 2 (by decide : gstDigit (4 ^ 7) 2 = 2), op114_n7_pow_seven_no_gate, ?_⟩
  intro hc
  obtain ⟨p, hp, hcell⟩ := hc
  obtain ⟨hd, hC⟩ := (op114_n7_happy_cell_iff_gate (4 ^ 7) p).1 hcell
  cases hC with
  | inl h => exact op114_n7_pow_seven_no_gate (gstNavigationWitness_of_digit_carry_zero (4 ^ 7) p hd h)
  | inr h => exact op114_n7_pow_seven_no_gate (gstNavigationWitness_of_digit_carry_three (4 ^ 7) p hd h)

/-- What the overlap gives for the climb's row floor: a gate of the LOWER power at a row ≥ 3 lifts to a digit two of
the upper power at the same row, with the gate-or-cascade alternative of §1.  LABEL: RESTATEMENT of L4940 at row ≥ 3. -/
theorem op114_n7_climb_lifts_digit (K : Nat) (hK : 1 ≤ K) (p : Nat) (hp : 3 ≤ p)
    (hgate : gstDigit (4 ^ (K - 1)) p = 2 ∧ (gstCarry (4 ^ (K - 1)) p = 0 ∨ gstCarry (4 ^ (K - 1)) p = 3)) :
    (gstDigit (4 ^ K) p = 2 ∧ (gstCarry (4 ^ K) p = 0 ∨ gstCarry (4 ^ K) p = 3)) ∨
      (gstDigit (4 ^ K) p = 2 ∧ (gstCarry (4 ^ K) p = 1 ∨ gstCarry (4 ^ K) p = 2) ∧ gstCarry (4 ^ K) (p + 1) = 3) :=
  op114_n7_overlap_gate_or_cascade K hK p (by omega) hgate.1 hgate.2

/-- In the pure branch the climb transports from `K-1` to `K` at the same row ≥ 3.  LABEL: NEW. -/
theorem op114_n7_climb_transports_of_pure (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) (K : Nat) (hK : 9 ≤ K)
    (hpure : ∀ p : Nat, 3 ≤ p → gstDigit (4 ^ (K - 1)) p = 2 → gstCarry (4 ^ K) p = 0 ∨ gstCarry (4 ^ K) p = 3) :
    ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (digit3 (4 ^ K) p) := by
  obtain ⟨p, hp, hc⟩ :=
    (show ∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (digit3 (4 ^ K) p) from hClimb)
      (K - 1) (by omega)
  obtain ⟨hd, hC⟩ := (op114_n7_happy_cell_iff_gate (4 ^ (K - 1)) p).1 hc
  rcases op114_n7_overlap_gate_or_cascade K (by omega) p (by omega) hd hC with pure | cascade
  · exact ⟨p, hp, (op114_n7_happy_cell_iff_gate (4 ^ K) p).2 pure⟩
  · have hc := hpure p hp hd
    omega

/-! ## §5 Kernel-decided climb base: the climb holds for 8 ≤ K ≤ 30 (exhibited gate rows) -/

/-- Climb at `K = 8`: the Happy Gate (kernel-decided) at row 4.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_8 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 8) p) (digit3 (4 ^ 8) p) :=
  ⟨4, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 9`: the Happy Gate (kernel-decided) at row 7.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_9 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 9) p) (digit3 (4 ^ 9) p) :=
  ⟨7, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 10`: the Happy Gate (kernel-decided) at row 10.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_10 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 10) p) (digit3 (4 ^ 10) p) :=
  ⟨10, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 11`: the Happy Gate (kernel-decided) at row 10.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_11 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 11) p) (digit3 (4 ^ 11) p) :=
  ⟨10, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 12`: the Happy Gate (kernel-decided) at row 10.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_12 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 12) p) (digit3 (4 ^ 12) p) :=
  ⟨10, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 13`: the Happy Gate (kernel-decided) at row 14.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_13 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 13) p) (digit3 (4 ^ 13) p) :=
  ⟨14, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 14`: the Happy Gate (kernel-decided) at row 3.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_14 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 14) p) (digit3 (4 ^ 14) p) :=
  ⟨3, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 15`: the Happy Gate (kernel-decided) at row 8.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_15 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 15) p) (digit3 (4 ^ 15) p) :=
  ⟨8, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 16`: the Happy Gate (kernel-decided) at row 8.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_16 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 16) p) (digit3 (4 ^ 16) p) :=
  ⟨8, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 17`: the Happy Gate (kernel-decided) at row 11.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_17 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 17) p) (digit3 (4 ^ 17) p) :=
  ⟨11, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 18`: the Happy Gate (kernel-decided) at row 3.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_18 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 18) p) (digit3 (4 ^ 18) p) :=
  ⟨3, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 19`: the Happy Gate (kernel-decided) at row 3.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_19 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 19) p) (digit3 (4 ^ 19) p) :=
  ⟨3, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 20`: the Happy Gate (kernel-decided) at row 4.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_20 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 20) p) (digit3 (4 ^ 20) p) :=
  ⟨4, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 21`: the Happy Gate (kernel-decided) at row 5.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_21 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 21) p) (digit3 (4 ^ 21) p) :=
  ⟨5, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 22`: the Happy Gate (kernel-decided) at row 6.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_22 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 22) p) (digit3 (4 ^ 22) p) :=
  ⟨6, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 23`: the Happy Gate (kernel-decided) at row 6.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_23 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 23) p) (digit3 (4 ^ 23) p) :=
  ⟨6, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 24`: the Happy Gate (kernel-decided) at row 6.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_24 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 24) p) (digit3 (4 ^ 24) p) :=
  ⟨6, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 25`: the Happy Gate (kernel-decided) at row 3.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_25 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 25) p) (digit3 (4 ^ 25) p) :=
  ⟨3, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 26`: the Happy Gate (kernel-decided) at row 12.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_26 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 26) p) (digit3 (4 ^ 26) p) :=
  ⟨12, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 27`: the Happy Gate (kernel-decided) at row 11.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_27 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 27) p) (digit3 (4 ^ 27) p) :=
  ⟨11, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 28`: the Happy Gate (kernel-decided) at row 11.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_28 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 28) p) (digit3 (4 ^ 28) p) :=
  ⟨11, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 29`: the Happy Gate (kernel-decided) at row 10.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_29 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 29) p) (digit3 (4 ^ 29) p) :=
  ⟨10, by decide, by unfold HappyCell; decide⟩

/-- Climb at `K = 30`: the Happy Gate (kernel-decided) at row 6.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_30 : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ 30) p) (digit3 (4 ^ 30) p) :=
  ⟨6, by decide, by unfold HappyCell; decide⟩

/-- **THE CLIMB HOLDS FOR 8 ≤ K ≤ 30**, by kernel computation (one exhibited gate row per exponent).  A finite
fact; it is not the climb.  LABEL: NEW, kernel-decided. -/
theorem op114_n7_climb_base_8_30 :
    ∀ K : Nat, 8 ≤ K → K ≤ 30 → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (digit3 (4 ^ K) p) := by
  intro K hlo hhi
  have hd : K = 8 ∨ K = 9 ∨ K = 10 ∨ K = 11 ∨ K = 12 ∨ K = 13 ∨ K = 14 ∨ K = 15 ∨ K = 16 ∨ K = 17 ∨ K = 18 ∨ K = 19 ∨ K = 20 ∨ K = 21 ∨ K = 22 ∨ K = 23 ∨ K = 24 ∨ K = 25 ∨ K = 26 ∨ K = 27 ∨ K = 28 ∨ K = 29 ∨ K = 30 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact op114_n7_climb_base_8
  · exact op114_n7_climb_base_9
  · exact op114_n7_climb_base_10
  · exact op114_n7_climb_base_11
  · exact op114_n7_climb_base_12
  · exact op114_n7_climb_base_13
  · exact op114_n7_climb_base_14
  · exact op114_n7_climb_base_15
  · exact op114_n7_climb_base_16
  · exact op114_n7_climb_base_17
  · exact op114_n7_climb_base_18
  · exact op114_n7_climb_base_19
  · exact op114_n7_climb_base_20
  · exact op114_n7_climb_base_21
  · exact op114_n7_climb_base_22
  · exact op114_n7_climb_base_23
  · exact op114_n7_climb_base_24
  · exact op114_n7_climb_base_25
  · exact op114_n7_climb_base_26
  · exact op114_n7_climb_base_27
  · exact op114_n7_climb_base_28
  · exact op114_n7_climb_base_29
  · exact op114_n7_climb_base_30


/-! ## §6 The finite-row survivor counts of the two spaces (kernel-decided) -/

/- The two-wave counts are MY5's `bₙ := my5B n` (streams of length n accepted by the product automaton from the NULL
pair, L616); the one-wave counts are `aₙ := my5A n` (L612). -/

/-- **TWO-WAVE BAD ⊂ ONE-WAVE BAD AT EVERY ROW, counted**: `bₙ ≤ aₙ` for every n; strictly from n = 3.
LABEL: RESTATEMENT of `my5_thin` L703 and `my5_thin_strict` L778. -/
theorem op114_n7_thin (n : Nat) : my5B n ≤ my5A n := my5_thin n

theorem op114_n7_thin_strict (n : Nat) (hn : 3 ≤ n) : my5B n < my5A n := my5_thin_strict n hn

/-- **The strictness witness at row 3**: `13 = 111₃` is one-wave bad through every row while its second wave
`52 = 1221₃` meets the Happy Gate `(3, 2)` at row 2.  LABEL: RESTATEMENT of MY5 §6 (L720–L787). -/
theorem op114_n7_witness_thirteen : GSTCompleteBadTrace 13 ∧ ¬ GSTTwoWaveBadTrace 13 := by
  refine ⟨fun j => ?_, fun h => ?_⟩
  · rcases Nat.lt_or_ge j 3 with hj | hj
    · have hd : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hd with rfl | rfl | rfl
      · unfold GSTBadPair; decide
      · unfold GSTBadPair; decide
      · unfold GSTBadPair; decide
    · exact op114_n7_bad_pair_of_length 13 3 j (by decide) hj
  · have h2 : gstDigit (4 * 13) 2 = 2 ∧ gstCarry (4 * 13) 2 = 3 := by decide
    exact op114_n7_no_two_wave_bad_of_upper_witness 13
      ⟨2, h2.1, Or.inl (gstSpaceAt_of_carry_three (4 * 13) 2 h2.2)⟩ h

/- The two-wave counts through row 24 (MY5's table through 12, then the exact recursion of L953).
LABEL: RESTATEMENT of `my5_b_table` L1032 + NEW rows 13..24. -/
/-- `b12 = 15840` (two-wave survivor count at row 12).  LABEL: NEW (the recursion L953 on the table L1032). -/
theorem op114_n7_b12 : my5B 12 = 15840 := by
  have t := my5_b_table
  have r7 := my5_b_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 3 : Nat) = 10 from rfl, show (7 + 4 : Nat) = 11 from rfl, show (7 + 5 : Nat) = 12 from rfl, show (7 + 6 : Nat) = 13 from rfl] at r7
  have r8 := my5_b_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 3 : Nat) = 11 from rfl, show (8 + 4 : Nat) = 12 from rfl, show (8 + 5 : Nat) = 13 from rfl, show (8 + 6 : Nat) = 14 from rfl] at r8
  have r9 := my5_b_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 3 : Nat) = 12 from rfl, show (9 + 4 : Nat) = 13 from rfl, show (9 + 5 : Nat) = 14 from rfl, show (9 + 6 : Nat) = 15 from rfl] at r9
  have r10 := my5_b_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 3 : Nat) = 13 from rfl, show (10 + 4 : Nat) = 14 from rfl, show (10 + 5 : Nat) = 15 from rfl, show (10 + 6 : Nat) = 16 from rfl] at r10
  have r11 := my5_b_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 3 : Nat) = 14 from rfl, show (11 + 4 : Nat) = 15 from rfl, show (11 + 5 : Nat) = 16 from rfl, show (11 + 6 : Nat) = 17 from rfl] at r11
  have r12 := my5_b_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 3 : Nat) = 15 from rfl, show (12 + 4 : Nat) = 16 from rfl, show (12 + 5 : Nat) = 17 from rfl, show (12 + 6 : Nat) = 18 from rfl] at r12
  have r13 := my5_b_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 3 : Nat) = 16 from rfl, show (13 + 4 : Nat) = 17 from rfl, show (13 + 5 : Nat) = 18 from rfl, show (13 + 6 : Nat) = 19 from rfl] at r13
  have r14 := my5_b_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 3 : Nat) = 17 from rfl, show (14 + 4 : Nat) = 18 from rfl, show (14 + 5 : Nat) = 19 from rfl, show (14 + 6 : Nat) = 20 from rfl] at r14
  have r15 := my5_b_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 3 : Nat) = 18 from rfl, show (15 + 4 : Nat) = 19 from rfl, show (15 + 5 : Nat) = 20 from rfl, show (15 + 6 : Nat) = 21 from rfl] at r15
  have r16 := my5_b_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 3 : Nat) = 19 from rfl, show (16 + 4 : Nat) = 20 from rfl, show (16 + 5 : Nat) = 21 from rfl, show (16 + 6 : Nat) = 22 from rfl] at r16
  have r17 := my5_b_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 3 : Nat) = 20 from rfl, show (17 + 4 : Nat) = 21 from rfl, show (17 + 5 : Nat) = 22 from rfl, show (17 + 6 : Nat) = 23 from rfl] at r17
  have r18 := my5_b_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 3 : Nat) = 21 from rfl, show (18 + 4 : Nat) = 22 from rfl, show (18 + 5 : Nat) = 23 from rfl, show (18 + 6 : Nat) = 24 from rfl] at r18
  omega

/-- `b13 = 35431` (two-wave survivor count at row 13).  LABEL: NEW (the recursion L953 on the table L1032). -/
theorem op114_n7_b13 : my5B 13 = 35431 := by
  have t := my5_b_table
  have r7 := my5_b_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 3 : Nat) = 10 from rfl, show (7 + 4 : Nat) = 11 from rfl, show (7 + 5 : Nat) = 12 from rfl, show (7 + 6 : Nat) = 13 from rfl] at r7
  have r8 := my5_b_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 3 : Nat) = 11 from rfl, show (8 + 4 : Nat) = 12 from rfl, show (8 + 5 : Nat) = 13 from rfl, show (8 + 6 : Nat) = 14 from rfl] at r8
  have r9 := my5_b_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 3 : Nat) = 12 from rfl, show (9 + 4 : Nat) = 13 from rfl, show (9 + 5 : Nat) = 14 from rfl, show (9 + 6 : Nat) = 15 from rfl] at r9
  have r10 := my5_b_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 3 : Nat) = 13 from rfl, show (10 + 4 : Nat) = 14 from rfl, show (10 + 5 : Nat) = 15 from rfl, show (10 + 6 : Nat) = 16 from rfl] at r10
  have r11 := my5_b_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 3 : Nat) = 14 from rfl, show (11 + 4 : Nat) = 15 from rfl, show (11 + 5 : Nat) = 16 from rfl, show (11 + 6 : Nat) = 17 from rfl] at r11
  have r12 := my5_b_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 3 : Nat) = 15 from rfl, show (12 + 4 : Nat) = 16 from rfl, show (12 + 5 : Nat) = 17 from rfl, show (12 + 6 : Nat) = 18 from rfl] at r12
  have r13 := my5_b_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 3 : Nat) = 16 from rfl, show (13 + 4 : Nat) = 17 from rfl, show (13 + 5 : Nat) = 18 from rfl, show (13 + 6 : Nat) = 19 from rfl] at r13
  have r14 := my5_b_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 3 : Nat) = 17 from rfl, show (14 + 4 : Nat) = 18 from rfl, show (14 + 5 : Nat) = 19 from rfl, show (14 + 6 : Nat) = 20 from rfl] at r14
  have r15 := my5_b_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 3 : Nat) = 18 from rfl, show (15 + 4 : Nat) = 19 from rfl, show (15 + 5 : Nat) = 20 from rfl, show (15 + 6 : Nat) = 21 from rfl] at r15
  have r16 := my5_b_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 3 : Nat) = 19 from rfl, show (16 + 4 : Nat) = 20 from rfl, show (16 + 5 : Nat) = 21 from rfl, show (16 + 6 : Nat) = 22 from rfl] at r16
  have r17 := my5_b_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 3 : Nat) = 20 from rfl, show (17 + 4 : Nat) = 21 from rfl, show (17 + 5 : Nat) = 22 from rfl, show (17 + 6 : Nat) = 23 from rfl] at r17
  have r18 := my5_b_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 3 : Nat) = 21 from rfl, show (18 + 4 : Nat) = 22 from rfl, show (18 + 5 : Nat) = 23 from rfl, show (18 + 6 : Nat) = 24 from rfl] at r18
  omega

/-- `b14 = 79256` (two-wave survivor count at row 14).  LABEL: NEW (the recursion L953 on the table L1032). -/
theorem op114_n7_b14 : my5B 14 = 79256 := by
  have t := my5_b_table
  have r7 := my5_b_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 3 : Nat) = 10 from rfl, show (7 + 4 : Nat) = 11 from rfl, show (7 + 5 : Nat) = 12 from rfl, show (7 + 6 : Nat) = 13 from rfl] at r7
  have r8 := my5_b_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 3 : Nat) = 11 from rfl, show (8 + 4 : Nat) = 12 from rfl, show (8 + 5 : Nat) = 13 from rfl, show (8 + 6 : Nat) = 14 from rfl] at r8
  have r9 := my5_b_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 3 : Nat) = 12 from rfl, show (9 + 4 : Nat) = 13 from rfl, show (9 + 5 : Nat) = 14 from rfl, show (9 + 6 : Nat) = 15 from rfl] at r9
  have r10 := my5_b_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 3 : Nat) = 13 from rfl, show (10 + 4 : Nat) = 14 from rfl, show (10 + 5 : Nat) = 15 from rfl, show (10 + 6 : Nat) = 16 from rfl] at r10
  have r11 := my5_b_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 3 : Nat) = 14 from rfl, show (11 + 4 : Nat) = 15 from rfl, show (11 + 5 : Nat) = 16 from rfl, show (11 + 6 : Nat) = 17 from rfl] at r11
  have r12 := my5_b_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 3 : Nat) = 15 from rfl, show (12 + 4 : Nat) = 16 from rfl, show (12 + 5 : Nat) = 17 from rfl, show (12 + 6 : Nat) = 18 from rfl] at r12
  have r13 := my5_b_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 3 : Nat) = 16 from rfl, show (13 + 4 : Nat) = 17 from rfl, show (13 + 5 : Nat) = 18 from rfl, show (13 + 6 : Nat) = 19 from rfl] at r13
  have r14 := my5_b_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 3 : Nat) = 17 from rfl, show (14 + 4 : Nat) = 18 from rfl, show (14 + 5 : Nat) = 19 from rfl, show (14 + 6 : Nat) = 20 from rfl] at r14
  have r15 := my5_b_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 3 : Nat) = 18 from rfl, show (15 + 4 : Nat) = 19 from rfl, show (15 + 5 : Nat) = 20 from rfl, show (15 + 6 : Nat) = 21 from rfl] at r15
  have r16 := my5_b_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 3 : Nat) = 19 from rfl, show (16 + 4 : Nat) = 20 from rfl, show (16 + 5 : Nat) = 21 from rfl, show (16 + 6 : Nat) = 22 from rfl] at r16
  have r17 := my5_b_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 3 : Nat) = 20 from rfl, show (17 + 4 : Nat) = 21 from rfl, show (17 + 5 : Nat) = 22 from rfl, show (17 + 6 : Nat) = 23 from rfl] at r17
  have r18 := my5_b_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 3 : Nat) = 21 from rfl, show (18 + 4 : Nat) = 22 from rfl, show (18 + 5 : Nat) = 23 from rfl, show (18 + 6 : Nat) = 24 from rfl] at r18
  omega

/-- `b15 = 177275` (two-wave survivor count at row 15).  LABEL: NEW (the recursion L953 on the table L1032). -/
theorem op114_n7_b15 : my5B 15 = 177275 := by
  have t := my5_b_table
  have r7 := my5_b_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 3 : Nat) = 10 from rfl, show (7 + 4 : Nat) = 11 from rfl, show (7 + 5 : Nat) = 12 from rfl, show (7 + 6 : Nat) = 13 from rfl] at r7
  have r8 := my5_b_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 3 : Nat) = 11 from rfl, show (8 + 4 : Nat) = 12 from rfl, show (8 + 5 : Nat) = 13 from rfl, show (8 + 6 : Nat) = 14 from rfl] at r8
  have r9 := my5_b_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 3 : Nat) = 12 from rfl, show (9 + 4 : Nat) = 13 from rfl, show (9 + 5 : Nat) = 14 from rfl, show (9 + 6 : Nat) = 15 from rfl] at r9
  have r10 := my5_b_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 3 : Nat) = 13 from rfl, show (10 + 4 : Nat) = 14 from rfl, show (10 + 5 : Nat) = 15 from rfl, show (10 + 6 : Nat) = 16 from rfl] at r10
  have r11 := my5_b_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 3 : Nat) = 14 from rfl, show (11 + 4 : Nat) = 15 from rfl, show (11 + 5 : Nat) = 16 from rfl, show (11 + 6 : Nat) = 17 from rfl] at r11
  have r12 := my5_b_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 3 : Nat) = 15 from rfl, show (12 + 4 : Nat) = 16 from rfl, show (12 + 5 : Nat) = 17 from rfl, show (12 + 6 : Nat) = 18 from rfl] at r12
  have r13 := my5_b_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 3 : Nat) = 16 from rfl, show (13 + 4 : Nat) = 17 from rfl, show (13 + 5 : Nat) = 18 from rfl, show (13 + 6 : Nat) = 19 from rfl] at r13
  have r14 := my5_b_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 3 : Nat) = 17 from rfl, show (14 + 4 : Nat) = 18 from rfl, show (14 + 5 : Nat) = 19 from rfl, show (14 + 6 : Nat) = 20 from rfl] at r14
  have r15 := my5_b_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 3 : Nat) = 18 from rfl, show (15 + 4 : Nat) = 19 from rfl, show (15 + 5 : Nat) = 20 from rfl, show (15 + 6 : Nat) = 21 from rfl] at r15
  have r16 := my5_b_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 3 : Nat) = 19 from rfl, show (16 + 4 : Nat) = 20 from rfl, show (16 + 5 : Nat) = 21 from rfl, show (16 + 6 : Nat) = 22 from rfl] at r16
  have r17 := my5_b_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 3 : Nat) = 20 from rfl, show (17 + 4 : Nat) = 21 from rfl, show (17 + 5 : Nat) = 22 from rfl, show (17 + 6 : Nat) = 23 from rfl] at r17
  have r18 := my5_b_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 3 : Nat) = 21 from rfl, show (18 + 4 : Nat) = 22 from rfl, show (18 + 5 : Nat) = 23 from rfl, show (18 + 6 : Nat) = 24 from rfl] at r18
  omega

/-- `b16 = 396524` (two-wave survivor count at row 16).  LABEL: NEW (the recursion L953 on the table L1032). -/
theorem op114_n7_b16 : my5B 16 = 396524 := by
  have t := my5_b_table
  have r7 := my5_b_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 3 : Nat) = 10 from rfl, show (7 + 4 : Nat) = 11 from rfl, show (7 + 5 : Nat) = 12 from rfl, show (7 + 6 : Nat) = 13 from rfl] at r7
  have r8 := my5_b_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 3 : Nat) = 11 from rfl, show (8 + 4 : Nat) = 12 from rfl, show (8 + 5 : Nat) = 13 from rfl, show (8 + 6 : Nat) = 14 from rfl] at r8
  have r9 := my5_b_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 3 : Nat) = 12 from rfl, show (9 + 4 : Nat) = 13 from rfl, show (9 + 5 : Nat) = 14 from rfl, show (9 + 6 : Nat) = 15 from rfl] at r9
  have r10 := my5_b_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 3 : Nat) = 13 from rfl, show (10 + 4 : Nat) = 14 from rfl, show (10 + 5 : Nat) = 15 from rfl, show (10 + 6 : Nat) = 16 from rfl] at r10
  have r11 := my5_b_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 3 : Nat) = 14 from rfl, show (11 + 4 : Nat) = 15 from rfl, show (11 + 5 : Nat) = 16 from rfl, show (11 + 6 : Nat) = 17 from rfl] at r11
  have r12 := my5_b_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 3 : Nat) = 15 from rfl, show (12 + 4 : Nat) = 16 from rfl, show (12 + 5 : Nat) = 17 from rfl, show (12 + 6 : Nat) = 18 from rfl] at r12
  have r13 := my5_b_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 3 : Nat) = 16 from rfl, show (13 + 4 : Nat) = 17 from rfl, show (13 + 5 : Nat) = 18 from rfl, show (13 + 6 : Nat) = 19 from rfl] at r13
  have r14 := my5_b_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 3 : Nat) = 17 from rfl, show (14 + 4 : Nat) = 18 from rfl, show (14 + 5 : Nat) = 19 from rfl, show (14 + 6 : Nat) = 20 from rfl] at r14
  have r15 := my5_b_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 3 : Nat) = 18 from rfl, show (15 + 4 : Nat) = 19 from rfl, show (15 + 5 : Nat) = 20 from rfl, show (15 + 6 : Nat) = 21 from rfl] at r15
  have r16 := my5_b_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 3 : Nat) = 19 from rfl, show (16 + 4 : Nat) = 20 from rfl, show (16 + 5 : Nat) = 21 from rfl, show (16 + 6 : Nat) = 22 from rfl] at r16
  have r17 := my5_b_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 3 : Nat) = 20 from rfl, show (17 + 4 : Nat) = 21 from rfl, show (17 + 5 : Nat) = 22 from rfl, show (17 + 6 : Nat) = 23 from rfl] at r17
  have r18 := my5_b_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 3 : Nat) = 21 from rfl, show (18 + 4 : Nat) = 22 from rfl, show (18 + 5 : Nat) = 23 from rfl, show (18 + 6 : Nat) = 24 from rfl] at r18
  omega

/-- `b17 = 886910` (two-wave survivor count at row 17).  LABEL: NEW (the recursion L953 on the table L1032). -/
theorem op114_n7_b17 : my5B 17 = 886910 := by
  have t := my5_b_table
  have r7 := my5_b_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 3 : Nat) = 10 from rfl, show (7 + 4 : Nat) = 11 from rfl, show (7 + 5 : Nat) = 12 from rfl, show (7 + 6 : Nat) = 13 from rfl] at r7
  have r8 := my5_b_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 3 : Nat) = 11 from rfl, show (8 + 4 : Nat) = 12 from rfl, show (8 + 5 : Nat) = 13 from rfl, show (8 + 6 : Nat) = 14 from rfl] at r8
  have r9 := my5_b_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 3 : Nat) = 12 from rfl, show (9 + 4 : Nat) = 13 from rfl, show (9 + 5 : Nat) = 14 from rfl, show (9 + 6 : Nat) = 15 from rfl] at r9
  have r10 := my5_b_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 3 : Nat) = 13 from rfl, show (10 + 4 : Nat) = 14 from rfl, show (10 + 5 : Nat) = 15 from rfl, show (10 + 6 : Nat) = 16 from rfl] at r10
  have r11 := my5_b_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 3 : Nat) = 14 from rfl, show (11 + 4 : Nat) = 15 from rfl, show (11 + 5 : Nat) = 16 from rfl, show (11 + 6 : Nat) = 17 from rfl] at r11
  have r12 := my5_b_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 3 : Nat) = 15 from rfl, show (12 + 4 : Nat) = 16 from rfl, show (12 + 5 : Nat) = 17 from rfl, show (12 + 6 : Nat) = 18 from rfl] at r12
  have r13 := my5_b_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 3 : Nat) = 16 from rfl, show (13 + 4 : Nat) = 17 from rfl, show (13 + 5 : Nat) = 18 from rfl, show (13 + 6 : Nat) = 19 from rfl] at r13
  have r14 := my5_b_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 3 : Nat) = 17 from rfl, show (14 + 4 : Nat) = 18 from rfl, show (14 + 5 : Nat) = 19 from rfl, show (14 + 6 : Nat) = 20 from rfl] at r14
  have r15 := my5_b_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 3 : Nat) = 18 from rfl, show (15 + 4 : Nat) = 19 from rfl, show (15 + 5 : Nat) = 20 from rfl, show (15 + 6 : Nat) = 21 from rfl] at r15
  have r16 := my5_b_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 3 : Nat) = 19 from rfl, show (16 + 4 : Nat) = 20 from rfl, show (16 + 5 : Nat) = 21 from rfl, show (16 + 6 : Nat) = 22 from rfl] at r16
  have r17 := my5_b_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 3 : Nat) = 20 from rfl, show (17 + 4 : Nat) = 21 from rfl, show (17 + 5 : Nat) = 22 from rfl, show (17 + 6 : Nat) = 23 from rfl] at r17
  have r18 := my5_b_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 3 : Nat) = 21 from rfl, show (18 + 4 : Nat) = 22 from rfl, show (18 + 5 : Nat) = 23 from rfl, show (18 + 6 : Nat) = 24 from rfl] at r18
  omega

/-- `b18 = 1983772` (two-wave survivor count at row 18).  LABEL: NEW (the recursion L953 on the table L1032). -/
theorem op114_n7_b18 : my5B 18 = 1983772 := by
  have t := my5_b_table
  have r7 := my5_b_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 3 : Nat) = 10 from rfl, show (7 + 4 : Nat) = 11 from rfl, show (7 + 5 : Nat) = 12 from rfl, show (7 + 6 : Nat) = 13 from rfl] at r7
  have r8 := my5_b_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 3 : Nat) = 11 from rfl, show (8 + 4 : Nat) = 12 from rfl, show (8 + 5 : Nat) = 13 from rfl, show (8 + 6 : Nat) = 14 from rfl] at r8
  have r9 := my5_b_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 3 : Nat) = 12 from rfl, show (9 + 4 : Nat) = 13 from rfl, show (9 + 5 : Nat) = 14 from rfl, show (9 + 6 : Nat) = 15 from rfl] at r9
  have r10 := my5_b_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 3 : Nat) = 13 from rfl, show (10 + 4 : Nat) = 14 from rfl, show (10 + 5 : Nat) = 15 from rfl, show (10 + 6 : Nat) = 16 from rfl] at r10
  have r11 := my5_b_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 3 : Nat) = 14 from rfl, show (11 + 4 : Nat) = 15 from rfl, show (11 + 5 : Nat) = 16 from rfl, show (11 + 6 : Nat) = 17 from rfl] at r11
  have r12 := my5_b_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 3 : Nat) = 15 from rfl, show (12 + 4 : Nat) = 16 from rfl, show (12 + 5 : Nat) = 17 from rfl, show (12 + 6 : Nat) = 18 from rfl] at r12
  have r13 := my5_b_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 3 : Nat) = 16 from rfl, show (13 + 4 : Nat) = 17 from rfl, show (13 + 5 : Nat) = 18 from rfl, show (13 + 6 : Nat) = 19 from rfl] at r13
  have r14 := my5_b_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 3 : Nat) = 17 from rfl, show (14 + 4 : Nat) = 18 from rfl, show (14 + 5 : Nat) = 19 from rfl, show (14 + 6 : Nat) = 20 from rfl] at r14
  have r15 := my5_b_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 3 : Nat) = 18 from rfl, show (15 + 4 : Nat) = 19 from rfl, show (15 + 5 : Nat) = 20 from rfl, show (15 + 6 : Nat) = 21 from rfl] at r15
  have r16 := my5_b_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 3 : Nat) = 19 from rfl, show (16 + 4 : Nat) = 20 from rfl, show (16 + 5 : Nat) = 21 from rfl, show (16 + 6 : Nat) = 22 from rfl] at r16
  have r17 := my5_b_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 3 : Nat) = 20 from rfl, show (17 + 4 : Nat) = 21 from rfl, show (17 + 5 : Nat) = 22 from rfl, show (17 + 6 : Nat) = 23 from rfl] at r17
  have r18 := my5_b_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 3 : Nat) = 21 from rfl, show (18 + 4 : Nat) = 22 from rfl, show (18 + 5 : Nat) = 23 from rfl, show (18 + 6 : Nat) = 24 from rfl] at r18
  omega

/-- `b19 = 4437105` (two-wave survivor count at row 19).  LABEL: NEW (the recursion L953 on the table L1032). -/
theorem op114_n7_b19 : my5B 19 = 4437105 := by
  have t := my5_b_table
  have r7 := my5_b_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 3 : Nat) = 10 from rfl, show (7 + 4 : Nat) = 11 from rfl, show (7 + 5 : Nat) = 12 from rfl, show (7 + 6 : Nat) = 13 from rfl] at r7
  have r8 := my5_b_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 3 : Nat) = 11 from rfl, show (8 + 4 : Nat) = 12 from rfl, show (8 + 5 : Nat) = 13 from rfl, show (8 + 6 : Nat) = 14 from rfl] at r8
  have r9 := my5_b_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 3 : Nat) = 12 from rfl, show (9 + 4 : Nat) = 13 from rfl, show (9 + 5 : Nat) = 14 from rfl, show (9 + 6 : Nat) = 15 from rfl] at r9
  have r10 := my5_b_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 3 : Nat) = 13 from rfl, show (10 + 4 : Nat) = 14 from rfl, show (10 + 5 : Nat) = 15 from rfl, show (10 + 6 : Nat) = 16 from rfl] at r10
  have r11 := my5_b_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 3 : Nat) = 14 from rfl, show (11 + 4 : Nat) = 15 from rfl, show (11 + 5 : Nat) = 16 from rfl, show (11 + 6 : Nat) = 17 from rfl] at r11
  have r12 := my5_b_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 3 : Nat) = 15 from rfl, show (12 + 4 : Nat) = 16 from rfl, show (12 + 5 : Nat) = 17 from rfl, show (12 + 6 : Nat) = 18 from rfl] at r12
  have r13 := my5_b_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 3 : Nat) = 16 from rfl, show (13 + 4 : Nat) = 17 from rfl, show (13 + 5 : Nat) = 18 from rfl, show (13 + 6 : Nat) = 19 from rfl] at r13
  have r14 := my5_b_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 3 : Nat) = 17 from rfl, show (14 + 4 : Nat) = 18 from rfl, show (14 + 5 : Nat) = 19 from rfl, show (14 + 6 : Nat) = 20 from rfl] at r14
  have r15 := my5_b_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 3 : Nat) = 18 from rfl, show (15 + 4 : Nat) = 19 from rfl, show (15 + 5 : Nat) = 20 from rfl, show (15 + 6 : Nat) = 21 from rfl] at r15
  have r16 := my5_b_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 3 : Nat) = 19 from rfl, show (16 + 4 : Nat) = 20 from rfl, show (16 + 5 : Nat) = 21 from rfl, show (16 + 6 : Nat) = 22 from rfl] at r16
  have r17 := my5_b_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 3 : Nat) = 20 from rfl, show (17 + 4 : Nat) = 21 from rfl, show (17 + 5 : Nat) = 22 from rfl, show (17 + 6 : Nat) = 23 from rfl] at r17
  have r18 := my5_b_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 3 : Nat) = 21 from rfl, show (18 + 4 : Nat) = 22 from rfl, show (18 + 5 : Nat) = 23 from rfl, show (18 + 6 : Nat) = 24 from rfl] at r18
  omega

/-- `b20 = 9924493` (two-wave survivor count at row 20).  LABEL: NEW (the recursion L953 on the table L1032). -/
theorem op114_n7_b20 : my5B 20 = 9924493 := by
  have t := my5_b_table
  have r7 := my5_b_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 3 : Nat) = 10 from rfl, show (7 + 4 : Nat) = 11 from rfl, show (7 + 5 : Nat) = 12 from rfl, show (7 + 6 : Nat) = 13 from rfl] at r7
  have r8 := my5_b_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 3 : Nat) = 11 from rfl, show (8 + 4 : Nat) = 12 from rfl, show (8 + 5 : Nat) = 13 from rfl, show (8 + 6 : Nat) = 14 from rfl] at r8
  have r9 := my5_b_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 3 : Nat) = 12 from rfl, show (9 + 4 : Nat) = 13 from rfl, show (9 + 5 : Nat) = 14 from rfl, show (9 + 6 : Nat) = 15 from rfl] at r9
  have r10 := my5_b_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 3 : Nat) = 13 from rfl, show (10 + 4 : Nat) = 14 from rfl, show (10 + 5 : Nat) = 15 from rfl, show (10 + 6 : Nat) = 16 from rfl] at r10
  have r11 := my5_b_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 3 : Nat) = 14 from rfl, show (11 + 4 : Nat) = 15 from rfl, show (11 + 5 : Nat) = 16 from rfl, show (11 + 6 : Nat) = 17 from rfl] at r11
  have r12 := my5_b_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 3 : Nat) = 15 from rfl, show (12 + 4 : Nat) = 16 from rfl, show (12 + 5 : Nat) = 17 from rfl, show (12 + 6 : Nat) = 18 from rfl] at r12
  have r13 := my5_b_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 3 : Nat) = 16 from rfl, show (13 + 4 : Nat) = 17 from rfl, show (13 + 5 : Nat) = 18 from rfl, show (13 + 6 : Nat) = 19 from rfl] at r13
  have r14 := my5_b_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 3 : Nat) = 17 from rfl, show (14 + 4 : Nat) = 18 from rfl, show (14 + 5 : Nat) = 19 from rfl, show (14 + 6 : Nat) = 20 from rfl] at r14
  have r15 := my5_b_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 3 : Nat) = 18 from rfl, show (15 + 4 : Nat) = 19 from rfl, show (15 + 5 : Nat) = 20 from rfl, show (15 + 6 : Nat) = 21 from rfl] at r15
  have r16 := my5_b_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 3 : Nat) = 19 from rfl, show (16 + 4 : Nat) = 20 from rfl, show (16 + 5 : Nat) = 21 from rfl, show (16 + 6 : Nat) = 22 from rfl] at r16
  have r17 := my5_b_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 3 : Nat) = 20 from rfl, show (17 + 4 : Nat) = 21 from rfl, show (17 + 5 : Nat) = 22 from rfl, show (17 + 6 : Nat) = 23 from rfl] at r17
  have r18 := my5_b_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 3 : Nat) = 21 from rfl, show (18 + 4 : Nat) = 22 from rfl, show (18 + 5 : Nat) = 23 from rfl, show (18 + 6 : Nat) = 24 from rfl] at r18
  omega

/-- `b21 = 22198081` (two-wave survivor count at row 21).  LABEL: NEW (the recursion L953 on the table L1032). -/
theorem op114_n7_b21 : my5B 21 = 22198081 := by
  have t := my5_b_table
  have r7 := my5_b_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 3 : Nat) = 10 from rfl, show (7 + 4 : Nat) = 11 from rfl, show (7 + 5 : Nat) = 12 from rfl, show (7 + 6 : Nat) = 13 from rfl] at r7
  have r8 := my5_b_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 3 : Nat) = 11 from rfl, show (8 + 4 : Nat) = 12 from rfl, show (8 + 5 : Nat) = 13 from rfl, show (8 + 6 : Nat) = 14 from rfl] at r8
  have r9 := my5_b_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 3 : Nat) = 12 from rfl, show (9 + 4 : Nat) = 13 from rfl, show (9 + 5 : Nat) = 14 from rfl, show (9 + 6 : Nat) = 15 from rfl] at r9
  have r10 := my5_b_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 3 : Nat) = 13 from rfl, show (10 + 4 : Nat) = 14 from rfl, show (10 + 5 : Nat) = 15 from rfl, show (10 + 6 : Nat) = 16 from rfl] at r10
  have r11 := my5_b_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 3 : Nat) = 14 from rfl, show (11 + 4 : Nat) = 15 from rfl, show (11 + 5 : Nat) = 16 from rfl, show (11 + 6 : Nat) = 17 from rfl] at r11
  have r12 := my5_b_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 3 : Nat) = 15 from rfl, show (12 + 4 : Nat) = 16 from rfl, show (12 + 5 : Nat) = 17 from rfl, show (12 + 6 : Nat) = 18 from rfl] at r12
  have r13 := my5_b_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 3 : Nat) = 16 from rfl, show (13 + 4 : Nat) = 17 from rfl, show (13 + 5 : Nat) = 18 from rfl, show (13 + 6 : Nat) = 19 from rfl] at r13
  have r14 := my5_b_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 3 : Nat) = 17 from rfl, show (14 + 4 : Nat) = 18 from rfl, show (14 + 5 : Nat) = 19 from rfl, show (14 + 6 : Nat) = 20 from rfl] at r14
  have r15 := my5_b_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 3 : Nat) = 18 from rfl, show (15 + 4 : Nat) = 19 from rfl, show (15 + 5 : Nat) = 20 from rfl, show (15 + 6 : Nat) = 21 from rfl] at r15
  have r16 := my5_b_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 3 : Nat) = 19 from rfl, show (16 + 4 : Nat) = 20 from rfl, show (16 + 5 : Nat) = 21 from rfl, show (16 + 6 : Nat) = 22 from rfl] at r16
  have r17 := my5_b_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 3 : Nat) = 20 from rfl, show (17 + 4 : Nat) = 21 from rfl, show (17 + 5 : Nat) = 22 from rfl, show (17 + 6 : Nat) = 23 from rfl] at r17
  have r18 := my5_b_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 3 : Nat) = 21 from rfl, show (18 + 4 : Nat) = 22 from rfl, show (18 + 5 : Nat) = 23 from rfl, show (18 + 6 : Nat) = 24 from rfl] at r18
  omega

/-- `b22 = 49650399` (two-wave survivor count at row 22).  LABEL: NEW (the recursion L953 on the table L1032). -/
theorem op114_n7_b22 : my5B 22 = 49650399 := by
  have t := my5_b_table
  have r7 := my5_b_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 3 : Nat) = 10 from rfl, show (7 + 4 : Nat) = 11 from rfl, show (7 + 5 : Nat) = 12 from rfl, show (7 + 6 : Nat) = 13 from rfl] at r7
  have r8 := my5_b_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 3 : Nat) = 11 from rfl, show (8 + 4 : Nat) = 12 from rfl, show (8 + 5 : Nat) = 13 from rfl, show (8 + 6 : Nat) = 14 from rfl] at r8
  have r9 := my5_b_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 3 : Nat) = 12 from rfl, show (9 + 4 : Nat) = 13 from rfl, show (9 + 5 : Nat) = 14 from rfl, show (9 + 6 : Nat) = 15 from rfl] at r9
  have r10 := my5_b_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 3 : Nat) = 13 from rfl, show (10 + 4 : Nat) = 14 from rfl, show (10 + 5 : Nat) = 15 from rfl, show (10 + 6 : Nat) = 16 from rfl] at r10
  have r11 := my5_b_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 3 : Nat) = 14 from rfl, show (11 + 4 : Nat) = 15 from rfl, show (11 + 5 : Nat) = 16 from rfl, show (11 + 6 : Nat) = 17 from rfl] at r11
  have r12 := my5_b_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 3 : Nat) = 15 from rfl, show (12 + 4 : Nat) = 16 from rfl, show (12 + 5 : Nat) = 17 from rfl, show (12 + 6 : Nat) = 18 from rfl] at r12
  have r13 := my5_b_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 3 : Nat) = 16 from rfl, show (13 + 4 : Nat) = 17 from rfl, show (13 + 5 : Nat) = 18 from rfl, show (13 + 6 : Nat) = 19 from rfl] at r13
  have r14 := my5_b_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 3 : Nat) = 17 from rfl, show (14 + 4 : Nat) = 18 from rfl, show (14 + 5 : Nat) = 19 from rfl, show (14 + 6 : Nat) = 20 from rfl] at r14
  have r15 := my5_b_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 3 : Nat) = 18 from rfl, show (15 + 4 : Nat) = 19 from rfl, show (15 + 5 : Nat) = 20 from rfl, show (15 + 6 : Nat) = 21 from rfl] at r15
  have r16 := my5_b_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 3 : Nat) = 19 from rfl, show (16 + 4 : Nat) = 20 from rfl, show (16 + 5 : Nat) = 21 from rfl, show (16 + 6 : Nat) = 22 from rfl] at r16
  have r17 := my5_b_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 3 : Nat) = 20 from rfl, show (17 + 4 : Nat) = 21 from rfl, show (17 + 5 : Nat) = 22 from rfl, show (17 + 6 : Nat) = 23 from rfl] at r17
  have r18 := my5_b_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 3 : Nat) = 21 from rfl, show (18 + 4 : Nat) = 22 from rfl, show (18 + 5 : Nat) = 23 from rfl, show (18 + 6 : Nat) = 24 from rfl] at r18
  omega

/-- `b23 = 111052799` (two-wave survivor count at row 23).  LABEL: NEW (the recursion L953 on the table L1032). -/
theorem op114_n7_b23 : my5B 23 = 111052799 := by
  have t := my5_b_table
  have r7 := my5_b_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 3 : Nat) = 10 from rfl, show (7 + 4 : Nat) = 11 from rfl, show (7 + 5 : Nat) = 12 from rfl, show (7 + 6 : Nat) = 13 from rfl] at r7
  have r8 := my5_b_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 3 : Nat) = 11 from rfl, show (8 + 4 : Nat) = 12 from rfl, show (8 + 5 : Nat) = 13 from rfl, show (8 + 6 : Nat) = 14 from rfl] at r8
  have r9 := my5_b_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 3 : Nat) = 12 from rfl, show (9 + 4 : Nat) = 13 from rfl, show (9 + 5 : Nat) = 14 from rfl, show (9 + 6 : Nat) = 15 from rfl] at r9
  have r10 := my5_b_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 3 : Nat) = 13 from rfl, show (10 + 4 : Nat) = 14 from rfl, show (10 + 5 : Nat) = 15 from rfl, show (10 + 6 : Nat) = 16 from rfl] at r10
  have r11 := my5_b_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 3 : Nat) = 14 from rfl, show (11 + 4 : Nat) = 15 from rfl, show (11 + 5 : Nat) = 16 from rfl, show (11 + 6 : Nat) = 17 from rfl] at r11
  have r12 := my5_b_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 3 : Nat) = 15 from rfl, show (12 + 4 : Nat) = 16 from rfl, show (12 + 5 : Nat) = 17 from rfl, show (12 + 6 : Nat) = 18 from rfl] at r12
  have r13 := my5_b_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 3 : Nat) = 16 from rfl, show (13 + 4 : Nat) = 17 from rfl, show (13 + 5 : Nat) = 18 from rfl, show (13 + 6 : Nat) = 19 from rfl] at r13
  have r14 := my5_b_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 3 : Nat) = 17 from rfl, show (14 + 4 : Nat) = 18 from rfl, show (14 + 5 : Nat) = 19 from rfl, show (14 + 6 : Nat) = 20 from rfl] at r14
  have r15 := my5_b_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 3 : Nat) = 18 from rfl, show (15 + 4 : Nat) = 19 from rfl, show (15 + 5 : Nat) = 20 from rfl, show (15 + 6 : Nat) = 21 from rfl] at r15
  have r16 := my5_b_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 3 : Nat) = 19 from rfl, show (16 + 4 : Nat) = 20 from rfl, show (16 + 5 : Nat) = 21 from rfl, show (16 + 6 : Nat) = 22 from rfl] at r16
  have r17 := my5_b_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 3 : Nat) = 20 from rfl, show (17 + 4 : Nat) = 21 from rfl, show (17 + 5 : Nat) = 22 from rfl, show (17 + 6 : Nat) = 23 from rfl] at r17
  have r18 := my5_b_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 3 : Nat) = 21 from rfl, show (18 + 4 : Nat) = 22 from rfl, show (18 + 5 : Nat) = 23 from rfl, show (18 + 6 : Nat) = 24 from rfl] at r18
  omega

/-- `b24 = 248391276` (two-wave survivor count at row 24).  LABEL: NEW (the recursion L953 on the table L1032). -/
theorem op114_n7_b24 : my5B 24 = 248391276 := by
  have t := my5_b_table
  have r7 := my5_b_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 3 : Nat) = 10 from rfl, show (7 + 4 : Nat) = 11 from rfl, show (7 + 5 : Nat) = 12 from rfl, show (7 + 6 : Nat) = 13 from rfl] at r7
  have r8 := my5_b_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 3 : Nat) = 11 from rfl, show (8 + 4 : Nat) = 12 from rfl, show (8 + 5 : Nat) = 13 from rfl, show (8 + 6 : Nat) = 14 from rfl] at r8
  have r9 := my5_b_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 3 : Nat) = 12 from rfl, show (9 + 4 : Nat) = 13 from rfl, show (9 + 5 : Nat) = 14 from rfl, show (9 + 6 : Nat) = 15 from rfl] at r9
  have r10 := my5_b_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 3 : Nat) = 13 from rfl, show (10 + 4 : Nat) = 14 from rfl, show (10 + 5 : Nat) = 15 from rfl, show (10 + 6 : Nat) = 16 from rfl] at r10
  have r11 := my5_b_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 3 : Nat) = 14 from rfl, show (11 + 4 : Nat) = 15 from rfl, show (11 + 5 : Nat) = 16 from rfl, show (11 + 6 : Nat) = 17 from rfl] at r11
  have r12 := my5_b_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 3 : Nat) = 15 from rfl, show (12 + 4 : Nat) = 16 from rfl, show (12 + 5 : Nat) = 17 from rfl, show (12 + 6 : Nat) = 18 from rfl] at r12
  have r13 := my5_b_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 3 : Nat) = 16 from rfl, show (13 + 4 : Nat) = 17 from rfl, show (13 + 5 : Nat) = 18 from rfl, show (13 + 6 : Nat) = 19 from rfl] at r13
  have r14 := my5_b_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 3 : Nat) = 17 from rfl, show (14 + 4 : Nat) = 18 from rfl, show (14 + 5 : Nat) = 19 from rfl, show (14 + 6 : Nat) = 20 from rfl] at r14
  have r15 := my5_b_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 3 : Nat) = 18 from rfl, show (15 + 4 : Nat) = 19 from rfl, show (15 + 5 : Nat) = 20 from rfl, show (15 + 6 : Nat) = 21 from rfl] at r15
  have r16 := my5_b_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 3 : Nat) = 19 from rfl, show (16 + 4 : Nat) = 20 from rfl, show (16 + 5 : Nat) = 21 from rfl, show (16 + 6 : Nat) = 22 from rfl] at r16
  have r17 := my5_b_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 3 : Nat) = 20 from rfl, show (17 + 4 : Nat) = 21 from rfl, show (17 + 5 : Nat) = 22 from rfl, show (17 + 6 : Nat) = 23 from rfl] at r17
  have r18 := my5_b_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 3 : Nat) = 21 from rfl, show (18 + 4 : Nat) = 22 from rfl, show (18 + 5 : Nat) = 23 from rfl, show (18 + 6 : Nat) = 24 from rfl] at r18
  omega


/- The one-wave counts through row 24 (MY5's table through 12, then the exact recursion of L976).
LABEL: RESTATEMENT of `my5_a_table` L1078 + NEW rows 13..24. -/
/-- `a12 = 42896` (one-wave survivor count at row 12).  LABEL: NEW (the recursion L976 on the table L1078). -/
theorem op114_n7_a12 : my5A 12 = 42896 := by
  have t := my5_a_table
  have r7 := my5_a_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 2 : Nat) = 9 from rfl, show (7 + 3 : Nat) = 10 from rfl] at r7
  have r8 := my5_a_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 2 : Nat) = 10 from rfl, show (8 + 3 : Nat) = 11 from rfl] at r8
  have r9 := my5_a_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 2 : Nat) = 11 from rfl, show (9 + 3 : Nat) = 12 from rfl] at r9
  have r10 := my5_a_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 2 : Nat) = 12 from rfl, show (10 + 3 : Nat) = 13 from rfl] at r10
  have r11 := my5_a_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 2 : Nat) = 13 from rfl, show (11 + 3 : Nat) = 14 from rfl] at r11
  have r12 := my5_a_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 2 : Nat) = 14 from rfl, show (12 + 3 : Nat) = 15 from rfl] at r12
  have r13 := my5_a_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 2 : Nat) = 15 from rfl, show (13 + 3 : Nat) = 16 from rfl] at r13
  have r14 := my5_a_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 2 : Nat) = 16 from rfl, show (14 + 3 : Nat) = 17 from rfl] at r14
  have r15 := my5_a_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 2 : Nat) = 17 from rfl, show (15 + 3 : Nat) = 18 from rfl] at r15
  have r16 := my5_a_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 2 : Nat) = 18 from rfl, show (16 + 3 : Nat) = 19 from rfl] at r16
  have r17 := my5_a_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 2 : Nat) = 19 from rfl, show (17 + 3 : Nat) = 20 from rfl] at r17
  have r18 := my5_a_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 2 : Nat) = 20 from rfl, show (18 + 3 : Nat) = 21 from rfl] at r18
  have r19 := my5_a_recursion 19
  rw [show (19 + 1 : Nat) = 20 from rfl, show (19 + 2 : Nat) = 21 from rfl, show (19 + 3 : Nat) = 22 from rfl] at r19
  have r20 := my5_a_recursion 20
  rw [show (20 + 1 : Nat) = 21 from rfl, show (20 + 2 : Nat) = 22 from rfl, show (20 + 3 : Nat) = 23 from rfl] at r20
  have r21 := my5_a_recursion 21
  rw [show (21 + 1 : Nat) = 22 from rfl, show (21 + 2 : Nat) = 23 from rfl, show (21 + 3 : Nat) = 24 from rfl] at r21
  omega

/-- `a13 = 106432` (one-wave survivor count at row 13).  LABEL: NEW (the recursion L976 on the table L1078). -/
theorem op114_n7_a13 : my5A 13 = 106432 := by
  have t := my5_a_table
  have r7 := my5_a_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 2 : Nat) = 9 from rfl, show (7 + 3 : Nat) = 10 from rfl] at r7
  have r8 := my5_a_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 2 : Nat) = 10 from rfl, show (8 + 3 : Nat) = 11 from rfl] at r8
  have r9 := my5_a_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 2 : Nat) = 11 from rfl, show (9 + 3 : Nat) = 12 from rfl] at r9
  have r10 := my5_a_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 2 : Nat) = 12 from rfl, show (10 + 3 : Nat) = 13 from rfl] at r10
  have r11 := my5_a_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 2 : Nat) = 13 from rfl, show (11 + 3 : Nat) = 14 from rfl] at r11
  have r12 := my5_a_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 2 : Nat) = 14 from rfl, show (12 + 3 : Nat) = 15 from rfl] at r12
  have r13 := my5_a_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 2 : Nat) = 15 from rfl, show (13 + 3 : Nat) = 16 from rfl] at r13
  have r14 := my5_a_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 2 : Nat) = 16 from rfl, show (14 + 3 : Nat) = 17 from rfl] at r14
  have r15 := my5_a_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 2 : Nat) = 17 from rfl, show (15 + 3 : Nat) = 18 from rfl] at r15
  have r16 := my5_a_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 2 : Nat) = 18 from rfl, show (16 + 3 : Nat) = 19 from rfl] at r16
  have r17 := my5_a_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 2 : Nat) = 19 from rfl, show (17 + 3 : Nat) = 20 from rfl] at r17
  have r18 := my5_a_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 2 : Nat) = 20 from rfl, show (18 + 3 : Nat) = 21 from rfl] at r18
  have r19 := my5_a_recursion 19
  rw [show (19 + 1 : Nat) = 20 from rfl, show (19 + 2 : Nat) = 21 from rfl, show (19 + 3 : Nat) = 22 from rfl] at r19
  have r20 := my5_a_recursion 20
  rw [show (20 + 1 : Nat) = 21 from rfl, show (20 + 2 : Nat) = 22 from rfl, show (20 + 3 : Nat) = 23 from rfl] at r20
  have r21 := my5_a_recursion 21
  rw [show (21 + 1 : Nat) = 22 from rfl, show (21 + 2 : Nat) = 23 from rfl, show (21 + 3 : Nat) = 24 from rfl] at r21
  omega

/-- `a14 = 264080` (one-wave survivor count at row 14).  LABEL: NEW (the recursion L976 on the table L1078). -/
theorem op114_n7_a14 : my5A 14 = 264080 := by
  have t := my5_a_table
  have r7 := my5_a_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 2 : Nat) = 9 from rfl, show (7 + 3 : Nat) = 10 from rfl] at r7
  have r8 := my5_a_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 2 : Nat) = 10 from rfl, show (8 + 3 : Nat) = 11 from rfl] at r8
  have r9 := my5_a_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 2 : Nat) = 11 from rfl, show (9 + 3 : Nat) = 12 from rfl] at r9
  have r10 := my5_a_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 2 : Nat) = 12 from rfl, show (10 + 3 : Nat) = 13 from rfl] at r10
  have r11 := my5_a_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 2 : Nat) = 13 from rfl, show (11 + 3 : Nat) = 14 from rfl] at r11
  have r12 := my5_a_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 2 : Nat) = 14 from rfl, show (12 + 3 : Nat) = 15 from rfl] at r12
  have r13 := my5_a_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 2 : Nat) = 15 from rfl, show (13 + 3 : Nat) = 16 from rfl] at r13
  have r14 := my5_a_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 2 : Nat) = 16 from rfl, show (14 + 3 : Nat) = 17 from rfl] at r14
  have r15 := my5_a_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 2 : Nat) = 17 from rfl, show (15 + 3 : Nat) = 18 from rfl] at r15
  have r16 := my5_a_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 2 : Nat) = 18 from rfl, show (16 + 3 : Nat) = 19 from rfl] at r16
  have r17 := my5_a_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 2 : Nat) = 19 from rfl, show (17 + 3 : Nat) = 20 from rfl] at r17
  have r18 := my5_a_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 2 : Nat) = 20 from rfl, show (18 + 3 : Nat) = 21 from rfl] at r18
  have r19 := my5_a_recursion 19
  rw [show (19 + 1 : Nat) = 20 from rfl, show (19 + 2 : Nat) = 21 from rfl, show (19 + 3 : Nat) = 22 from rfl] at r19
  have r20 := my5_a_recursion 20
  rw [show (20 + 1 : Nat) = 21 from rfl, show (20 + 2 : Nat) = 22 from rfl, show (20 + 3 : Nat) = 23 from rfl] at r20
  have r21 := my5_a_recursion 21
  rw [show (21 + 1 : Nat) = 22 from rfl, show (21 + 2 : Nat) = 23 from rfl, show (21 + 3 : Nat) = 24 from rfl] at r21
  omega

/-- `a15 = 655232` (one-wave survivor count at row 15).  LABEL: NEW (the recursion L976 on the table L1078). -/
theorem op114_n7_a15 : my5A 15 = 655232 := by
  have t := my5_a_table
  have r7 := my5_a_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 2 : Nat) = 9 from rfl, show (7 + 3 : Nat) = 10 from rfl] at r7
  have r8 := my5_a_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 2 : Nat) = 10 from rfl, show (8 + 3 : Nat) = 11 from rfl] at r8
  have r9 := my5_a_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 2 : Nat) = 11 from rfl, show (9 + 3 : Nat) = 12 from rfl] at r9
  have r10 := my5_a_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 2 : Nat) = 12 from rfl, show (10 + 3 : Nat) = 13 from rfl] at r10
  have r11 := my5_a_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 2 : Nat) = 13 from rfl, show (11 + 3 : Nat) = 14 from rfl] at r11
  have r12 := my5_a_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 2 : Nat) = 14 from rfl, show (12 + 3 : Nat) = 15 from rfl] at r12
  have r13 := my5_a_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 2 : Nat) = 15 from rfl, show (13 + 3 : Nat) = 16 from rfl] at r13
  have r14 := my5_a_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 2 : Nat) = 16 from rfl, show (14 + 3 : Nat) = 17 from rfl] at r14
  have r15 := my5_a_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 2 : Nat) = 17 from rfl, show (15 + 3 : Nat) = 18 from rfl] at r15
  have r16 := my5_a_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 2 : Nat) = 18 from rfl, show (16 + 3 : Nat) = 19 from rfl] at r16
  have r17 := my5_a_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 2 : Nat) = 19 from rfl, show (17 + 3 : Nat) = 20 from rfl] at r17
  have r18 := my5_a_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 2 : Nat) = 20 from rfl, show (18 + 3 : Nat) = 21 from rfl] at r18
  have r19 := my5_a_recursion 19
  rw [show (19 + 1 : Nat) = 20 from rfl, show (19 + 2 : Nat) = 21 from rfl, show (19 + 3 : Nat) = 22 from rfl] at r19
  have r20 := my5_a_recursion 20
  rw [show (20 + 1 : Nat) = 21 from rfl, show (20 + 2 : Nat) = 22 from rfl, show (20 + 3 : Nat) = 23 from rfl] at r20
  have r21 := my5_a_recursion 21
  rw [show (21 + 1 : Nat) = 22 from rfl, show (21 + 2 : Nat) = 23 from rfl, show (21 + 3 : Nat) = 24 from rfl] at r21
  omega

/-- `a16 = 1625760` (one-wave survivor count at row 16).  LABEL: NEW (the recursion L976 on the table L1078). -/
theorem op114_n7_a16 : my5A 16 = 1625760 := by
  have t := my5_a_table
  have r7 := my5_a_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 2 : Nat) = 9 from rfl, show (7 + 3 : Nat) = 10 from rfl] at r7
  have r8 := my5_a_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 2 : Nat) = 10 from rfl, show (8 + 3 : Nat) = 11 from rfl] at r8
  have r9 := my5_a_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 2 : Nat) = 11 from rfl, show (9 + 3 : Nat) = 12 from rfl] at r9
  have r10 := my5_a_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 2 : Nat) = 12 from rfl, show (10 + 3 : Nat) = 13 from rfl] at r10
  have r11 := my5_a_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 2 : Nat) = 13 from rfl, show (11 + 3 : Nat) = 14 from rfl] at r11
  have r12 := my5_a_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 2 : Nat) = 14 from rfl, show (12 + 3 : Nat) = 15 from rfl] at r12
  have r13 := my5_a_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 2 : Nat) = 15 from rfl, show (13 + 3 : Nat) = 16 from rfl] at r13
  have r14 := my5_a_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 2 : Nat) = 16 from rfl, show (14 + 3 : Nat) = 17 from rfl] at r14
  have r15 := my5_a_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 2 : Nat) = 17 from rfl, show (15 + 3 : Nat) = 18 from rfl] at r15
  have r16 := my5_a_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 2 : Nat) = 18 from rfl, show (16 + 3 : Nat) = 19 from rfl] at r16
  have r17 := my5_a_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 2 : Nat) = 19 from rfl, show (17 + 3 : Nat) = 20 from rfl] at r17
  have r18 := my5_a_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 2 : Nat) = 20 from rfl, show (18 + 3 : Nat) = 21 from rfl] at r18
  have r19 := my5_a_recursion 19
  rw [show (19 + 1 : Nat) = 20 from rfl, show (19 + 2 : Nat) = 21 from rfl, show (19 + 3 : Nat) = 22 from rfl] at r19
  have r20 := my5_a_recursion 20
  rw [show (20 + 1 : Nat) = 21 from rfl, show (20 + 2 : Nat) = 22 from rfl, show (20 + 3 : Nat) = 23 from rfl] at r20
  have r21 := my5_a_recursion 21
  rw [show (21 + 1 : Nat) = 22 from rfl, show (21 + 2 : Nat) = 23 from rfl, show (21 + 3 : Nat) = 24 from rfl] at r21
  omega

/-- `a17 = 4033824` (one-wave survivor count at row 17).  LABEL: NEW (the recursion L976 on the table L1078). -/
theorem op114_n7_a17 : my5A 17 = 4033824 := by
  have t := my5_a_table
  have r7 := my5_a_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 2 : Nat) = 9 from rfl, show (7 + 3 : Nat) = 10 from rfl] at r7
  have r8 := my5_a_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 2 : Nat) = 10 from rfl, show (8 + 3 : Nat) = 11 from rfl] at r8
  have r9 := my5_a_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 2 : Nat) = 11 from rfl, show (9 + 3 : Nat) = 12 from rfl] at r9
  have r10 := my5_a_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 2 : Nat) = 12 from rfl, show (10 + 3 : Nat) = 13 from rfl] at r10
  have r11 := my5_a_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 2 : Nat) = 13 from rfl, show (11 + 3 : Nat) = 14 from rfl] at r11
  have r12 := my5_a_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 2 : Nat) = 14 from rfl, show (12 + 3 : Nat) = 15 from rfl] at r12
  have r13 := my5_a_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 2 : Nat) = 15 from rfl, show (13 + 3 : Nat) = 16 from rfl] at r13
  have r14 := my5_a_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 2 : Nat) = 16 from rfl, show (14 + 3 : Nat) = 17 from rfl] at r14
  have r15 := my5_a_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 2 : Nat) = 17 from rfl, show (15 + 3 : Nat) = 18 from rfl] at r15
  have r16 := my5_a_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 2 : Nat) = 18 from rfl, show (16 + 3 : Nat) = 19 from rfl] at r16
  have r17 := my5_a_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 2 : Nat) = 19 from rfl, show (17 + 3 : Nat) = 20 from rfl] at r17
  have r18 := my5_a_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 2 : Nat) = 20 from rfl, show (18 + 3 : Nat) = 21 from rfl] at r18
  have r19 := my5_a_recursion 19
  rw [show (19 + 1 : Nat) = 20 from rfl, show (19 + 2 : Nat) = 21 from rfl, show (19 + 3 : Nat) = 22 from rfl] at r19
  have r20 := my5_a_recursion 20
  rw [show (20 + 1 : Nat) = 21 from rfl, show (20 + 2 : Nat) = 22 from rfl, show (20 + 3 : Nat) = 23 from rfl] at r20
  have r21 := my5_a_recursion 21
  rw [show (21 + 1 : Nat) = 22 from rfl, show (21 + 2 : Nat) = 23 from rfl, show (21 + 3 : Nat) = 24 from rfl] at r21
  omega

/-- `a18 = 10008704` (one-wave survivor count at row 18).  LABEL: NEW (the recursion L976 on the table L1078). -/
theorem op114_n7_a18 : my5A 18 = 10008704 := by
  have t := my5_a_table
  have r7 := my5_a_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 2 : Nat) = 9 from rfl, show (7 + 3 : Nat) = 10 from rfl] at r7
  have r8 := my5_a_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 2 : Nat) = 10 from rfl, show (8 + 3 : Nat) = 11 from rfl] at r8
  have r9 := my5_a_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 2 : Nat) = 11 from rfl, show (9 + 3 : Nat) = 12 from rfl] at r9
  have r10 := my5_a_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 2 : Nat) = 12 from rfl, show (10 + 3 : Nat) = 13 from rfl] at r10
  have r11 := my5_a_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 2 : Nat) = 13 from rfl, show (11 + 3 : Nat) = 14 from rfl] at r11
  have r12 := my5_a_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 2 : Nat) = 14 from rfl, show (12 + 3 : Nat) = 15 from rfl] at r12
  have r13 := my5_a_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 2 : Nat) = 15 from rfl, show (13 + 3 : Nat) = 16 from rfl] at r13
  have r14 := my5_a_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 2 : Nat) = 16 from rfl, show (14 + 3 : Nat) = 17 from rfl] at r14
  have r15 := my5_a_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 2 : Nat) = 17 from rfl, show (15 + 3 : Nat) = 18 from rfl] at r15
  have r16 := my5_a_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 2 : Nat) = 18 from rfl, show (16 + 3 : Nat) = 19 from rfl] at r16
  have r17 := my5_a_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 2 : Nat) = 19 from rfl, show (17 + 3 : Nat) = 20 from rfl] at r17
  have r18 := my5_a_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 2 : Nat) = 20 from rfl, show (18 + 3 : Nat) = 21 from rfl] at r18
  have r19 := my5_a_recursion 19
  rw [show (19 + 1 : Nat) = 20 from rfl, show (19 + 2 : Nat) = 21 from rfl, show (19 + 3 : Nat) = 22 from rfl] at r19
  have r20 := my5_a_recursion 20
  rw [show (20 + 1 : Nat) = 21 from rfl, show (20 + 2 : Nat) = 22 from rfl, show (20 + 3 : Nat) = 23 from rfl] at r20
  have r21 := my5_a_recursion 21
  rw [show (21 + 1 : Nat) = 22 from rfl, show (21 + 2 : Nat) = 23 from rfl, show (21 + 3 : Nat) = 24 from rfl] at r21
  omega

/-- `a19 = 24833536` (one-wave survivor count at row 19).  LABEL: NEW (the recursion L976 on the table L1078). -/
theorem op114_n7_a19 : my5A 19 = 24833536 := by
  have t := my5_a_table
  have r7 := my5_a_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 2 : Nat) = 9 from rfl, show (7 + 3 : Nat) = 10 from rfl] at r7
  have r8 := my5_a_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 2 : Nat) = 10 from rfl, show (8 + 3 : Nat) = 11 from rfl] at r8
  have r9 := my5_a_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 2 : Nat) = 11 from rfl, show (9 + 3 : Nat) = 12 from rfl] at r9
  have r10 := my5_a_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 2 : Nat) = 12 from rfl, show (10 + 3 : Nat) = 13 from rfl] at r10
  have r11 := my5_a_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 2 : Nat) = 13 from rfl, show (11 + 3 : Nat) = 14 from rfl] at r11
  have r12 := my5_a_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 2 : Nat) = 14 from rfl, show (12 + 3 : Nat) = 15 from rfl] at r12
  have r13 := my5_a_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 2 : Nat) = 15 from rfl, show (13 + 3 : Nat) = 16 from rfl] at r13
  have r14 := my5_a_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 2 : Nat) = 16 from rfl, show (14 + 3 : Nat) = 17 from rfl] at r14
  have r15 := my5_a_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 2 : Nat) = 17 from rfl, show (15 + 3 : Nat) = 18 from rfl] at r15
  have r16 := my5_a_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 2 : Nat) = 18 from rfl, show (16 + 3 : Nat) = 19 from rfl] at r16
  have r17 := my5_a_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 2 : Nat) = 19 from rfl, show (17 + 3 : Nat) = 20 from rfl] at r17
  have r18 := my5_a_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 2 : Nat) = 20 from rfl, show (18 + 3 : Nat) = 21 from rfl] at r18
  have r19 := my5_a_recursion 19
  rw [show (19 + 1 : Nat) = 20 from rfl, show (19 + 2 : Nat) = 21 from rfl, show (19 + 3 : Nat) = 22 from rfl] at r19
  have r20 := my5_a_recursion 20
  rw [show (20 + 1 : Nat) = 21 from rfl, show (20 + 2 : Nat) = 22 from rfl, show (20 + 3 : Nat) = 23 from rfl] at r20
  have r21 := my5_a_recursion 21
  rw [show (21 + 1 : Nat) = 22 from rfl, show (21 + 2 : Nat) = 23 from rfl, show (21 + 3 : Nat) = 24 from rfl] at r21
  omega

/-- `a20 = 61616832` (one-wave survivor count at row 20).  LABEL: NEW (the recursion L976 on the table L1078). -/
theorem op114_n7_a20 : my5A 20 = 61616832 := by
  have t := my5_a_table
  have r7 := my5_a_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 2 : Nat) = 9 from rfl, show (7 + 3 : Nat) = 10 from rfl] at r7
  have r8 := my5_a_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 2 : Nat) = 10 from rfl, show (8 + 3 : Nat) = 11 from rfl] at r8
  have r9 := my5_a_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 2 : Nat) = 11 from rfl, show (9 + 3 : Nat) = 12 from rfl] at r9
  have r10 := my5_a_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 2 : Nat) = 12 from rfl, show (10 + 3 : Nat) = 13 from rfl] at r10
  have r11 := my5_a_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 2 : Nat) = 13 from rfl, show (11 + 3 : Nat) = 14 from rfl] at r11
  have r12 := my5_a_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 2 : Nat) = 14 from rfl, show (12 + 3 : Nat) = 15 from rfl] at r12
  have r13 := my5_a_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 2 : Nat) = 15 from rfl, show (13 + 3 : Nat) = 16 from rfl] at r13
  have r14 := my5_a_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 2 : Nat) = 16 from rfl, show (14 + 3 : Nat) = 17 from rfl] at r14
  have r15 := my5_a_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 2 : Nat) = 17 from rfl, show (15 + 3 : Nat) = 18 from rfl] at r15
  have r16 := my5_a_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 2 : Nat) = 18 from rfl, show (16 + 3 : Nat) = 19 from rfl] at r16
  have r17 := my5_a_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 2 : Nat) = 19 from rfl, show (17 + 3 : Nat) = 20 from rfl] at r17
  have r18 := my5_a_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 2 : Nat) = 20 from rfl, show (18 + 3 : Nat) = 21 from rfl] at r18
  have r19 := my5_a_recursion 19
  rw [show (19 + 1 : Nat) = 20 from rfl, show (19 + 2 : Nat) = 21 from rfl, show (19 + 3 : Nat) = 22 from rfl] at r19
  have r20 := my5_a_recursion 20
  rw [show (20 + 1 : Nat) = 21 from rfl, show (20 + 2 : Nat) = 22 from rfl, show (20 + 3 : Nat) = 23 from rfl] at r20
  have r21 := my5_a_recursion 21
  rw [show (21 + 1 : Nat) = 22 from rfl, show (21 + 2 : Nat) = 23 from rfl, show (21 + 3 : Nat) = 24 from rfl] at r21
  omega

/-- `a21 = 152883328` (one-wave survivor count at row 21).  LABEL: NEW (the recursion L976 on the table L1078). -/
theorem op114_n7_a21 : my5A 21 = 152883328 := by
  have t := my5_a_table
  have r7 := my5_a_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 2 : Nat) = 9 from rfl, show (7 + 3 : Nat) = 10 from rfl] at r7
  have r8 := my5_a_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 2 : Nat) = 10 from rfl, show (8 + 3 : Nat) = 11 from rfl] at r8
  have r9 := my5_a_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 2 : Nat) = 11 from rfl, show (9 + 3 : Nat) = 12 from rfl] at r9
  have r10 := my5_a_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 2 : Nat) = 12 from rfl, show (10 + 3 : Nat) = 13 from rfl] at r10
  have r11 := my5_a_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 2 : Nat) = 13 from rfl, show (11 + 3 : Nat) = 14 from rfl] at r11
  have r12 := my5_a_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 2 : Nat) = 14 from rfl, show (12 + 3 : Nat) = 15 from rfl] at r12
  have r13 := my5_a_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 2 : Nat) = 15 from rfl, show (13 + 3 : Nat) = 16 from rfl] at r13
  have r14 := my5_a_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 2 : Nat) = 16 from rfl, show (14 + 3 : Nat) = 17 from rfl] at r14
  have r15 := my5_a_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 2 : Nat) = 17 from rfl, show (15 + 3 : Nat) = 18 from rfl] at r15
  have r16 := my5_a_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 2 : Nat) = 18 from rfl, show (16 + 3 : Nat) = 19 from rfl] at r16
  have r17 := my5_a_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 2 : Nat) = 19 from rfl, show (17 + 3 : Nat) = 20 from rfl] at r17
  have r18 := my5_a_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 2 : Nat) = 20 from rfl, show (18 + 3 : Nat) = 21 from rfl] at r18
  have r19 := my5_a_recursion 19
  rw [show (19 + 1 : Nat) = 20 from rfl, show (19 + 2 : Nat) = 21 from rfl, show (19 + 3 : Nat) = 22 from rfl] at r19
  have r20 := my5_a_recursion 20
  rw [show (20 + 1 : Nat) = 21 from rfl, show (20 + 2 : Nat) = 22 from rfl, show (20 + 3 : Nat) = 23 from rfl] at r20
  have r21 := my5_a_recursion 21
  rw [show (21 + 1 : Nat) = 22 from rfl, show (21 + 2 : Nat) = 23 from rfl, show (21 + 3 : Nat) = 24 from rfl] at r21
  omega

/-- `a22 = 379333248` (one-wave survivor count at row 22).  LABEL: NEW (the recursion L976 on the table L1078). -/
theorem op114_n7_a22 : my5A 22 = 379333248 := by
  have t := my5_a_table
  have r7 := my5_a_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 2 : Nat) = 9 from rfl, show (7 + 3 : Nat) = 10 from rfl] at r7
  have r8 := my5_a_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 2 : Nat) = 10 from rfl, show (8 + 3 : Nat) = 11 from rfl] at r8
  have r9 := my5_a_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 2 : Nat) = 11 from rfl, show (9 + 3 : Nat) = 12 from rfl] at r9
  have r10 := my5_a_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 2 : Nat) = 12 from rfl, show (10 + 3 : Nat) = 13 from rfl] at r10
  have r11 := my5_a_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 2 : Nat) = 13 from rfl, show (11 + 3 : Nat) = 14 from rfl] at r11
  have r12 := my5_a_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 2 : Nat) = 14 from rfl, show (12 + 3 : Nat) = 15 from rfl] at r12
  have r13 := my5_a_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 2 : Nat) = 15 from rfl, show (13 + 3 : Nat) = 16 from rfl] at r13
  have r14 := my5_a_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 2 : Nat) = 16 from rfl, show (14 + 3 : Nat) = 17 from rfl] at r14
  have r15 := my5_a_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 2 : Nat) = 17 from rfl, show (15 + 3 : Nat) = 18 from rfl] at r15
  have r16 := my5_a_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 2 : Nat) = 18 from rfl, show (16 + 3 : Nat) = 19 from rfl] at r16
  have r17 := my5_a_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 2 : Nat) = 19 from rfl, show (17 + 3 : Nat) = 20 from rfl] at r17
  have r18 := my5_a_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 2 : Nat) = 20 from rfl, show (18 + 3 : Nat) = 21 from rfl] at r18
  have r19 := my5_a_recursion 19
  rw [show (19 + 1 : Nat) = 20 from rfl, show (19 + 2 : Nat) = 21 from rfl, show (19 + 3 : Nat) = 22 from rfl] at r19
  have r20 := my5_a_recursion 20
  rw [show (20 + 1 : Nat) = 21 from rfl, show (20 + 2 : Nat) = 22 from rfl, show (20 + 3 : Nat) = 23 from rfl] at r20
  have r21 := my5_a_recursion 21
  rw [show (21 + 1 : Nat) = 22 from rfl, show (21 + 2 : Nat) = 23 from rfl, show (21 + 3 : Nat) = 24 from rfl] at r21
  omega

/-- `a23 = 941199488` (one-wave survivor count at row 23).  LABEL: NEW (the recursion L976 on the table L1078). -/
theorem op114_n7_a23 : my5A 23 = 941199488 := by
  have t := my5_a_table
  have r7 := my5_a_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 2 : Nat) = 9 from rfl, show (7 + 3 : Nat) = 10 from rfl] at r7
  have r8 := my5_a_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 2 : Nat) = 10 from rfl, show (8 + 3 : Nat) = 11 from rfl] at r8
  have r9 := my5_a_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 2 : Nat) = 11 from rfl, show (9 + 3 : Nat) = 12 from rfl] at r9
  have r10 := my5_a_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 2 : Nat) = 12 from rfl, show (10 + 3 : Nat) = 13 from rfl] at r10
  have r11 := my5_a_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 2 : Nat) = 13 from rfl, show (11 + 3 : Nat) = 14 from rfl] at r11
  have r12 := my5_a_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 2 : Nat) = 14 from rfl, show (12 + 3 : Nat) = 15 from rfl] at r12
  have r13 := my5_a_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 2 : Nat) = 15 from rfl, show (13 + 3 : Nat) = 16 from rfl] at r13
  have r14 := my5_a_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 2 : Nat) = 16 from rfl, show (14 + 3 : Nat) = 17 from rfl] at r14
  have r15 := my5_a_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 2 : Nat) = 17 from rfl, show (15 + 3 : Nat) = 18 from rfl] at r15
  have r16 := my5_a_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 2 : Nat) = 18 from rfl, show (16 + 3 : Nat) = 19 from rfl] at r16
  have r17 := my5_a_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 2 : Nat) = 19 from rfl, show (17 + 3 : Nat) = 20 from rfl] at r17
  have r18 := my5_a_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 2 : Nat) = 20 from rfl, show (18 + 3 : Nat) = 21 from rfl] at r18
  have r19 := my5_a_recursion 19
  rw [show (19 + 1 : Nat) = 20 from rfl, show (19 + 2 : Nat) = 21 from rfl, show (19 + 3 : Nat) = 22 from rfl] at r19
  have r20 := my5_a_recursion 20
  rw [show (20 + 1 : Nat) = 21 from rfl, show (20 + 2 : Nat) = 22 from rfl, show (20 + 3 : Nat) = 23 from rfl] at r20
  have r21 := my5_a_recursion 21
  rw [show (21 + 1 : Nat) = 22 from rfl, show (21 + 2 : Nat) = 23 from rfl, show (21 + 3 : Nat) = 24 from rfl] at r21
  omega

/-- `a24 = 2335298816` (one-wave survivor count at row 24).  LABEL: NEW (the recursion L976 on the table L1078). -/
theorem op114_n7_a24 : my5A 24 = 2335298816 := by
  have t := my5_a_table
  have r7 := my5_a_recursion 7
  rw [show (7 + 1 : Nat) = 8 from rfl, show (7 + 2 : Nat) = 9 from rfl, show (7 + 3 : Nat) = 10 from rfl] at r7
  have r8 := my5_a_recursion 8
  rw [show (8 + 1 : Nat) = 9 from rfl, show (8 + 2 : Nat) = 10 from rfl, show (8 + 3 : Nat) = 11 from rfl] at r8
  have r9 := my5_a_recursion 9
  rw [show (9 + 1 : Nat) = 10 from rfl, show (9 + 2 : Nat) = 11 from rfl, show (9 + 3 : Nat) = 12 from rfl] at r9
  have r10 := my5_a_recursion 10
  rw [show (10 + 1 : Nat) = 11 from rfl, show (10 + 2 : Nat) = 12 from rfl, show (10 + 3 : Nat) = 13 from rfl] at r10
  have r11 := my5_a_recursion 11
  rw [show (11 + 1 : Nat) = 12 from rfl, show (11 + 2 : Nat) = 13 from rfl, show (11 + 3 : Nat) = 14 from rfl] at r11
  have r12 := my5_a_recursion 12
  rw [show (12 + 1 : Nat) = 13 from rfl, show (12 + 2 : Nat) = 14 from rfl, show (12 + 3 : Nat) = 15 from rfl] at r12
  have r13 := my5_a_recursion 13
  rw [show (13 + 1 : Nat) = 14 from rfl, show (13 + 2 : Nat) = 15 from rfl, show (13 + 3 : Nat) = 16 from rfl] at r13
  have r14 := my5_a_recursion 14
  rw [show (14 + 1 : Nat) = 15 from rfl, show (14 + 2 : Nat) = 16 from rfl, show (14 + 3 : Nat) = 17 from rfl] at r14
  have r15 := my5_a_recursion 15
  rw [show (15 + 1 : Nat) = 16 from rfl, show (15 + 2 : Nat) = 17 from rfl, show (15 + 3 : Nat) = 18 from rfl] at r15
  have r16 := my5_a_recursion 16
  rw [show (16 + 1 : Nat) = 17 from rfl, show (16 + 2 : Nat) = 18 from rfl, show (16 + 3 : Nat) = 19 from rfl] at r16
  have r17 := my5_a_recursion 17
  rw [show (17 + 1 : Nat) = 18 from rfl, show (17 + 2 : Nat) = 19 from rfl, show (17 + 3 : Nat) = 20 from rfl] at r17
  have r18 := my5_a_recursion 18
  rw [show (18 + 1 : Nat) = 19 from rfl, show (18 + 2 : Nat) = 20 from rfl, show (18 + 3 : Nat) = 21 from rfl] at r18
  have r19 := my5_a_recursion 19
  rw [show (19 + 1 : Nat) = 20 from rfl, show (19 + 2 : Nat) = 21 from rfl, show (19 + 3 : Nat) = 22 from rfl] at r19
  have r20 := my5_a_recursion 20
  rw [show (20 + 1 : Nat) = 21 from rfl, show (20 + 2 : Nat) = 22 from rfl, show (20 + 3 : Nat) = 23 from rfl] at r20
  have r21 := my5_a_recursion 21
  rw [show (21 + 1 : Nat) = 22 from rfl, show (21 + 2 : Nat) = 23 from rfl, show (21 + 3 : Nat) = 24 from rfl] at r21
  omega


/- **THE GROWTH RATIOS AS EXACT INTEGER BOUNDS (rows 12..23).**  Two-wave: `2236/1000 < bₙ₊₁/bₙ < 2237/1000`;
one-wave: `2481/1000 < aₙ₊₁/aₙ < 2482/1000`; and at every one of these rows the two-wave ratio is below the
one-wave ratio: `bₙ₊₁·aₙ < aₙ₊₁·bₙ`.  (Module 0035: ρ₂ ≈ 2.23669, ρ₁ ≈ 2.48119.)  LABEL: NEW, kernel-decided. -/
/-- Row 12: `2236/1000 < b13/b12 < 2237/1000`, `2481/1000 < a13/a12 < 2482/1000`, and
`b13·a12 < a13·b12` (two-wave growth strictly below one-wave growth).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_ratio_12 :
    2236 * my5B 12 < 1000 * my5B 13 ∧ 1000 * my5B 13 < 2237 * my5B 12 ∧
      2481 * my5A 12 < 1000 * my5A 13 ∧ 1000 * my5A 13 < 2482 * my5A 12 ∧
      my5B 13 * my5A 12 < my5A 13 * my5B 12 := by
  rw [op114_n7_b12, op114_n7_b13, op114_n7_a12, op114_n7_a13]
  decide

/-- Row 13: `2236/1000 < b14/b13 < 2237/1000`, `2481/1000 < a14/a13 < 2482/1000`, and
`b14·a13 < a14·b13` (two-wave growth strictly below one-wave growth).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_ratio_13 :
    2236 * my5B 13 < 1000 * my5B 14 ∧ 1000 * my5B 14 < 2237 * my5B 13 ∧
      2481 * my5A 13 < 1000 * my5A 14 ∧ 1000 * my5A 14 < 2482 * my5A 13 ∧
      my5B 14 * my5A 13 < my5A 14 * my5B 13 := by
  rw [op114_n7_b13, op114_n7_b14, op114_n7_a13, op114_n7_a14]
  decide

/-- Row 14: `2236/1000 < b15/b14 < 2237/1000`, `2481/1000 < a15/a14 < 2482/1000`, and
`b15·a14 < a15·b14` (two-wave growth strictly below one-wave growth).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_ratio_14 :
    2236 * my5B 14 < 1000 * my5B 15 ∧ 1000 * my5B 15 < 2237 * my5B 14 ∧
      2481 * my5A 14 < 1000 * my5A 15 ∧ 1000 * my5A 15 < 2482 * my5A 14 ∧
      my5B 15 * my5A 14 < my5A 15 * my5B 14 := by
  rw [op114_n7_b14, op114_n7_b15, op114_n7_a14, op114_n7_a15]
  decide

/-- Row 15: `2236/1000 < b16/b15 < 2237/1000`, `2481/1000 < a16/a15 < 2482/1000`, and
`b16·a15 < a16·b15` (two-wave growth strictly below one-wave growth).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_ratio_15 :
    2236 * my5B 15 < 1000 * my5B 16 ∧ 1000 * my5B 16 < 2237 * my5B 15 ∧
      2481 * my5A 15 < 1000 * my5A 16 ∧ 1000 * my5A 16 < 2482 * my5A 15 ∧
      my5B 16 * my5A 15 < my5A 16 * my5B 15 := by
  rw [op114_n7_b15, op114_n7_b16, op114_n7_a15, op114_n7_a16]
  decide

/-- Row 16: `2236/1000 < b17/b16 < 2237/1000`, `2481/1000 < a17/a16 < 2482/1000`, and
`b17·a16 < a17·b16` (two-wave growth strictly below one-wave growth).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_ratio_16 :
    2236 * my5B 16 < 1000 * my5B 17 ∧ 1000 * my5B 17 < 2237 * my5B 16 ∧
      2481 * my5A 16 < 1000 * my5A 17 ∧ 1000 * my5A 17 < 2482 * my5A 16 ∧
      my5B 17 * my5A 16 < my5A 17 * my5B 16 := by
  rw [op114_n7_b16, op114_n7_b17, op114_n7_a16, op114_n7_a17]
  decide

/-- Row 17: `2236/1000 < b18/b17 < 2237/1000`, `2481/1000 < a18/a17 < 2482/1000`, and
`b18·a17 < a18·b17` (two-wave growth strictly below one-wave growth).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_ratio_17 :
    2236 * my5B 17 < 1000 * my5B 18 ∧ 1000 * my5B 18 < 2237 * my5B 17 ∧
      2481 * my5A 17 < 1000 * my5A 18 ∧ 1000 * my5A 18 < 2482 * my5A 17 ∧
      my5B 18 * my5A 17 < my5A 18 * my5B 17 := by
  rw [op114_n7_b17, op114_n7_b18, op114_n7_a17, op114_n7_a18]
  decide

/-- Row 18: `2236/1000 < b19/b18 < 2237/1000`, `2481/1000 < a19/a18 < 2482/1000`, and
`b19·a18 < a19·b18` (two-wave growth strictly below one-wave growth).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_ratio_18 :
    2236 * my5B 18 < 1000 * my5B 19 ∧ 1000 * my5B 19 < 2237 * my5B 18 ∧
      2481 * my5A 18 < 1000 * my5A 19 ∧ 1000 * my5A 19 < 2482 * my5A 18 ∧
      my5B 19 * my5A 18 < my5A 19 * my5B 18 := by
  rw [op114_n7_b18, op114_n7_b19, op114_n7_a18, op114_n7_a19]
  decide

/-- Row 19: `2236/1000 < b20/b19 < 2237/1000`, `2481/1000 < a20/a19 < 2482/1000`, and
`b20·a19 < a20·b19` (two-wave growth strictly below one-wave growth).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_ratio_19 :
    2236 * my5B 19 < 1000 * my5B 20 ∧ 1000 * my5B 20 < 2237 * my5B 19 ∧
      2481 * my5A 19 < 1000 * my5A 20 ∧ 1000 * my5A 20 < 2482 * my5A 19 ∧
      my5B 20 * my5A 19 < my5A 20 * my5B 19 := by
  rw [op114_n7_b19, op114_n7_b20, op114_n7_a19, op114_n7_a20]
  decide

/-- Row 20: `2236/1000 < b21/b20 < 2237/1000`, `2481/1000 < a21/a20 < 2482/1000`, and
`b21·a20 < a21·b20` (two-wave growth strictly below one-wave growth).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_ratio_20 :
    2236 * my5B 20 < 1000 * my5B 21 ∧ 1000 * my5B 21 < 2237 * my5B 20 ∧
      2481 * my5A 20 < 1000 * my5A 21 ∧ 1000 * my5A 21 < 2482 * my5A 20 ∧
      my5B 21 * my5A 20 < my5A 21 * my5B 20 := by
  rw [op114_n7_b20, op114_n7_b21, op114_n7_a20, op114_n7_a21]
  decide

/-- Row 21: `2236/1000 < b22/b21 < 2237/1000`, `2481/1000 < a22/a21 < 2482/1000`, and
`b22·a21 < a22·b21` (two-wave growth strictly below one-wave growth).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_ratio_21 :
    2236 * my5B 21 < 1000 * my5B 22 ∧ 1000 * my5B 22 < 2237 * my5B 21 ∧
      2481 * my5A 21 < 1000 * my5A 22 ∧ 1000 * my5A 22 < 2482 * my5A 21 ∧
      my5B 22 * my5A 21 < my5A 22 * my5B 21 := by
  rw [op114_n7_b21, op114_n7_b22, op114_n7_a21, op114_n7_a22]
  decide

/-- Row 22: `2236/1000 < b23/b22 < 2237/1000`, `2481/1000 < a23/a22 < 2482/1000`, and
`b23·a22 < a23·b22` (two-wave growth strictly below one-wave growth).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_ratio_22 :
    2236 * my5B 22 < 1000 * my5B 23 ∧ 1000 * my5B 23 < 2237 * my5B 22 ∧
      2481 * my5A 22 < 1000 * my5A 23 ∧ 1000 * my5A 23 < 2482 * my5A 22 ∧
      my5B 23 * my5A 22 < my5A 23 * my5B 22 := by
  rw [op114_n7_b22, op114_n7_b23, op114_n7_a22, op114_n7_a23]
  decide

/-- Row 23: `2236/1000 < b24/b23 < 2237/1000`, `2481/1000 < a24/a23 < 2482/1000`, and
`b24·a23 < a24·b23` (two-wave growth strictly below one-wave growth).  LABEL: NEW, kernel-decided. -/
theorem op114_n7_ratio_23 :
    2236 * my5B 23 < 1000 * my5B 24 ∧ 1000 * my5B 24 < 2237 * my5B 23 ∧
      2481 * my5A 23 < 1000 * my5A 24 ∧ 1000 * my5A 24 < 2482 * my5A 23 ∧
      my5B 24 * my5A 23 < my5A 24 * my5B 23 := by
  rw [op114_n7_b23, op114_n7_b24, op114_n7_a23, op114_n7_a24]
  decide


/- Axioms of every public theorem: -/
#print axioms op114_n7_state
#print axioms op114_n7_carry_zero
#print axioms op114_n7_carry_lt_four_all
#print axioms op114_n7_state_lt_four
#print axioms op114_n7_state_zero
#print axioms op114_n7_product_edge
#print axioms op114_n7_upper_digit
#print axioms op114_n7_edge_allowed_iff
#print axioms op114_n7_two_wave_bad_trace_iff_edges
#print axioms op114_n7_state_eq_walk
#print axioms op114_n7_two_wave_bad_trace_iff
#print axioms op114_n7_no_two_wave_bad_trace_iff
#print axioms op114_n7_two_wave_subset_one_wave
#print axioms op114_n7_two_wave_subset_one_wave_upper
#print axioms op114_n7_no_two_wave_bad_of_witness
#print axioms op114_n7_no_two_wave_bad_of_upper_witness
#print axioms op114_n7_happy_cell_iff_gate
#print axioms op114_n7_witness_carry
#print axioms op114_n7_overlap_shared_digit_two
#print axioms op114_n7_overlap_iff_gate
#print axioms op114_n7_witness_has_digit_two
#print axioms op114_n7_witness_lifts_digit_two
#print axioms op114_n7_overlap_gate_or_cascade
#print axioms op114_n7_power_two_wave_forces_digit_two
#print axioms op114_n7_four_pow_succ
#print axioms op114_n7_no_bad_trace_iff_witness_pair
#print axioms op114_n7_no_bad_trace_forces_power_two_wave
#print axioms op114_n7_no_bad_trace_forces_digit_two
#print axioms op114_n7_digit_zero_of_length
#print axioms op114_n7_bad_pair_of_length
#print axioms op114_n7_pow0_complete_bad
#print axioms op114_n7_pow1_complete_bad
#print axioms op114_n7_pow2_complete_bad
#print axioms op114_n7_pow3_complete_bad
#print axioms op114_n7_pow4_complete_bad
#print axioms op114_n7_pow7_complete_bad
#print axioms op114_n7_two_wave_bad_trace_pow0
#print axioms op114_n7_two_wave_bad_trace_pow1
#print axioms op114_n7_two_wave_bad_trace_pow2
#print axioms op114_n7_two_wave_bad_trace_pow3
#print axioms op114_n7_two_wave_bad_trace_pow_le_three
#print axioms op114_n7_pow_seven_complete_bad
#print axioms op114_n7_pow_seven_digit_row_two
#print axioms op114_n7_pow_seven_no_gate
#print axioms op114_n7_pow_eight_gate_row_four
#print axioms op114_n7_witness_of_pow_eight
#print axioms op114_n7_pow_six_gate_row_two
#print axioms op114_n7_witness_of_pow_six
#print axioms op114_n7_pow_seven_not_two_wave_bad
#print axioms op114_n7_power_two_wave_not_converse
#print axioms op114_n7_four_pow_mod_27_period
#print axioms op114_n7_four_pow_nine_mul
#print axioms op114_n7_four_pow_mod_27
#print axioms op114_n7_div_nine_mod_three
#print axioms op114_n7_gate_row_two_iff
#print axioms op114_n7_four_pow_mod_three
#print axioms op114_n7_no_gate_rows_zero_one
#print axioms op114_n7_witness_row_two_iff
#print axioms op114_n7_pow_five_six_bad_from_row_three
#print axioms op114_n7_pow_five_six_row_two_only
#print axioms op114_n7_climb_iff
#print axioms op114_n7_witness_of_climb
#print axioms op114_n7_no_bad_trace_of_climb
#print axioms op114_n7_target_of_two_wave_statement
#print axioms op114_n7_alternation_gap
#print axioms op114_n7_alternation_at_seven
#print axioms op114_n7_next_power_witness_not_pair
#print axioms op114_n7_digit_without_pair
#print axioms op114_n7_climb_lifts_digit
#print axioms op114_n7_climb_transports_of_pure
#print axioms op114_n7_climb_base_8
#print axioms op114_n7_climb_base_9
#print axioms op114_n7_climb_base_10
#print axioms op114_n7_climb_base_11
#print axioms op114_n7_climb_base_12
#print axioms op114_n7_climb_base_13
#print axioms op114_n7_climb_base_14
#print axioms op114_n7_climb_base_15
#print axioms op114_n7_climb_base_16
#print axioms op114_n7_climb_base_17
#print axioms op114_n7_climb_base_18
#print axioms op114_n7_climb_base_19
#print axioms op114_n7_climb_base_20
#print axioms op114_n7_climb_base_21
#print axioms op114_n7_climb_base_22
#print axioms op114_n7_climb_base_23
#print axioms op114_n7_climb_base_24
#print axioms op114_n7_climb_base_25
#print axioms op114_n7_climb_base_26
#print axioms op114_n7_climb_base_27
#print axioms op114_n7_climb_base_28
#print axioms op114_n7_climb_base_29
#print axioms op114_n7_climb_base_30
#print axioms op114_n7_climb_base_8_30
#print axioms op114_n7_thin
#print axioms op114_n7_thin_strict
#print axioms op114_n7_witness_thirteen
#print axioms op114_n7_b12
#print axioms op114_n7_b13
#print axioms op114_n7_b14
#print axioms op114_n7_b15
#print axioms op114_n7_b16
#print axioms op114_n7_b17
#print axioms op114_n7_b18
#print axioms op114_n7_b19
#print axioms op114_n7_b20
#print axioms op114_n7_b21
#print axioms op114_n7_b22
#print axioms op114_n7_b23
#print axioms op114_n7_b24
#print axioms op114_n7_a12
#print axioms op114_n7_a13
#print axioms op114_n7_a14
#print axioms op114_n7_a15
#print axioms op114_n7_a16
#print axioms op114_n7_a17
#print axioms op114_n7_a18
#print axioms op114_n7_a19
#print axioms op114_n7_a20
#print axioms op114_n7_a21
#print axioms op114_n7_a22
#print axioms op114_n7_a23
#print axioms op114_n7_a24
#print axioms op114_n7_ratio_12
#print axioms op114_n7_ratio_13
#print axioms op114_n7_ratio_14
#print axioms op114_n7_ratio_15
#print axioms op114_n7_ratio_16
#print axioms op114_n7_ratio_17
#print axioms op114_n7_ratio_18
#print axioms op114_n7_ratio_19
#print axioms op114_n7_ratio_20
#print axioms op114_n7_ratio_21
#print axioms op114_n7_ratio_22
#print axioms op114_n7_ratio_23
