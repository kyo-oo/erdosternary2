/-
rA17c_audit2.lean — SELECTOR ROUND r17c — THE SECOND VACUITY AUDIT: THE NAMED HYPOTHESES THAT ENTERED
THE LANE AFTER ROUND 12, THEIR CLASS, AND THE RELATIONS BETWEEN THEM (Operation 114, session 3).

Lean 4.33.0-rc2 core only.  This file imports the lane modules that define the hypotheses audited
here (every imported module sorts before this file).  No placeholders, no new axioms, no
kernel-bypass tactics, no `exponentiation.threshold` option: the kernel evaluations below are the
level-3 table of `SurvivorCount` (a closed list), the four pin congruences of Part 5 (through
`R8C.cutModB`) and the four digit receipts of Part 5 (one modular digit per row, through
`R7B.digitMod`); the kernel never forms a power 4 ^ K.

THE METHOD (as in rA12b_audit.lean).  For every hypothesis H of the list, exactly one class:
  (a) REFUTED — a theorem `refuted_H : ¬ H` with the smallest counterexample;
  (b) A CONSEQUENCE OF THE GATE — `R1D.Gate → H` (a receipt that H is not stronger than the gate);
  (c) A FORM OF THE GATE — `H → R1D.Gate`;
  (d) A DISJUNCT OF A PROVED DICHOTOMY `H ∨ H' ∨ R1D.Gate`;
  (e) NONE OF THE ABOVE — the strongest proved relation and the name of the open implication.
Every relation marked "proved" is a theorem of this file or of the lane.

THE AUDIT TABLE (hypothesis | module | class | theorem).
  1  NoAdjacentShadows          | R15D | (b) | `R15D.no_adjacent_of_gate` (lane); the converse
     `NoAdjacentShadows → Gate` is open (the statement forbids pairs only; a lone quiet power is
     not excluded).  Exact arithmetic: the only adjacent pair of quiet powers below 3 ^ 8 is
     (0, 1); of the 233 adjacent pairs of classes of level 13, every pair other than the paid pair
     has a member with a digit 2 by column 23.
  2  StaircaseLaw               | R16B | (e) | consequences: `R16B.final_statement` (lane) and
     `staircase_law_gives_head_hypotheses` (new: the law implies the four firing hypotheses of
     R16A); `erdos_of_staircase_and_rgc` (new: with `ResidualGhostCompression` it is the gate);
     `staircase_receipts_eight` (new: the law for s = 7, 8).  Open: `Gate → StaircaseLaw` (the gate
     says nothing about the row of the first digit 2) and `StaircaseLaw → Gate` (the law speaks
     about the pinned classes only; the u*-stratum stays).  Neither direction is a theorem.
  3  PositionThird              | R16B | THEOREM (`position_third`; hence (b) trivially): the
     count is the digit-box count 3 ^ (k − 2) under the bijection c ↦ c · u*.
  4  SurvivorCount              | R16B | THEOREM (`survivor_count`; hence (b) trivially): the
     count is the digit-box count 2 ^ (s + 1) under the same bijection.  Its level-3 instance is
     the kernel table `survivors_three`; the two pinned classes of `R16B.collapse_level5_slice`
     (58 and 43 modulo 243) are the two all-generation survivors of level 3 whose top digit is 1
     (`pins_are_survivors`), and every class pinned at level 5 is one of the sixteen generation-3
     survivors (`pinned_classes_survive_three`): the level-5 slice of the collapse speaks about two
     survivors of the counting theorem.  `SurvivorCount` is removed from the hypothesis list.
  5  NoThirdClass               | R16B | THEOREM (`R16B.no_third_class`, lane).
  6  NoNaturalPin               | R16B | (e) | `R16B.lane_of_no_natural_pin` (lane);
     `no_natural_pin_vacates` (new: the five thin-core hypotheses of R16A hold vacuously under
     it); `gate_of_rgc_and_no_natural_pin` (new: with `ResidualGhostCompression` it is the gate);
     `gate_of_ustar_lane_and_no_natural_pin` (new); `no_natural_pin_of_no_thin_core` (new);
     `no_pin_seven_below`, `no_pin_one_below` (new kernel receipts).  Open: it is the statement
     that the 3-adic number −m' / (2 Λ) is not a natural number (m' ∈ {1, 7}); the rider cores
     do not stabilise through level 60 (exact arithmetic).  The twelve `R16B.pin_receipts` are
     receipts about fixed representatives at fixed levels; they are consistent with the
     hypothesis and decide nothing about it.
  7  RiderWindow                | R16A | (e) | `rider_window_of_ghost_ray` (new: the window of
     the rider of a ghost ray, vacuous for the four non-pinned riders);
     `no_natural_pin_vacates` (new: implied by `NoNaturalPin`, vacuously); `R16A.rider_window_head4`
     and `rider_window_head1` (lane).  Open: `Gate → RiderWindow` (the gate says nothing about
     the deep rows of the members of thin cores).
  8  Head4Fire                  | R16A | (e) | implied by `StaircaseLaw`
     (`staircase_law_gives_head_hypotheses`) and by `NoNaturalPin` (`no_natural_pin_vacates`);
     `R16A.pin_one_dead_of_fire` (lane); `erdos_of_staircase_and_rgc` (new).  Open: `Gate → Head4Fire`.
  9  Head4FirstTwo              | R16A | (e) | as 8; `head4_first_two_iff_zone` (new: the
     hypothesis is the cleanliness of the zone rows 2σ + 3 .. head4Row σ − 1, the rows up to
     2σ + 2 being `R16A.window_clean_pin_one`).  `Head4Fire → Head4FirstTwo` and the converse are
     both open (the lane proves neither; exact arithmetic: both hold through σ = 8).
 10  Head1Fire                  | R16A | (e) | as 8, for the pin −7 (`R16A.pin_seven_dead_of_fire`).
 11  Head1FirstTwo              | R16A | (e) | as 9 (`head1_first_two_iff_zone`, `R16A.window_clean_pin_seven`).
 12  ResidualGhostCompression   | R16A | (b) | `rgc_of_gate` (vacuous: under the gate no exponent
     above 500 is a shadow); `thin_pin_of_shadow` (new: under it every shadow above 500 has a
     natural thin pin as its three-free core — this uses the PROVED six-exclusion lane
     `R16A.six_exclusion_lane`, so neither `ResidualGhostCompression` nor the six-exclusion lane
     implies the other in a non-trivial way); `gate_of_rgc_and_no_natural_pin` (new);
     `erdos_of_staircase_and_rgc` (new).  Open: `ResidualGhostCompression → Gate` (it is the gate
     exactly when no natural thin pin exists, or under the staircase law).
 13  tailF_row_primitive        | R15A | (b) | `row_primitive_of_gate` (new); with the tower
     primitive it is the gate (`R15A.tailF_of_row_and_tower`, lane).  Open: the converse (the
     row primitive speaks about the three-free cores congruent to 1 or 4 modulo 9 only).
 14  tailF_row_primitive_mod243 | R15A | (b) | `row_mod243_of_gate` (new, through
     `R15A.tailF_row_primitive_mod243_of_row`); with the tower primitive it is the gate
     (`R15A.tailF_of_tower_and_row_mod243`, lane).
 15  tailF_tower_primitive      | R15A | (e) | `R15A.tailF_of_row_and_tower` (lane: with the row
     primitive it is the gate).  Open: `Gate → tailF_tower_primitive`.  The dodge hypothesis of
     the tower primitive covers the rows s + 3 .. 2s + 1 only; the sheet row 2s + 2 is not covered
     (exact arithmetic: at every s ≥ 1 some dodging core fires first at the sheet row), so a
     digit 2 beyond the sheet does not follow from the gate by the first-fire argument.
 16  NoThinCore                 | R12B | (e) | `R12B.gate_of_ustar_lane_of_no_thin_core` (lane);
     `no_natural_pin_of_no_thin_core` (new); with `ResidualGhostCompression` it is the gate
     (`gate_of_rgc_and_no_thin_core`, new, through 6).
The modules rA13a_stream, rA14a_tailiso, rA14b_climbfamily, rA14c_crown2 and rA15b_deep24 define
no new universal `def … : Prop` hypothesis: rA13a and rA14a define predicates on exponents
(`uStarStream`, `Navigation`, `HappyCell`), rA14b defines predicates on cores (`EternallyShadowed`,
`CantorianPower`, `wave3_deep_member`, `NeverFiringTower`) whose universal statements are the
gate or receipts already audited in rA12b and rA14c, rA14c is the final ledger and rA15b the kill
bound through D = 24 (`R7C.KillBound5`, audited in rA12b).

Exact arithmetic (`../scripts/r17c_check.py`, `python3 -I`; all MATCH, 0 MISMATCH):
  A. the two counting theorems: `PositionThird` for k = 2 .. 12 and `SurvivorCount` for s = 1 .. 7,
     with the box bijections behind them; the staircase law on all lifts of the two pinned classes
     for s = 3 .. 9 (the receipts of Part 5 are s = 7, 8); the four firing hypotheses and the rider
     window on the level-(2σ + 4) cores of the two pins for σ ≤ 8; the rider window under the six
     ghost rays below 3 ^ 9; no natural thin pin below 3 ^ 12 at either pin (the rider cores do not
     stabilise through level 60); the two rider-core receipts of Part 6; the row primitive on the
     three-free cores 500 < core < 3 ^ 10 congruent to 1 or 4 modulo 9; the dodge hypothesis of the
     tower primitive does not cover the sheet row (s = 1 .. 5).
  B. the negations of the class-(b) hypotheses on the same range: `NoAdjacentShadows` through the
     233 pairs of classes of level 13 below 3 ^ 12 (one member of every pair other than the paid
     pair has a digit 2 by column 23) and the only adjacent pair of quiet powers below 3 ^ 8;
     `ResidualGhostCompression` has no instance below 3 ^ 12 (every class of level 13 other than
     0, 1, 4 has a digit 2 by column 40); the row primitive holds on its whole tested range.
-/

import spine
import quiet_tree
import r1a_roof
import r1b_runs
import r1d_statement
import r4b_phi
import r5b_order
import r6a_selector
import r6c_cube
import r7b_modpow
import r8c_omegatail
import r9a_crown
import r10b_rider
import r9z_r10b_rider_lanes
import rA11a_ustar
import rA12b_audit
import rA13a_stream
import rA14a_tailiso
import rA15a_tower
import rA15d_adjacent
import rA16a_sixexclusions
import rA16b_parity

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace R17C

/-! ### Part 0 — digit and list helpers -/

/-- `3` divides `3 ^ n` for `n ≥ 1`. -/
theorem three_dvd_three_pow (n : Nat) (hn : 1 ≤ n) : 3 ∣ 3 ^ n := by
  have h := Nat.pow_dvd_pow 3 hn
  rwa [Nat.pow_one] at h

/-- A DIGIT 2 PUTS ITS WINDOW IN THE TOP THIRD (the converse of `R8C.window_two`). -/
theorem window_of_digit_two (x n : Nat) (h : d n x = 2) : 2 * 3 ^ n ≤ x % 3 ^ (n + 1) := by
  have hs := R1B.mod_split x n
  rw [h] at hs
  have hp := three_pow_pos n
  omega

/-- Adding a power of three leaves the digits below it unchanged. -/
theorem digit_add_pow (a n i : Nat) (hi : i < n) : d i (a + 3 ^ n) = d i a := by
  apply digit_eq_of_mod (k := i + 1) (p := i) (Nat.le_refl _)
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 (show i + 1 ≤ n by omega)),
    Nat.add_zero, Nat.mod_mod]

/-- Column 0 of `1 + 3 x` is 1. -/
theorem one_add_three_zero (x : Nat) : d 0 (1 + 3 * x) = 1 := by
  rw [R6C.digit_zero]
  omega

/-- Column i ≥ 1 of `1 + 3 x` is column i − 1 of x. -/
theorem one_add_three_succ (x i : Nat) (hi : 1 ≤ i) : d i (1 + 3 * x) = d (i - 1) x := by
  have h := R4B.digit_shift_down (1 + 3 * x) (i - 1)
  have hdiv : (1 + 3 * x) / 3 = x := by
    rw [Nat.add_mul_div_left 1 x (by decide)]
    omega
  rw [hdiv, show i - 1 + 1 = i from Nat.sub_add_cancel hi] at h
  exact h.symm

/-- The length of a flat map is the sum of the lengths. -/
theorem length_flatMap {α β : Type} (f : α → List β) : ∀ l : List α,
    (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

/-! ### Part 1 — `PositionThird` is a theorem -/

/-- THE DIGITS OF THE BOX `(1 + 3 w) + 3 ^ (k − 1) · t` for `w < 3 ^ (k − 2)`, `t < 3`, `k ≥ 2`:
column 0 is 1, column k − 1 is t, and the box is below `3 ^ k`. -/
theorem box_digits (k w t : Nat) (hk : 2 ≤ k) (hw : w < 3 ^ (k - 2)) (ht : t < 3) :
    (1 + 3 * w + 3 ^ (k - 1) * t) % 3 = 1 ∧
    d (k - 1) (1 + 3 * w + 3 ^ (k - 1) * t) = t ∧
    1 + 3 * w + 3 ^ (k - 1) * t < 3 ^ k := by
  have hp : 3 ^ (k - 1) = 3 ^ (k - 2) * 3 := by
    rw [show k - 1 = (k - 2) + 1 from by omega, Nat.pow_add, Nat.pow_one]
  have hq : 3 ^ k = 3 ^ (k - 1) * 3 := by
    have h1 : 3 ^ (k - 1 + 1) = 3 ^ (k - 1) * 3 := by rw [Nat.pow_add, Nat.pow_one]
    rw [show k - 1 + 1 = k from by omega] at h1
    exact h1
  have hlow : 1 + 3 * w < 3 ^ (k - 1) := by omega
  have hd : 3 ∣ 3 ^ (k - 1) * t := Nat.dvd_mul_right_of_dvd (three_dvd_three_pow (k - 1) (by omega)) _
  refine ⟨?_, ?_, ?_⟩
  · have hm : (1 + 3 * w + 3 ^ (k - 1) * t) % 3 = (1 + 3 * w) % 3 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
    rw [hm]
    omega
  · rw [digit_add_shift (k - 1) (1 + 3 * w) t, R1A.digit_zero_of_lt hlow, Nat.zero_add,
      Nat.mod_eq_of_lt ht]
  · have htm : 3 ^ (k - 1) * t ≤ 3 ^ (k - 1) * 2 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_two] at htm
    omega

/-- THE DECOMPOSITION OF THE BOX: a number below `3 ^ k` (k ≥ 2) with digit 1 in column 0 and
digit 2 in column k − 1 is the box of its middle digits. -/
theorem box_decomp (k y : Nat) (hk : 2 ≤ k) (hlt : y < 3 ^ k) (h1 : y % 3 = 1)
    (ht : d (k - 1) y = 2) : ∃ w, w < 3 ^ (k - 2) ∧ y = 1 + 3 * w + 3 ^ (k - 1) * 2 := by
  have hs := R1B.mod_split y (k - 1)
  rw [show k - 1 + 1 = k from by omega, Nat.mod_eq_of_lt hlt, ht] at hs
  have hr : y % 3 ^ (k - 1) < 3 ^ (k - 1) := Nat.mod_lt _ (three_pow_pos _)
  have hr3 : y % 3 ^ (k - 1) % 3 = 1 := by
    rw [Nat.mod_mod_of_dvd y (three_dvd_three_pow (k - 1) (by omega))]
    exact h1
  have hp : 3 ^ (k - 1) = 3 ^ (k - 2) * 3 := by
    rw [show k - 1 = (k - 2) + 1 from by omega, Nat.pow_add, Nat.pow_one]
  obtain ⟨w, hw⟩ : ∃ w, y % 3 ^ (k - 1) = 1 + 3 * w := ⟨(y % 3 ^ (k - 1) - 1) / 3, by omega⟩
  refine ⟨w, ?_, ?_⟩
  · omega
  · omega

/-- The class of the box `w` at level `k`: the unit class whose u*-multiple is the box. -/
def fireBox (k w : Nat) : Nat := (R11A.ustarInv k * (1 + 3 * w + 3 ^ (k - 1) * 2)) % 3 ^ k

/-- The inverse of u* is congruent to 1 modulo 3. -/
theorem ustarInv_mod_three (k : Nat) (hk : 1 ≤ k) : R11A.ustarInv k % 3 = 1 := by
  have h := (R11A.ustarInv_spec k hk).2
  have hm := Nat.mod_mod_of_dvd (R11A.ustar k * R11A.ustarInv k) (three_dvd_three_pow k hk)
  rw [h] at hm
  rw [Nat.mul_mod, R11A.ustar_mod_three k hk] at hm
  have hl : R11A.ustarInv k % 3 < 3 := Nat.mod_lt _ (by decide)
  omega

/-- The u*-multiple of a box class is the box, modulo `3 ^ k`. -/
theorem ustar_mul_fireBox (k w : Nat) (hk : 1 ≤ k) :
    R11A.ustar k * fireBox k w % 3 ^ k = (1 + 3 * w + 3 ^ (k - 1) * 2) % 3 ^ k := by
  unfold fireBox
  rw [R11A.mul_mod_right_cancel, R11A.mul_inv_cancel _ _ _ _ (R11A.ustarInv_spec k hk).2]

/-- The box classes are residues below `3 ^ k`. -/
theorem fireBox_lt (k w : Nat) : fireBox k w < 3 ^ k := Nat.mod_lt _ (three_pow_pos _)

/-- The box classes are unit classes. -/
theorem fireBox_unit (k w : Nat) (hk : 2 ≤ k) : fireBox k w % 3 = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hm := Nat.mod_mod_of_dvd (R11A.ustarInv k * (1 + 3 * w + 3 ^ (k - 1) * 2))
    (three_dvd_three_pow k hk1)
  unfold fireBox
  rw [Nat.mul_mod _ _ 3, ustarInv_mod_three k hk1, Nat.one_mul, Nat.mod_mod] at hm
  have hbd : (1 + 3 * w + 3 ^ (k - 1) * 2) % 3 = 1 := by
    have hpow : 3 ^ (k - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (three_dvd_three_pow (k - 1) (by omega))
    have h1 : 3 ^ (k - 1) * 2 % 3 = 0 := by
      rw [Nat.mul_mod _ _ 3, hpow, Nat.zero_mul, Nat.zero_mod]
    rw [Nat.add_mod, h1, Nat.add_zero]
    omega
  omega

/-- The u*-multiple of a box class carries the digit 2 in column k − 1. -/
theorem fireBox_digit (k w : Nat) (hk : 2 ≤ k) (hw : w < 3 ^ (k - 2)) :
    d (k - 1) (R11A.ustar k * fireBox k w) = 2 := by
  have hk1 : 1 ≤ k := by omega
  have h1 := digit_eq_of_mod (k := k) (p := k - 1) (by omega)
    (Nat.mod_mod (R11A.ustar k * fireBox k w) (3 ^ k))
  rw [ustar_mul_fireBox k w hk1] at h1
  have h2 := digit_eq_of_mod (k := k) (p := k - 1) (by omega)
    (Nat.mod_mod (1 + 3 * w + 3 ^ (k - 1) * 2) (3 ^ k))
  rw [h2] at h1
  exact h1.symm.trans (box_digits k w 2 hk hw (by decide)).2.1

/-- **POSITION THIRD IS A THEOREM** (the monolith's `omega_position_third`): for `k ≥ 2` exactly
`3 ^ (k − 2)` unit classes below `3 ^ k` fire at window position `k − 1`.  The classes c ↦ c · u*
are a bijection of the residues below `3 ^ k` (`R16B.ustar_mul_cancel`), and the classes whose
u*-multiple has digit 1 in column 0 and digit 2 in column k − 1 are the boxes
`(1 + 3 w) + 3 ^ (k − 1) · 2`, `w < 3 ^ (k − 2)` (`box_decomp`). -/
theorem position_third (k : Nat) (hk : 2 ≤ k) :
    ((List.range (3^k)).filter
        (fun c => c % 3 == 1 && R16B.trit3 (R16B.Lam k * c) (k-1) == 2)).length = 3^(k-2) := by
  have hk1 : 1 ≤ k := by omega
  have hcongr : ((List.range (3^k)).filter (fun c => c % 3 == 1 && R16B.trit3 (R16B.Lam k * c) (k-1) == 2)) =
      ((List.range (3^k)).filter (fun c => c % 3 == 1 && d (k-1) (R11A.ustar k * c) == 2)) := by
    refine List.filter_congr fun c _ => ?_
    show (c % 3 == 1 && R16B.trit3 (R16B.Lam k * c) (k-1) == 2) =
      (c % 3 == 1 && d (k-1) (R11A.ustar k * c) == 2)
    rw [R16B.trit3_eq, R16B.Lam_eq_ustar]
  rw [hcongr]
  have hmem : ∀ c : Nat,
      (c ∈ (List.range (3^k)).filter (fun c => c % 3 == 1 && d (k-1) (R11A.ustar k * c) == 2)) ↔
        c ∈ (List.range (3 ^ (k - 2))).map (fireBox k) := by
    intro c
    rw [List.mem_filter, List.mem_range, List.mem_map]
    constructor
    · intro h
      obtain ⟨hlt, hpred⟩ := h
      obtain ⟨hbe, htr⟩ := Bool.and_eq_true _ _ |>.mp hpred
      have hc1 : c % 3 = 1 := beq_iff_eq.mp hbe
      have hd2 : d (k - 1) (R11A.ustar k * c) = 2 := beq_iff_eq.mp htr
      have hylt : (R11A.ustar k * c) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (three_pow_pos _)
      have hdy : d (k - 1) ((R11A.ustar k * c) % 3 ^ k) = 2 :=
        (digit_eq_of_mod (k := k) (p := k - 1) (by omega) (Nat.mod_mod _ _)).trans hd2
      have hy3 : (R11A.ustar k * c) % 3 ^ k % 3 = 1 := by
        have hm := Nat.mod_mod_of_dvd (R11A.ustar k * c) (three_dvd_three_pow k hk1)
        rw [Nat.mul_mod _ _ 3, R11A.ustar_mod_three k hk1, Nat.one_mul, Nat.mod_mod] at hm
        have hc3 : c % 3 < 3 := Nat.mod_lt c (by decide)
        omega
      obtain ⟨w, hw, hyeq⟩ := box_decomp k ((R11A.ustar k * c) % 3 ^ k) hk hylt hy3 hdy
      refine ⟨w, List.mem_range.mpr hw, ?_⟩
      have hcmod : c % 3 ^ k = fireBox k w % 3 ^ k := by
        refine R16B.ustar_mul_cancel k hk1 c (fireBox k w) ?_
        rw [ustar_mul_fireBox k w hk1, ← hyeq]
        exact (Nat.mod_mod _ _).symm
      exact (hcmod.trans (Nat.mod_eq_of_lt (fireBox_lt k w))).symm.trans (Nat.mod_eq_of_lt hlt)
    · intro h
      obtain ⟨w, hw, hwc⟩ := h
      have hwlt : w < 3 ^ (k - 2) := List.mem_range.mp hw
      subst hwc
      refine ⟨fireBox_lt k w, ?_⟩
      exact Bool.and_eq_true _ _ |>.mpr
        ⟨beq_iff_eq.mpr (fireBox_unit k w hk), beq_iff_eq.mpr (fireBox_digit k w hk hwlt)⟩
  have hnodup : ((List.range (3 ^ (k - 2))).map (fireBox k)).Nodup := by
    refine nodup_map_of_inj _ _ List.nodup_range ?_
    intro a ha b hb hab
    have halt : a < 3 ^ (k - 2) := List.mem_range.mp ha
    have hblt : b < 3 ^ (k - 2) := List.mem_range.mp hb
    have h1 := ustar_mul_fireBox k a hk1
    have h2 := ustar_mul_fireBox k b hk1
    rw [← hab] at h2
    have hbox : (1 + 3 * a + 3 ^ (k - 1) * 2) % 3 ^ k = (1 + 3 * b + 3 ^ (k - 1) * 2) % 3 ^ k :=
      h1.symm.trans h2
    have hla : 1 + 3 * a + 3 ^ (k - 1) * 2 < 3 ^ k := (box_digits k a 2 hk halt (by decide)).2.2
    have hlb : 1 + 3 * b + 3 ^ (k - 1) * 2 < 3 ^ k := (box_digits k b 2 hk hblt (by decide)).2.2
    rw [Nat.mod_eq_of_lt hla, Nat.mod_eq_of_lt hlb] at hbox
    omega
  exact (length_eq_of_mem _ ((List.range (3 ^ (k - 2))).map (fireBox k))
    (nodup_filter _ _ List.nodup_range) hnodup hmem).trans
    (by rw [List.length_map, List.length_range])

/-- `R16B.PositionThird` holds. -/
theorem position_third_holds : R16B.PositionThird := fun k hk => position_third k hk

/-! ### Part 2 — `SurvivorCount` is a theorem -/

/-- The digit box of level n: the numbers below `3 ^ n` whose ternary digits are all 0 or 1. -/
def box01 : Nat → List Nat
  | 0 => [0]
  | n + 1 => (box01 n).flatMap (fun x => [x, x + 3 ^ n])

/-- The step of the digit box. -/
theorem box01_succ (n : Nat) : box01 (n + 1) = (box01 n).flatMap (fun x => [x, x + 3 ^ n]) := rfl

/-- The digit box of level n has `2 ^ n` members. -/
theorem box01_length : ∀ n : Nat, (box01 n).length = 2 ^ n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      have h2 : ((box01 n).map (fun a => ((fun x => [x, x + 3 ^ n]) a).length)).sum =
          (box01 n).length * 2 := sum_map_const _ 2 _ (fun a _ => rfl)
      rw [box01_succ, length_flatMap, h2, ih]
      exact (Nat.pow_succ 2 n).symm

/-- THE MEMBERS OF THE DIGIT BOX are below `3 ^ n` and have the digits 0 or 1 below column n. -/
theorem box01_spec : ∀ (n x : Nat), x ∈ box01 n → x < 3 ^ n ∧ ∀ i, i < n → d i x ≤ 1 := by
  intro n
  induction n with
  | zero =>
      intro x hx
      have hx' : x = 0 := List.mem_singleton.mp hx
      subst hx'
      exact ⟨by decide, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
      intro x hx
      rw [box01_succ, List.mem_flatMap] at hx
      obtain ⟨a, ha, hxa⟩ := hx
      obtain ⟨halt, hdig⟩ := ih a ha
      have hp : 3 ^ (n + 1) = 3 ^ n * 3 := by rw [Nat.pow_add, Nat.pow_one]
      rcases List.mem_cons.mp hxa with h | h
      · subst h
        refine ⟨by omega, fun i hi => ?_⟩
        by_cases hin : i < n
        · exact hdig i hin
        · have hin' : i = n := by omega
          rw [hin']
          have h0 := R1A.digit_zero_of_lt halt
          omega
      · have h' : x = a + 3 ^ n := List.mem_singleton.mp h
        subst h'
        refine ⟨by omega, fun i hi => ?_⟩
        by_cases hin : i < n
        · rw [digit_add_pow a n i hin]
          exact hdig i hin
        · have hin' : i = n := by omega
          rw [hin']
          have h2 : a + 3 ^ n = a + 3 ^ n * 1 := by rw [Nat.mul_one]
          rw [h2, digit_add_shift, R1A.digit_zero_of_lt halt, Nat.zero_add]
          omega

/-- EVERY number below `3 ^ n` with the digits 0 or 1 below column n is in the digit box. -/
theorem mem_box01 : ∀ (n x : Nat), x < 3 ^ n → (∀ i, i < n → d i x ≤ 1) → x ∈ box01 n := by
  intro n
  induction n with
  | zero =>
      intro x hx _
      exact List.mem_singleton.mpr (by omega)
  | succ n ih =>
      intro x hx hdig
      rw [box01_succ, List.mem_flatMap]
      have hp : 3 ^ (n + 1) = 3 ^ n * 3 := by rw [Nat.pow_add, Nat.pow_one]
      have hmod : x % 3 ^ n < 3 ^ n := Nat.mod_lt _ (three_pow_pos n)
      have hdigmod : ∀ i, i < n → d i (x % 3 ^ n) ≤ 1 := by
        intro i hi
        have hmk : x % 3 ^ n % 3 ^ n = x % 3 ^ n := Nat.mod_mod x (3 ^ n)
        rw [digit_eq_of_mod (k := n) (p := i) (by omega) hmk]
        exact hdig i (by omega)
      refine ⟨x % 3 ^ n, ih (x % 3 ^ n) hmod hdigmod, ?_⟩
      have hdm : 3 ^ n * (x / 3 ^ n) + x % 3 ^ n = x := Nat.div_add_mod x (3 ^ n)
      have hdivlt : x / 3 ^ n < 3 := by
        rw [Nat.div_lt_iff_lt_mul (three_pow_pos n)]
        omega
      have hn : d n x = x / 3 ^ n := by
        unfold d
        rw [Nat.mod_eq_of_lt hdivlt]
      have hle : x / 3 ^ n ≤ 1 := by
        rw [← hn]
        exact hdig n (by omega)
      rcases Nat.lt_or_ge (x / 3 ^ n) 1 with h0 | h1
      · have hz : x / 3 ^ n = 0 := by omega
        rw [hz, Nat.mul_zero, Nat.zero_add] at hdm
        exact List.mem_cons.mpr (Or.inl hdm.symm)
      · have ho : x / 3 ^ n = 1 := by omega
        rw [ho, Nat.mul_one] at hdm
        exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (by omega)))

/-- A one-element list has no repetition. -/
theorem nodup_one {α : Type} (a : α) : [a].Nodup := by simp

/-- The digit box has no repetition. -/
theorem box01_nodup : ∀ n : Nat, (box01 n).Nodup := by
  intro n
  induction n with
  | zero => exact nodup_one 0
  | succ n ih =>
      rw [box01_succ]
      refine nodup_flatMap (fun x : Nat => [x, x + 3 ^ n]) (box01 n) ih
        (fun a _ => List.nodup_cons.mpr
          ⟨fun h => absurd (List.mem_singleton.mp h) (by have := three_pow_pos n; omega),
            nodup_one _⟩) ?_
      intro a ha b hb hab x hx y hy
      have halt : a < 3 ^ n := (box01_spec n a ha).1
      have hlt : b < 3 ^ n := (box01_spec n b hb).1
      have hxa : x = a ∨ x = a + 3 ^ n := by
        rcases List.mem_cons.mp hx with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_singleton.mp h)
      have hya : y = b ∨ y = b + 3 ^ n := by
        rcases List.mem_cons.mp hy with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_singleton.mp h)
      intro hc
      rcases hxa with rfl | rfl <;> rcases hya with rfl | rfl <;> omega

/-- Column 0 of the box `(1 + 3 x) + 3 ^ (s + 1) · t` is 1, its columns 1 .. s are the columns
0 .. s − 1 of x, its column s + 1 is t, and it is below `3 ^ (s + 2)` (`x < 3 ^ s`, `t < 3`). -/
theorem box_top_digits (s x t : Nat) (hx : x < 3 ^ s) (ht : t < 3) :
    d 0 ((1 + 3 * x) + 3 ^ (s + 1) * t) = 1 ∧
    (∀ i, 1 ≤ i → i ≤ s → d i ((1 + 3 * x) + 3 ^ (s + 1) * t) = d (i - 1) x) ∧
    d (s + 1) ((1 + 3 * x) + 3 ^ (s + 1) * t) = t ∧
    (1 + 3 * x) + 3 ^ (s + 1) * t < 3 ^ (s + 2) := by
  have hp : 3 ^ (s + 1) = 3 ^ s * 3 := by rw [Nat.pow_add, Nat.pow_one]
  have hq : 3 ^ (s + 2) = 3 ^ (s + 1) * 3 := by rw [show s + 2 = (s + 1) + 1 from by omega,
    Nat.pow_add, Nat.pow_one]
  have hlow : 1 + 3 * x < 3 ^ (s + 1) := by omega
  have hlowd : ∀ i, i + 1 ≤ s + 1 → d i ((1 + 3 * x) + 3 ^ (s + 1) * t) = d i (1 + 3 * x) :=
    fun i hi => digit_add_multiple (1 + 3 * x) t s i hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hlowd 0 (by omega)).trans (one_add_three_zero x)
  · intro i hi1 his
    rw [hlowd i (by omega), one_add_three_succ x i hi1]
  · rw [digit_add_shift (s + 1) (1 + 3 * x) t, R1A.digit_zero_of_lt hlow, Nat.zero_add,
      Nat.mod_eq_of_lt ht]
  · have htm : 3 ^ (s + 1) * t ≤ 3 ^ (s + 1) * 2 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_two] at htm
    omega

/-- The class of the box `(1 + 3 x) + 3 ^ (s + 1) · t` at generation s. -/
def survBox (s x t : Nat) : Nat :=
  (R11A.ustarInv (s + 2) * ((1 + 3 * x) + 3 ^ (s + 1) * t)) % 3 ^ (s + 2)

/-- The u*-multiple of a survivor box is the box, modulo `3 ^ (s + 2)`. -/
theorem ustar_mul_survBox (s x t : Nat) :
    R11A.ustar (s + 2) * survBox s x t % 3 ^ (s + 2) = ((1 + 3 * x) + 3 ^ (s + 1) * t) % 3 ^ (s + 2) := by
  unfold survBox
  rw [R11A.mul_mod_right_cancel, R11A.mul_inv_cancel _ _ _ _ (R11A.ustarInv_spec (s + 2) (by omega)).2]

/-- The survivor boxes are residues below `3 ^ (s + 2)`. -/
theorem survBox_lt (s x t : Nat) : survBox s x t < 3 ^ (s + 2) := Nat.mod_lt _ (three_pow_pos _)

/-- THE SURVIVOR BOXES ARE DISTINCT: a class determines its box digits. -/
theorem survBox_inj (s x t y u : Nat) (hx : x < 3 ^ s) (hy : y < 3 ^ s) (ht : t < 3) (hu : u < 3)
    (h : survBox s x t = survBox s y u) : x = y ∧ t = u := by
  have h1 : R11A.ustar (s + 2) * survBox s x t % 3 ^ (s + 2) =
      R11A.ustar (s + 2) * survBox s y u % 3 ^ (s + 2) := by rw [h]
  rw [ustar_mul_survBox, ustar_mul_survBox] at h1
  have hbx : (1 + 3 * x) + 3 ^ (s + 1) * t < 3 ^ (s + 2) := (box_top_digits s x t hx ht).2.2.2
  have hby : (1 + 3 * y) + 3 ^ (s + 1) * u < 3 ^ (s + 2) := (box_top_digits s y u hy hu).2.2.2
  rw [Nat.mod_eq_of_lt hbx, Nat.mod_eq_of_lt hby] at h1
  have hdtop : t = u := by
    have hdi : d (s + 1) ((1 + 3 * x) + 3 ^ (s + 1) * t) =
        d (s + 1) ((1 + 3 * y) + 3 ^ (s + 1) * u) := by rw [h1]
    rw [(box_top_digits s x t hx ht).2.2.1, (box_top_digits s y u hy hu).2.2.1] at hdi
    exact hdi
  have hdig : ∀ j, j < s → d j x = d j y := by
    intro j hj
    have hdi : d (j + 1) ((1 + 3 * x) + 3 ^ (s + 1) * t) =
        d (j + 1) ((1 + 3 * y) + 3 ^ (s + 1) * u) := by rw [h1]
    rw [(box_top_digits s x t hx ht).2.1 (j + 1) (by omega) (by omega),
      (box_top_digits s y u hy hu).2.1 (j + 1) (by omega) (by omega), Nat.add_sub_cancel] at hdi
    exact hdi
  have hmod : x % 3 ^ s = y % 3 ^ s := R16A.mod_eq_of_digits s hdig
  exact ⟨(Nat.mod_eq_of_lt hx).symm.trans (hmod.trans (Nat.mod_eq_of_lt hy)), hdtop⟩

/-- KERNEL RECEIPT: the sixteen generation-3 survivors below 243 (the level-3 instance of
`SurvivorCount`). -/
theorem survivors_three :
    (List.range 243).filter (fun c => c % 3 == 1 && R16B.wssSurvivor 3 c) =
      [16, 31, 43, 58, 61, 76, 88, 103, 124, 139, 169, 178, 184, 193, 223, 238] := by decide

/-- KERNEL RECEIPT: the two pinned classes of `R16B.collapse_level5_slice` (58 and 43 modulo
243) are the two all-generation survivors of level 3 whose top digit is 1. -/
theorem pins_are_survivors : R16B.survivorC 3 0 1 = 58 ∧ R16B.survivorC 3 1 1 = 43 := by decide

/-- THE PINS OF THE LEVEL-5 SLICE SURVIVE GENERATION 3: every class pinned at level 5 (the two
classes of `R16B.collapse_level5_slice`, 58 and 43 modulo 243) is a unit class and one of the
sixteen generation-3 survivors of `SurvivorCount`.  So the level-5 slice of the collapse is a
statement about two of the survivors of the counting theorem. -/
theorem pinned_classes_survive_three (core : Nat)
    (h : (2 * R16B.Lam 5 * core + 7) % 3 ^ 5 = 0 ∨ (2 * R16B.Lam 5 * core + 1) % 3 ^ 5 = 0) :
    core % 3 = 1 ∧ R16B.wssSurvivor 3 (core % 243) = true := by
  have h58 : (58 : Nat) % 3 = 1 ∧ R16B.wssSurvivor 3 58 = true := by decide
  have h43 : (43 : Nat) % 3 = 1 ∧ R16B.wssSurvivor 3 43 = true := by decide
  have hdvd : (3 : Nat) ∣ 243 := by decide
  have hpow : (3 : Nat) ^ 5 = 243 := by decide
  have hmod : core % 3 = (core % 243) % 3 := (Nat.mod_mod_of_dvd core hdvd).symm
  rcases h with h | h
  · have hc : core % 243 = 58 := by rw [← hpow]; exact (R16B.pinned_class_iff core).mp h
    rw [hc] at hmod
    exact ⟨hmod.trans h58.1, by simpa only [hc] using h58.2⟩
  · have hc : core % 243 = 43 := by rw [← hpow]; exact (R16B.pinned_class_iff' core).mp h
    rw [hc] at hmod
    exact ⟨hmod.trans h43.1, by simpa only [hc] using h43.2⟩

/-- **SURVIVOR COUNT IS A THEOREM** (the monolith's `omega_survivor_count`): for `s ≥ 1` exactly
`2 ^ (s + 1)` unit classes below `3 ^ (s + 2)` survive generation s.  Under the bijection
c ↦ c · u* the survivors are the classes whose u*-multiple has digit 1 in column 0, the digits
0 or 1 in the columns 1 .. s and a digit 1 or 2 in column s + 1 (`R16B.generationClean_iff`):
the boxes `(1 + 3 x) + 3 ^ (s + 1) · t` with x in the digit box of level s and t ∈ {1, 2}. -/
theorem survivor_count (s : Nat) (hs : 1 ≤ s) :
    ((List.range (3^(s+2))).filter
        (fun c => c % 3 == 1 && R16B.wssSurvivor s c)).length = 2^(s+1) := by
  have hmem : ∀ c : Nat,
      (c ∈ (List.range (3^(s+2))).filter (fun c => c % 3 == 1 && R16B.wssSurvivor s c)) ↔
        c ∈ (box01 s).flatMap (fun x => [survBox s x 1, survBox s x 2]) := by
    intro c
    rw [List.mem_filter, List.mem_range, List.mem_flatMap]
    constructor
    · intro h
      obtain ⟨hlt, hpred⟩ := h
      obtain ⟨hbe, hwss⟩ := Bool.and_eq_true _ _ |>.mp hpred
      have hc1 : c % 3 = 1 := beq_iff_eq.mp hbe
      have hclean : R16B.GenerationClean s c := (R16B.wssSurvivor_iff s c hs hc1).mp hwss
      obtain ⟨hwin, htop⟩ := (R16B.generationClean_iff s c hs hc1).mp hclean
      have hyd : ∀ i, i < s + 2 →
          d i (R11A.ustar (s + 2) * c % 3 ^ (s + 2)) = R11A.uStarMulDigit c i := by
        intro i hi
        rw [← R11A.digit_mul_ustar (s + 2) i c (by omega) hi]
        exact digit_eq_of_mod (k := s + 2) (p := i) (by omega) (Nat.mod_mod _ _)
      have hxlt : (R11A.ustar (s + 2) * c % 3 ^ (s + 2)) / 3 % 3 ^ s < 3 ^ s :=
        Nat.mod_lt _ (three_pow_pos _)
      have hxdig : ∀ i, i < s →
          d i ((R11A.ustar (s + 2) * c % 3 ^ (s + 2)) / 3 % 3 ^ s) =
            d (i + 1) (R11A.ustar (s + 2) * c % 3 ^ (s + 2)) := by
        intro i hi
        rw [digit_eq_of_mod (k := s) (p := i) (by omega) (Nat.mod_mod _ _)]
        exact R4B.digit_shift_down (R11A.ustar (s + 2) * c % 3 ^ (s + 2)) i
      have hxle : ∀ i, i < s → d i ((R11A.ustar (s + 2) * c % 3 ^ (s + 2)) / 3 % 3 ^ s) ≤ 1 := by
        intro i hi
        have h1 : d (i + 1) (R11A.ustar (s + 2) * c % 3 ^ (s + 2)) ≠ 2 := by
          rw [hyd (i + 1) (by omega)]
          exact hwin (i + 1) (by omega)
        rw [hxdig i hi]
        have h2 : d (i + 1) (R11A.ustar (s + 2) * c % 3 ^ (s + 2)) < 3 := digit_lt _ _
        omega
      obtain ⟨t, htdef⟩ : ∃ t, d (s + 1) (R11A.ustar (s + 2) * c % 3 ^ (s + 2)) = t := ⟨_, rfl⟩
      have ht12 : t = 1 ∨ t = 2 := by
        have h0 : d (s + 1) (R11A.ustar (s + 2) * c % 3 ^ (s + 2)) ≠ 0 := by
          rw [hyd (s + 1) (by omega)]
          exact htop
        have h3 : d (s + 1) (R11A.ustar (s + 2) * c % 3 ^ (s + 2)) < 3 := digit_lt _ _
        omega
      have hy0 : d 0 (R11A.ustar (s + 2) * c % 3 ^ (s + 2)) = 1 := by
        rw [hyd 0 (by omega), R11A.uStarMulDigit_head]
        exact hc1
      have hmod : R11A.ustar (s + 2) * c % 3 ^ (s + 2) % 3 ^ (s + 2) =
          ((1 + 3 * ((R11A.ustar (s + 2) * c % 3 ^ (s + 2)) / 3 % 3 ^ s)) + 3 ^ (s + 1) * t) % 3 ^ (s + 2) := by
        refine R16A.mod_eq_of_digits (s + 2) ?_
        intro p hp
        rcases Nat.lt_or_ge p 1 with hp0 | hp1
        · have hp0' : p = 0 := by omega
          subst hp0'
          exact hy0.trans (box_top_digits s ((R11A.ustar (s + 2) * c % 3 ^ (s + 2)) / 3 % 3 ^ s) t
            hxlt (by omega)).1.symm
        · rcases Nat.lt_or_ge p (s + 1) with hps | hps
          · have hx' := hxdig (p - 1) (by omega)
            rw [Nat.sub_add_cancel hp1] at hx'
            exact hx'.symm.trans ((box_top_digits s ((R11A.ustar (s + 2) * c % 3 ^ (s + 2)) / 3 % 3 ^ s) t
              hxlt (by omega)).2.1 p hp1 (by omega)).symm
          · have hpE : p = s + 1 := by omega
            subst hpE
            exact htdef.trans (box_top_digits s ((R11A.ustar (s + 2) * c % 3 ^ (s + 2)) / 3 % 3 ^ s) t
              hxlt (by omega)).2.2.1.symm
      have hylt : R11A.ustar (s + 2) * c % 3 ^ (s + 2) < 3 ^ (s + 2) := Nat.mod_lt _ (three_pow_pos _)
      have hyB : R11A.ustar (s + 2) * c % 3 ^ (s + 2) = (1 + 3 * ((R11A.ustar (s + 2) * c % 3 ^ (s + 2)) / 3 % 3 ^ s)) + 3 ^ (s + 1) * t :=
        ((Nat.mod_eq_of_lt hylt).symm.trans hmod).trans
          (Nat.mod_eq_of_lt (box_top_digits s ((R11A.ustar (s + 2) * c % 3 ^ (s + 2)) / 3 % 3 ^ s) t hxlt (by omega)).2.2.2)
      have hcmod : c % 3 ^ (s + 2) = survBox s ((R11A.ustar (s + 2) * c % 3 ^ (s + 2)) / 3 % 3 ^ s) t % 3 ^ (s + 2) := by
        refine R16B.ustar_mul_cancel (s + 2) (by omega) c (survBox s ((R11A.ustar (s + 2) * c % 3 ^ (s + 2)) / 3 % 3 ^ s) t) ?_
        rw [ustar_mul_survBox, ← hyB, Nat.mod_mod]
      refine ⟨_, mem_box01 s ((R11A.ustar (s + 2) * c % 3 ^ (s + 2)) / 3 % 3 ^ s) hxlt hxle, ?_⟩
      have hceq : c = survBox s ((R11A.ustar (s + 2) * c % 3 ^ (s + 2)) / 3 % 3 ^ s) t :=
        (Nat.mod_eq_of_lt hlt).symm.trans (hcmod.trans (Nat.mod_eq_of_lt (survBox_lt s _ t)))
      rcases ht12 with rfl | rfl
      · exact List.mem_cons.mpr (Or.inl hceq)
      · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr hceq))
    · intro h
      obtain ⟨x, hx, hxc⟩ := h
      have hxlt : x < 3 ^ s := (box01_spec s x hx).1
      have hxle : ∀ i, i < s → d i x ≤ 1 := (box01_spec s x hx).2
      have hxc' : c = survBox s x 1 ∨ c = survBox s x 2 := by simpa using hxc
      obtain ⟨t, ht, hct⟩ : ∃ t, (t = 1 ∨ t = 2) ∧ survBox s x t = c := by
        rcases hxc' with hc1 | hc2
        · exact ⟨1, Or.inl rfl, hc1.symm⟩
        · exact ⟨2, Or.inr rfl, hc2.symm⟩
      subst hct
      have hbd := box_top_digits s x t hxlt (by omega)
      have hc3 : survBox s x t % 3 = 1 := by
        have hm := Nat.mod_mod_of_dvd (R11A.ustarInv (s + 2) * ((1 + 3 * x) + 3 ^ (s + 1) * t))
          (three_dvd_three_pow (s + 2) (by omega))
        have hb : ((1 + 3 * x) + 3 ^ (s + 1) * t) % 3 = 1 := by
          rw [← R6C.digit_zero]
          exact hbd.1
        unfold survBox
        rw [Nat.mul_mod _ _ 3, ustarInv_mod_three (s + 2) (by omega), Nat.one_mul, Nat.mod_mod, hb] at hm
        omega
      have hdig : ∀ i, i < s + 2 →
          d i (R11A.ustar (s + 2) * survBox s x t) = d i ((1 + 3 * x) + 3 ^ (s + 1) * t) := by
        intro i hi
        have h1 := digit_eq_of_mod (k := s + 2) (p := i) (by omega)
          (Nat.mod_mod (R11A.ustar (s + 2) * survBox s x t) (3 ^ (s + 2)))
        rw [← h1, ustar_mul_survBox]
        exact digit_eq_of_mod (k := s + 2) (p := i) (by omega) (Nat.mod_mod _ _)
      have hgc : R16B.GenerationClean s (survBox s x t) := by
        refine (R16B.generationClean_iff s (survBox s x t) hs hc3).mpr ⟨fun i _ => ?_, ?_⟩
        · have hi : i < s + 2 := by omega
          rw [← R11A.digit_mul_ustar (s + 2) i (survBox s x t) (by omega) hi, hdig i hi]
          rcases Nat.eq_zero_or_pos i with rfl | hi1
          · rw [hbd.1]
            decide
          · rw [hbd.2.1 i hi1 (by omega)]
            have h2 : d (i - 1) x < 3 := digit_lt _ _
            have h3 : d (i - 1) x ≤ 1 := hxle (i - 1) (by omega)
            omega
        · rw [← R11A.digit_mul_ustar (s + 2) (s + 1) (survBox s x t) (by omega) (by omega),
            hdig (s + 1) (by omega), hbd.2.2.1]
          omega
      exact ⟨survBox_lt s x t,
        Bool.and_eq_true _ _ |>.mpr ⟨beq_iff_eq.mpr hc3, (R16B.wssSurvivor_iff s _ hs hc3).mpr hgc⟩⟩
  have hnodup : ((box01 s).flatMap (fun x => [survBox s x 1, survBox s x 2])).Nodup := by
    refine nodup_flatMap (fun x : Nat => [survBox s x 1, survBox s x 2]) (box01 s) (box01_nodup s)
      (fun x hx => List.nodup_cons.mpr
        ⟨fun h => absurd (survBox_inj s x 1 x 2 (box01_spec s x hx).1 (box01_spec s x hx).1
          (by decide) (by decide) (List.mem_singleton.mp h)).2 (by decide), nodup_one _⟩) ?_
    intro a ha b hb hab x hx y hy
    have hx' : x = survBox s a 1 ∨ x = survBox s a 2 := by simpa using hx
    have hy' : y = survBox s b 1 ∨ y = survBox s b 2 := by simpa using hy
    have hxa : ∃ ta, (ta = 1 ∨ ta = 2) ∧ survBox s a ta = x := by
      rcases hx' with h | h
      · exact ⟨1, Or.inl rfl, h.symm⟩
      · exact ⟨2, Or.inr rfl, h.symm⟩
    have hya : ∃ tb, (tb = 1 ∨ tb = 2) ∧ survBox s b tb = y := by
      rcases hy' with h | h
      · exact ⟨1, Or.inl rfl, h.symm⟩
      · exact ⟨2, Or.inr rfl, h.symm⟩
    obtain ⟨ta, hta, rfl⟩ := hxa
    obtain ⟨tb, htb, rfl⟩ := hya
    intro hc
    have hinj := survBox_inj s a ta b tb (box01_spec s a ha).1 (box01_spec s b hb).1
      (by omega) (by omega) hc
    exact absurd hinj.1 hab
  have hlen : ((box01 s).flatMap (fun x => [survBox s x 1, survBox s x 2])).length = 2 ^ (s + 1) := by
    have h2 : ((box01 s).map (fun a => ((fun x => [survBox s x 1, survBox s x 2]) a).length)).sum =
        (box01 s).length * 2 := sum_map_const _ 2 _ (fun a _ => rfl)
    rw [length_flatMap, h2, box01_length]
    exact (Nat.pow_succ 2 s).symm
  exact (length_eq_of_mem _ _ (nodup_filter _ _ List.nodup_range) hnodup hmem).trans hlen

/-- `R16B.SurvivorCount` holds. -/
theorem survivor_count_holds : R16B.SurvivorCount := fun s hs => survivor_count s hs

/-! ### Part 3 — the staircase law and the firing hypotheses of the pins -/

/-- The law row of the pin −1 is the staircase row. -/
theorem head4Row_eq_stairRow (σ : Nat) : R16A.head4Row σ = R16B.stairRow σ := rfl

/-- From scale 3 on, the law row of the pin −7 is the staircase row. -/
theorem head1Row_eq_stairRow (σ : Nat) (hσ : 3 ≤ σ) : R16A.head1Row σ = R16B.stairRow σ :=
  R16A.head1Row_law σ hσ

/-- THE STAIRCASE LAW IMPLIES THE FOUR FIRING HYPOTHESES OF R16A.  A core thin for a pin satisfies
the pin congruence at every level (`R16B.thin_pin`), in particular at the level `2σ + 3` of the
staircase law; from scale 3 on the law gives the first fire of its member at the staircase row,
which is the law row of both pins.  So `Head4Fire`, `Head4FirstTwo`, `Head1Fire` and
`Head1FirstTwo` are consequences of `StaircaseLaw` (and the receipts of R16A cover the scales
below 4). -/
theorem staircase_law_gives_head_hypotheses (H : R16B.StaircaseLaw) :
    R16A.Head4Fire ∧ R16A.Head4FirstTwo ∧ R16A.Head1Fire ∧ R16A.Head1FirstTwo := by
  refine ⟨fun u h σ _ => ?_, fun u h σ _ p hp => ?_, fun u h σ hσ => ?_, fun u h σ hσ p hp => ?_⟩
  · exact (H σ u (by omega) (Or.inr (R16B.thin_pin h (by omega)))).2
  · intro hq
    exact (H σ u (by omega) (Or.inr (R16B.thin_pin h (by omega)))).1 p hp hq
  · rw [head1Row_eq_stairRow σ (by omega)]
    exact (H σ u (by omega) (Or.inl (R16B.thin_pin h (by omega)))).2
  · intro hq
    rw [head1Row_eq_stairRow σ (by omega)] at hp
    exact (H σ u (by omega) (Or.inl (R16B.thin_pin h (by omega)))).1 p hp hq

/-- `Head4FirstTwo` IS THE CLEANLINESS OF THE ZONE: the rows up to `2σ + 2` of the member of a
thin core of the pin −1 are clean unconditionally (`R16A.rows_zero`, `R16A.window_clean_pin_one`),
so the hypothesis says exactly that the zone rows `2σ + 3 .. head4Row σ − 1` are clean. -/
theorem head4_first_two_iff_zone : R16A.Head4FirstTwo ↔
    ∀ u σ, R6A.Thin 1 1 u → 4 ≤ σ → ∀ p, 2 * σ + 3 ≤ p → p < R16A.head4Row σ →
      d p (4 ^ (3 ^ σ * u)) ≠ 2 := by
  constructor
  · intro H u σ h _ p hp1 hp2
    exact H u h σ (by omega) p hp2
  · intro Hz u h σ hσ p hp
    by_cases hlow : p ≤ 2 * σ + 2
    · by_cases hs : p ≤ σ
      · exact R16A.rows_zero σ u p hs
      · exact R16A.window_clean_pin_one u h σ (by omega) p (by omega) hlow
    · exact Hz u σ h hσ p (by omega) hp

/-- `Head1FirstTwo` is the cleanliness of the zone, for the pin −7. -/
theorem head1_first_two_iff_zone : R16A.Head1FirstTwo ↔
    ∀ u σ, R6A.Thin 1 7 u → 4 ≤ σ → ∀ p, 2 * σ + 3 ≤ p → p < R16A.head1Row σ →
      d p (4 ^ (3 ^ σ * u)) ≠ 2 := by
  constructor
  · intro H u σ h _ p hp1 hp2
    exact H u h σ (by omega) p hp2
  · intro Hz u h σ hσ p hp
    by_cases hlow : p ≤ 2 * σ + 2
    · by_cases hs : p ≤ σ
      · exact R16A.rows_zero σ u p hs
      · exact R16A.window_clean_pin_seven u h σ (by omega) p (by omega) hlow
    · exact Hz u σ h hσ p (by omega) hp

/-- ERDŐS TERNARY-2 FROM THE STAIRCASE LAW AND THE RESIDUAL GHOST COMPRESSION: the staircase law
supplies the two firing hypotheses of the monolith's assembly (`R16A.full_erdos_of_six_exclusions`). -/
theorem erdos_of_staircase_and_rgc (HS : R16B.StaircaseLaw) (HC : R16A.ResidualGhostCompression) :
    R1D.ErdosTernary2 :=
  R16A.full_erdos_of_six_exclusions (staircase_law_gives_head_hypotheses HS).1
    (staircase_law_gives_head_hypotheses HS).2.2.1 HC

/-- THE GATE FROM THE STAIRCASE LAW AND THE RESIDUAL GHOST COMPRESSION. -/
theorem gate_of_staircase_and_rgc (HS : R16B.StaircaseLaw) (HC : R16A.ResidualGhostCompression) :
    R1D.Gate := R9A.gate_iff_erdos_ternary_2.mpr (erdos_of_staircase_and_rgc HS HC)

/-! ### Part 4 — the natural pins, the residual ghost compression and the rider window -/

/-- UNDER `NoNaturalPin` THE FIVE THIN-CORE HYPOTHESES OF R16A HOLD VACUOUSLY: no core is thin for
a pin, so `RiderWindow`, `Head4Fire`, `Head4FirstTwo`, `Head1Fire` and `Head1FirstTwo` have no
instance. -/
theorem no_natural_pin_vacates (H : R16B.NoNaturalPin) :
    R16A.RiderWindow ∧ R16A.Head4Fire ∧ R16A.Head4FirstTwo ∧ R16A.Head1Fire ∧
      R16A.Head1FirstTwo := by
  have h1 : ∀ u, ¬ R6A.Thin 1 1 u := fun u hu => H ⟨u, 1, Or.inr rfl, hu⟩
  have h7 : ∀ u, ¬ R6A.Thin 1 7 u := fun u hu => H ⟨u, 7, Or.inl rfl, hu⟩
  exact ⟨fun a ha u hu σ => by
      rcases ha with rfl | rfl
      · exact absurd hu (h1 u)
      · exact absurd hu (h7 u),
    fun u hu _ => absurd hu (h1 u), fun u hu _ _ _ => absurd hu (h1 u),
    fun u hu _ => absurd hu (h7 u), fun u hu _ _ _ => absurd hu (h7 u)⟩

/-- `R12B.NoThinCore` (no natural thin core for any of the six riders) implies `NoNaturalPin`. -/
theorem no_natural_pin_of_no_thin_core (H : R12B.NoThinCore) : R16B.NoNaturalPin := by
  rintro ⟨u, m', hm, hthin⟩
  rcases hm with rfl | rfl
  · exact H 1 7 u (Or.inr (Or.inl ⟨rfl, rfl⟩)) hthin
  · exact H 1 1 u (Or.inr (Or.inr ⟨rfl, rfl⟩)) hthin

/-- THE GATE FROM THE u*-STRATUM LANE AND `NoNaturalPin`: the parity-staircase lane follows from
`NoNaturalPin` (`R16B.lane_of_no_natural_pin`), the six-exclusion lane is proved, and the gate is
the conjunction of the two remaining lanes (`R16A.gate_iff_stair_ustar`). -/
theorem gate_of_ustar_lane_and_no_natural_pin (H : R16B.NoNaturalPin) (Hustar : R6A.UstarLane) :
    R1D.Gate :=
  R16A.gate_iff_stair_ustar.mpr ⟨R16B.lane_of_no_natural_pin H, Hustar⟩

/-- UNDER THE RESIDUAL GHOST COMPRESSION EVERY SHADOW ABOVE 500 HAS A NATURAL THIN PIN AS ITS
THREE-FREE CORE.  The core of a shadow is a ghost ray; a ghost ray with a three-free core is thin
for one of the six riders (`R16A.ghost_lock_thin`); a core thin for one of the four non-pinned
riders is excluded by the proved six-exclusion lane at the covered anchor `(0, v3 K, u)`. -/
theorem thin_pin_of_shadow (HC : R16A.ResidualGhostCompression) (K : Nat) (hK : 500 < K)
    (hs : R4D.Shadow K) : ∃ a : Nat, (a = 1 ∨ a = 7) ∧ R6A.Thin 1 a (K / 3 ^ v3 K) := by
  obtain ⟨hspec, hunit⟩ := v3_spec K (by omega)
  have hu : ¬ 3 ∣ K / 3 ^ v3 K := fun hc => hunit (Nat.mod_eq_zero_of_dvd hc)
  have hray := HC K (v3 K) (K / 3 ^ v3 K) hK hspec hu hs
  obtain ⟨s, m', hrider, hthin⟩ := R16A.ghost_lock_thin (K / 3 ^ v3 K) hray hu
  rcases hrider with hsix | hpin
  · have hnot : ¬ R4D.Shadow K :=
      R16A.six_exclusion_lane K 0 (v3 K) (K / 3 ^ v3 K)
        (R6A.anchor_c0_universal K (by omega)) s m' hsix
        (show R6A.Thin s m' (K / 3 ^ v3 K * 4 ^ 0) by
          have h1 : (4 : Nat) ^ 0 = 1 := Nat.pow_zero 4
          rw [h1, Nat.mul_one]
          exact hthin)
    exact (hnot hs).elim
  · rcases hpin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨7, Or.inr rfl, hthin⟩
    · exact ⟨1, Or.inl rfl, hthin⟩

/-- THE GATE FROM THE RESIDUAL GHOST COMPRESSION AND `NoNaturalPin`: above the base a shadow
would have a natural thin pin as its core. -/
theorem gate_of_rgc_and_no_natural_pin (HC : R16A.ResidualGhostCompression) (H : R16B.NoNaturalPin) :
    R1D.Gate := by
  rw [R9A.gate_iff_no_shadow]
  intro K hK hsh
  by_cases h500 : K ≤ 500
  · exact R8C.base_500 K hK h500 hsh
  · obtain ⟨a, ha, hthin⟩ := thin_pin_of_shadow HC K (by omega) hsh
    rcases ha with rfl | rfl
    · exact (H ⟨K / 3 ^ v3 K, 1, Or.inr rfl, hthin⟩).elim
    · exact (H ⟨K / 3 ^ v3 K, 7, Or.inl rfl, hthin⟩).elim

/-- THE GATE FROM THE RESIDUAL GHOST COMPRESSION AND `NoThinCore`. -/
theorem gate_of_rgc_and_no_thin_core (HC : R16A.ResidualGhostCompression) (H : R12B.NoThinCore) :
    R1D.Gate :=
  gate_of_rgc_and_no_natural_pin HC (no_natural_pin_of_no_thin_core H)

/-- ERDŐS TERNARY-2 FROM `NoNaturalPin` AND THE RESIDUAL GHOST COMPRESSION (the two firing
hypotheses of the assembly hold vacuously). -/
theorem erdos_of_no_natural_pin_and_rgc (H : R16B.NoNaturalPin) (HC : R16A.ResidualGhostCompression) :
    R1D.ErdosTernary2 :=
  R16A.full_erdos_of_six_exclusions (no_natural_pin_vacates H).2.1
    (no_natural_pin_vacates H).2.2.2.1 HC

/-- `ResidualGhostCompression` IS A CONSEQUENCE OF THE GATE (vacuously: under the gate no exponent
above 500 is a shadow). -/
theorem rgc_of_gate (hG : R1D.Gate) : R16A.ResidualGhostCompression := by
  intro K σ u hK _ _ hs
  exact absurd hs ((R9A.gate_iff_no_shadow.mp hG) K (by omega))

/-- THE RIDER WINDOW UNDER A GHOST RAY: a ghost ray with a three-free core is the thin core of one
of the six riders (`R16A.ghost_lock_thin`); under `RiderWindow` a core thin for a pin satisfies
the window congruence of its pin at every scale, so a ghost ray either rides one of the four
non-pinned riders or satisfies the rider window of the pin −7 or of the pin −1. -/
theorem rider_window_of_ghost_ray (HW : R16A.RiderWindow) (u : Nat) (hray : R16A.GhostRay u)
    (hu : ¬ 3 ∣ u) :
    (∃ s m', R6A.SixRider s m' ∧ R6A.Thin s m' u) ∨
      ∀ σ, ∃ a, (a = 1 ∨ a = 7) ∧ R6A.Thin 1 a u ∧
        (8 * R16A.windowSecond σ (3 ^ σ * u) + 4) % 3 ^ σ = (a * a) % 3 ^ σ := by
  obtain ⟨s, m', hrider, hthin⟩ := R16A.ghost_lock_thin u hray hu
  rcases hrider with hsix | hpin
  · exact Or.inl ⟨s, m', hsix, hthin⟩
  · rcases hpin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr fun σ => ⟨7, Or.inr rfl, hthin, HW 7 (Or.inr rfl) u hthin σ⟩
    · exact Or.inr fun σ => ⟨1, Or.inl rfl, hthin, HW 1 (Or.inl rfl) u hthin σ⟩

/-! ### Part 5 — the staircase law at the scales 7 and 8 (kernel receipts) -/

/-- KERNEL RECEIPTS: the pin congruences of the level-17 and level-19 representatives of the two
pins (through `R8C.cutModB`, the kernel forms no power 4 ^ (3 ^ L)). -/
theorem pin_receipts_seven_eight :
    (2 * R16B.Lam 17 * 38450920 + 7) % 3 ^ 17 = 0 ∧ (2 * R16B.Lam 17 * 42390178 + 1) % 3 ^ 17 = 0 ∧
    (2 * R16B.Lam 19 * 38450920 + 7) % 3 ^ 19 = 0 ∧
    (2 * R16B.Lam 19 * 171530341 + 1) % 3 ^ 19 = 0 := by
  rw [R16B.Lam_eq_cutModB 17 (by decide), R16B.Lam_eq_cutModB 19 (by decide)]
  decide

/-- Receipt: the member of 38450920 at generation 7 fires first at row 24. -/
theorem digit_receipt_7_38450920 : (∀ q, q < 24 → R7B.digitMod (3 ^ 7 * 38450920) q ≠ 2) ∧
    R7B.digitMod (3 ^ 7 * 38450920) 24 = 2 := by decide

/-- Receipt: the member of 42390178 at generation 7 fires first at row 24. -/
theorem digit_receipt_7_42390178 : (∀ q, q < 24 → R7B.digitMod (3 ^ 7 * 42390178) q ≠ 2) ∧
    R7B.digitMod (3 ^ 7 * 42390178) 24 = 2 := by decide

/-- Receipt: the member of 38450920 at generation 8 fires first at row 26. -/
theorem digit_receipt_8_38450920 : (∀ q, q < 26 → R7B.digitMod (3 ^ 8 * 38450920) q ≠ 2) ∧
    R7B.digitMod (3 ^ 8 * 38450920) 26 = 2 := by decide

/-- Receipt: the member of 171530341 at generation 8 fires first at row 26. -/
theorem digit_receipt_8_171530341 : (∀ q, q < 26 → R7B.digitMod (3 ^ 8 * 171530341) q ≠ 2) ∧
    R7B.digitMod (3 ^ 8 * 171530341) 26 = 2 := by decide

/-- **THE STAIRCASE LAW FOR s = 7 AND s = 8** (kernel receipts): a core in one of the two pinned
classes modulo `3 ^ (2 s + 3)` has a member firing first at `stairRow s`.  At `s = 8` the receipt
is read at level 18 (`18 + 8 = 26`): the level-19 pin congruence descends (`R16B.pin_descend`). -/
theorem staircase_receipts_eight (s core : Nat) (hs7 : 7 ≤ s) (hs8 : s ≤ 8)
    (h : (2 * R16B.Lam (2 * s + 3) * core + 7) % 3 ^ (2 * s + 3) = 0 ∨
         (2 * R16B.Lam (2 * s + 3) * core + 1) % 3 ^ (2 * s + 3) = 0) :
    R16B.FirstFireAt (4 ^ (3 ^ s * core)) (R16B.stairRow s) := by
  obtain ⟨r7a, r7b, r8a, r8b⟩ := pin_receipts_seven_eight
  rcases (show s = 7 ∨ s = 8 from by omega) with rfl | rfl
  · have h17 : 2 * 7 + 3 = 17 := by decide
    rw [h17] at h
    rcases h with h | h
    · exact R16B.fire_receipt 7 17 38450920 7 24 (by decide) (by decide) (by decide) r7a
        digit_receipt_7_38450920.1 digit_receipt_7_38450920.2 h
    · exact R16B.fire_receipt 7 17 42390178 1 24 (by decide) (by decide) (by decide) r7b
        digit_receipt_7_42390178.1 digit_receipt_7_42390178.2 h
  · have h19 : 2 * 8 + 3 = 19 := by decide
    rw [h19] at h
    rcases h with h | h
    · exact R16B.fire_receipt 8 18 38450920 7 26 (by decide) (by decide) (by decide)
        (R16B.pin_descend 19 18 38450920 7 (by decide) (by decide) (by decide) r8a)
        digit_receipt_8_38450920.1 digit_receipt_8_38450920.2
        (R16B.pin_descend 19 18 core 7 (by decide) (by decide) (by decide) h)
    · exact R16B.fire_receipt 8 18 171530341 1 26 (by decide) (by decide) (by decide)
        (R16B.pin_descend 19 18 171530341 1 (by decide) (by decide) (by decide) r8b)
        digit_receipt_8_171530341.1 digit_receipt_8_171530341.2
        (R16B.pin_descend 19 18 core 1 (by decide) (by decide) (by decide) h)

/-! ### Part 6 — the natural pins: kernel receipts -/

/-- The level-8 core of the pin −7 is 3460 (`R16B.pin_receipts` and `R16B.pin_iff_core`). -/
theorem riderCore_pin_seven_eight : R10B.riderCore 1 7 8 = 3460 := by
  have h := (R16B.pin_iff_core 8 3460 7 (by decide)).mp R16B.pin_receipts.2.2.1
  rw [Nat.mod_eq_of_lt (by decide)] at h
  exact h.symm

/-- The level-9 core of the pin −1 is 12679. -/
theorem riderCore_pin_one_nine : R10B.riderCore 1 1 9 = 12679 := by
  have h := (R16B.pin_iff_core 9 12679 1 (by decide)).mp R16B.pin_receipts.2.2.2.2.2.1
  rw [Nat.mod_eq_of_lt (by decide)] at h
  exact h.symm

/-- NO NATURAL THIN CORE FOR THE PIN −7 BELOW 3460: a core thin for −7 is the level-8 rider core
modulo `3 ^ 8`, hence at least 3460. -/
theorem no_pin_seven_below : ∀ u, u < 3460 → ¬ R6A.Thin 1 7 u := by
  intro u hu h
  have hm := R16A.thin_mod 1 7 u 8 R16A.sign_one h
  rw [riderCore_pin_seven_eight] at hm
  have hle : 3460 ≤ u := by
    calc 3460 = u % 3 ^ 8 := hm.symm
      _ ≤ u := Nat.mod_le u (3 ^ 8)
  omega

/-- NO NATURAL THIN CORE FOR THE PIN −1 BELOW 12679. -/
theorem no_pin_one_below : ∀ u, u < 12679 → ¬ R6A.Thin 1 1 u := by
  intro u hu h
  have hm := R16A.thin_mod 1 1 u 9 R16A.sign_one h
  rw [riderCore_pin_one_nine] at hm
  have hle : 12679 ≤ u := by
    calc 12679 = u % 3 ^ 9 := hm.symm
      _ ≤ u := Nat.mod_le u (3 ^ 9)
  omega

/-! ### Part 7 — the row primitive is a consequence of the gate -/

/-- THE ROW PRIMITIVE IS A CONSEQUENCE OF THE GATE.  For a three-free core above 500 in one of the
two classes 1, 4 modulo 9 the power `4 ^ core` is loud under the gate; its digit 2 sits in a row
`1 + j` (row 0 is 1), which is column j of the cut word `omegaCutWord 0 core` (`R8C.cut_digits`),
and a digit 2 puts the window of the cut word in its top third (`window_of_digit_two`). -/
theorem row_primitive_of_gate (hG : R1D.Gate) : R15A.tailF_row_primitive := by
  intro core hcore _ _
  have hloud : ¬ R4D.Shadow core := (R9A.gate_iff_no_shadow.mp hG) core (by omega)
  obtain ⟨p, hp⟩ := R1D.exists_digit_of_not_quiet (4 ^ core) hloud
  have h0' : d 0 (4 ^ core) ≠ 2 := by
    rw [digit_zero_pow4 core]
    decide
  have hp0 : p ≠ 0 := by
    intro h0
    subst h0
    exact h0' hp
  obtain ⟨j, rfl⟩ : ∃ j, p = 1 + j := ⟨p - 1, by omega⟩
  refine ⟨j, ?_⟩
  have hd : d j (R8C.omegaCutWord 0 core) = 2 := by
    rw [← R8C.cut_digits 0 core j]
    simpa only [Nat.zero_add, Nat.pow_zero, Nat.one_mul] using hp
  exact window_of_digit_two _ _ hd

/-- The shrunk row primitive (the thirteen fired classes removed) is a consequence of the gate. -/
theorem row_mod243_of_gate (hG : R1D.Gate) : R15A.tailF_row_primitive_mod243 :=
  R15A.tailF_row_primitive_mod243_of_row (row_primitive_of_gate hG)

/-! ### Part 8 — the class-(b) receipts -/

/-- `NoAdjacentShadows` is a consequence of the gate (the lane's theorem, restated for the table). -/
theorem no_adjacent_of_gate : R1D.Gate → R15D.NoAdjacentShadows := R15D.no_adjacent_of_gate

/-- The status of the row primitive: it follows from the gate, and with the tower primitive it is
the gate (`R15A.tailF_of_row_and_tower`, `R8C.tailF_iff_gate`). -/
theorem row_primitive_status : (R1D.Gate → R15A.tailF_row_primitive) ∧
    (R15A.tailF_row_primitive → R15A.tailF_tower_primitive → R1D.Gate) :=
  ⟨row_primitive_of_gate, fun h1 h2 => R8C.tailF_iff_gate.mp (R15A.tailF_of_row_and_tower h1 h2)⟩

/-! ### Audit: axioms of the main theorems of this file -/

#print axioms window_of_digit_two
#print axioms digit_add_pow
#print axioms one_add_three_succ
#print axioms length_flatMap
#print axioms box_digits
#print axioms box_decomp
#print axioms ustarInv_mod_three
#print axioms ustar_mul_fireBox
#print axioms fireBox_unit
#print axioms fireBox_digit
#print axioms position_third
#print axioms position_third_holds
#print axioms box01_length
#print axioms box01_spec
#print axioms mem_box01
#print axioms nodup_one
#print axioms box01_nodup
#print axioms box_top_digits
#print axioms ustar_mul_survBox
#print axioms survBox_inj
#print axioms survivors_three
#print axioms pins_are_survivors
#print axioms pinned_classes_survive_three
#print axioms survivor_count
#print axioms survivor_count_holds
#print axioms head4Row_eq_stairRow
#print axioms head1Row_eq_stairRow
#print axioms staircase_law_gives_head_hypotheses
#print axioms head4_first_two_iff_zone
#print axioms head1_first_two_iff_zone
#print axioms erdos_of_staircase_and_rgc
#print axioms gate_of_staircase_and_rgc
#print axioms no_natural_pin_vacates
#print axioms no_natural_pin_of_no_thin_core
#print axioms gate_of_ustar_lane_and_no_natural_pin
#print axioms thin_pin_of_shadow
#print axioms gate_of_rgc_and_no_natural_pin
#print axioms gate_of_rgc_and_no_thin_core
#print axioms erdos_of_no_natural_pin_and_rgc
#print axioms rgc_of_gate
#print axioms rider_window_of_ghost_ray
#print axioms pin_receipts_seven_eight
#print axioms digit_receipt_7_38450920
#print axioms digit_receipt_7_42390178
#print axioms digit_receipt_8_38450920
#print axioms digit_receipt_8_171530341
#print axioms staircase_receipts_eight
#print axioms riderCore_pin_seven_eight
#print axioms riderCore_pin_one_nine
#print axioms no_pin_seven_below
#print axioms no_pin_one_below
#print axioms row_primitive_of_gate
#print axioms row_mod243_of_gate
#print axioms no_adjacent_of_gate
#print axioms row_primitive_status

/-! PROBES (temporary; removed before the merge) -/
theorem probe_mem (s X : Nat) : survBox s X 1 ∈ (fun x => [survBox s x 1, survBox s x 2]) X :=
  List.mem_cons.mpr (Or.inl rfl)

theorem probe_simp (s X : Nat) : survBox s X 1 ∈ (fun x => [survBox s x 1, survBox s x 2]) X := by simp

theorem probe_simp_only (s X : Nat) : survBox s X 1 ∈ (fun x => [survBox s x 1, survBox s x 2]) X := by
  simp only [List.mem_cons, List.mem_singleton]

theorem probe_simpa (s X c : Nat) (h : c ∈ (fun x => [survBox s x 1, survBox s x 2]) X) :
    c = survBox s X 1 ∨ c = survBox s X 2 := by simpa using h

theorem probe_not_mem {α : Type} (a : α) : a ∉ [] := List.not_mem_nil a

end R17C
