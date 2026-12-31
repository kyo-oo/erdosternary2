import ErdosTernary2
import S4OdometerCutLaw
import PADivisionAForcingLaw
import PCDivisionCAmplificationLaw
import PDDivisionDDecimationLaw
import QW1InverseChartLaw
import PFDivisionFCarryGeometryLaw
import PYResidualFaceLaw
import MX2CanonicalSeparationLaw

-- Operation 114, seat MX2 (wave 18): PROBES for the canonical invariant-space separation.  Seat file, not a law:
-- each probe checks ONE definitional, numeral or name step the deliverable MX2CanonicalSeparationLaw.lean relies on,
-- against the byte-exact harness HarnessMX2.lean (mk_harness.py).  No sorry / admit / axiom / native_decide /
-- set_option.  A failing probe is reported, never patched around.

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTClimbInfiniteFamily (CantorianPower)

-- P1: the three sets of the plan and the separation, as built from the repository's names.
#check @mx2_naturalOrigin
#check @mx2_canonical
#check @mx2_badZero
#check @mx2_intersection
#check @mx2_exceptional
#check @mx2_handled
#check @mx2_separation
#check @mx2_disjoint
#check @mx2_member_iff_power
#check @mx2_exceptional_iff_cantorian
#check @mx2_handled_iff
#check @mx2_one_is_handled
#check @mx2_exceptional_ne_intersection
#check @mx2_member_omega_bad
#check @mx2_member_omega_bad_levels
#check @mx2_exceptional_free
#check @mx2_exceptional_classes
#check @mx2_exceptional_recognised
#check @mx2_exceptional_power_band
#check @mx2_exit_row
#check @mx2_exit_first_two
#check @mx2_exit_cell
#check @mx2_exit_species
#check @mx2_exit_exits
#check @mx2_leaves_survivors
#check @mx2_member_child_bad

-- P2: definitional bridges (ET L8991/L8993 vs L4766/L4769).
example (R p : Nat) : gstDigitS R p = gstDigit R p := rfl
example (R p : Nat) : gstCarryS R p = gstCarry R p := rfl

-- P3: the counterexample `K = 3` by kernel evaluation: `gstNavigationConstant 1 1 = 7 = 21₃`, the digit two at
-- row 1 of the word (row 3 of `64 = 2101₃`) has carry 1, so it is a bad cell, not a Happy cell.
example : gstNavigationConstant 1 1 = 7 := by decide
example : gstDigit 7 0 = 1 ∧ gstDigit 7 1 = 2 ∧ gstDigit 7 2 = 0 := by decide
example : gstCarry 7 0 = 0 ∧ gstCarry 7 1 = 1 ∧ gstCarry 7 2 = 3 := by decide
example : GSTBadPair 0 1 ∧ GSTBadPair 1 2 ∧ GSTBadPair 3 0 := by unfold GSTBadPair; decide
example : ¬ GSTBadPair 0 2 ∧ ¬ GSTBadPair 3 2 := by unfold GSTBadPair; decide
example : digit3 64 0 = 1 ∧ digit3 64 1 = 0 ∧ digit3 64 2 = 1 ∧ digit3 64 3 = 2 := by decide
example : carry4 64 3 = 1 := by decide
example : (1 : Nat) ∈ mx2_intersection 1 ∧ (1 : Nat) ∉ mx2_exceptional 1 :=
  ⟨mx2_handled_subset 1 1 mx2_one_is_handled.1, mx2_one_is_handled.2⟩
example : ¬ CantorianPower 3 := fun hC => op114_pa_cantorian_power_quiet 3 hC 3 (by decide)

-- P4: the arithmetic lemmas on numerals and the carry bridge at `s = 1`.
example : (1 + 3 ^ (1 + 1) * 5) % 3 ^ (1 + 1 + 2) = 1 + 3 ^ (1 + 1) * (5 % 3 ^ 2) := by decide
example (j : Nat) : gstCarry (4 ^ (3 ^ 1 * 1)) (1 + 1 + j) = gstCarry (gstNavigationConstant 1 1) j :=
  mx2_carry_bridge 1 1 j (by decide)
example : gstCarry (4 ^ (3 ^ 1 * 1)) (1 + 1 + 1) = 1 := by decide

-- P5: axioms of every theorem of the law (in the lane: the real dependencies; in the harness: the stand-ins).
#print axioms mx2_mod_residue
#print axioms mx2_carry_bridge
#print axioms mx2_digitS_eq
#print axioms mx2_carryS_eq
#print axioms mx2_digit_bridge
#print axioms mx2_bad_power_iff_word
#print axioms mx2_mem_badZero_iff
#print axioms mx2_mem_intersection_iff
#print axioms mx2_mem_exceptional_iff
#print axioms mx2_mem_handled_iff
#print axioms mx2_member_iff_power
#print axioms mx2_separation
#print axioms mx2_disjoint
#print axioms mx2_exceptional_subset
#print axioms mx2_exceptional_subset'
#print axioms mx2_handled_subset
#print axioms mx2_badZero_iff_no_witness
#print axioms mx2_exceptional_iff_cantorian
#print axioms mx2_quiet_iff_cantorian
#print axioms mx2_handled_digit_two
#print axioms mx2_handled_iff
#print axioms mx2_one_is_handled
#print axioms mx2_exceptional_ne_intersection
#print axioms mx2_member_omega_bad
#print axioms mx2_member_omega_bad_levels
#print axioms mx2_exceptional_omega_bad
#print axioms mx2_one_omega_bad
#print axioms mx2_exceptional_free
#print axioms mx2_exceptional_classes
#print axioms mx2_exceptional_recognised
#print axioms mx2_exceptional_tower_wall
#print axioms mx2_cantorian_free_every_level
#print axioms mx2_exceptional_free_every_level
#print axioms mx2_exceptional_amplifies
#print axioms mx2_exceptional_power_band
#print axioms mx2_exceptional_word_band
#print axioms mx2_exceptional_carry_is_previous_digit
#print axioms mx2_exceptional_cells_and_moves
#print axioms mx2_badZero_two_carry
#print axioms mx2_below_band
#print axioms mx2_handled_first_two_destroy
#print axioms mx2_memory
#print axioms mx2_exit_row
#print axioms mx2_exit_first_two
#print axioms mx2_exit_cell
#print axioms mx2_exit_species
#print axioms mx2_exit_exits
#print axioms mx2_leaves_survivors
#print axioms mx2_member_child_bad
