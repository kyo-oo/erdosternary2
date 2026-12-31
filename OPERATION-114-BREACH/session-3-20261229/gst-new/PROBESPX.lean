-- Operation 114, seat PX (alien synthesis): probe file for the compile lane (Mathlib present).
-- Returns the exact signatures of every ingredient used by PXAlienMasterLaw.lean and checks the
-- definitional coincidences the harness prelude (operation-114/wave-14/PX/HarnessPX.lean) relies on.
-- Ingredient line numbers are given with each check.  The last block (closed numerals of the Worldtrace
-- witness) is LANE-ONLY: the harness stubs the witness, so it is checked here, not in the harness.
import ErdosTernary2
import S1NavigationParadox
import S2MirrorLaw
import S3ResidueNavigationLaw
import S4OdometerCutLaw
import S6GhostRayLockLaw
import PBDivisionBTransformationLaw
import PEDivisionEWorldtraceLaw
import PFDivisionFCarryGeometryLaw
import PXAlienMasterLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTGraphV2CoupledUFlux (gstUJumpExact)

-- ===== definitional coincidences the harness relies on (all must be `rfl`) =====
example : digit3 = gstDigitS := rfl                                   -- GSTCanonicalSevenAxisBridge.lean L22 = ErdosTernary2.lean L8993
example : carry4 = gstCarryS := rfl                                   -- L25 = L8991
example : gstDigit = gstDigitS := rfl                                 -- ErdosTernary2.lean L4769 = L8993
example : gstCarry = gstCarryS := rfl                                 -- L4766 = L8991
example (C d : Nat) : gstOutputDigit C d = (C + 4 * d) % 3 := rfl     -- L4874
example (C d : Nat) : gstCellMassV2S C d = C + 4 * d := rfl           -- L13005
example (E R p : Nat) : (pbCell E R p).parentDigit = gstDigitS R p := rfl         -- PBDivisionBTransformationLaw.lean L29
example (E R p : Nat) : (pbCell E R p).parentCarry = gstCarryS R p := rfl         -- L29
example (s : Nat) : s + 3 + 1 = s + 4 := rfl                          -- index forms used by the deliverable
example (s : Nat) : s + 2 + 1 = s + 3 := rfl
example (s : Nat) : s + 3 + 2 = s + 5 := rfl
example (s : Nat) : (3 : Int) ^ (s + 3 + 2) = (3 : Int) ^ (s + 5) := rfl
example : (3 : Nat) ^ 3 = 27 := rfl

-- ===== ingredient theorems (exact statements; byte-exact stand-ins in the harness prelude) =====
-- PFDivisionFCarryGeometryLaw.lean
#check @op114_pf_digit3_eq_gstDigitS                 -- L23
#check @op114_pf_carry4_eq_gstCarryS                 -- L26
#check @op114_pf_carry4_lt_four                      -- L53
#check @op114_pf_digit3_lt_three                     -- L56
#check @op114_pf_quiet_band                          -- L223
#check @op114_pf_quiet_carry_is_previous_digit       -- L245
#check @op114_pf_power_quiet_band                    -- L278
-- PBDivisionBTransformationLaw.lean
#check @pbCell_parentDigit                            -- L43
#check @pbCell_parentCarry                            -- L44
#check @pbRowEvent_eq                                 -- L48
#check @pb_event_cell                                 -- L51
#check @pb_lift_carry                                 -- L264
#check @pb_lift_digit_below                           -- L270
#check @pb_lift_past                                  -- L283
#check @pb_lift_past_power                            -- L295
#check @pb_event_of_past                              -- L326
#check @pb_orbit_digit                                -- L335
#check @pb_orbit_create_iff                           -- L359
#check @pbRotate_event                                -- L478
#check @pbRotate_event_of_past                        -- L486
-- S1NavigationParadox.lean
#check @op114_s1_paradox_past_navigation_power_residueS   -- L43
-- S2MirrorLaw.lean
#check @gst_omega_event_destroy_iff_raw               -- L54
#check @gst_omega_parent_output_digit_eq_cell_outputV2S   -- L83
#check @gst_mirror_fixed_event_is_survive_mass_cellV2S    -- L90
#check @gst_mirror_exchanges_create_destroy           -- L101
#check @gst_mirror_moving_event_iff_create_or_destroy_massV2S   -- L109
-- ErdosTernary2.lean
#check @gst_omega_event_survive_iff_raw               -- L8044
#check @gst_carryS_lt_four_allS                       -- L14671
#check @gst_digitS_lt_three_allS                      -- L14678
-- S3ResidueNavigationLaw.lean
#check @op114_s3_residue_navigation_law               -- L476
-- S4OdometerCutLaw.lean
#check @op114_s4_navigation_digit_is_power_digit      -- L20
#check @op114_s4_navigation_cut_law_via_odometerS     -- L138
-- S6GhostRayLockLaw.lean
#check @GSTGraphV2CoupledUFlux.gst_u_jump_exact_table -- GSTGraphV2CoupledUFlux.lean L136
#check @op114_s6_unit_graph_carry_digit               -- S6 L54
#check @op114_s6_mod9_negative_jump_row2              -- L282
#check @op114_s6_nonnegative_jump_row4_excludes_mod81 -- L319
#check @op114_s6_nonnegative_jump_row3_excludes_mod27 -- L327
#check @GSTFourPowerDirectResidue81.RowFourClass      -- GSTFourPowerDirectResidue81.lean L13
#check @GSTGraphV2InfiniteControl.graph                -- GSTGraphV2InfiniteControl.lean L51
-- PEDivisionEWorldtraceLaw.lean
#check @op114_pe_worldtrace_witness_law               -- L311
#check @GSTWorldtraceMahler.worldtraceWitness         -- GSTWorldtraceMahlerRelativePrecision.lean L35

-- ===== the deliverable's theorems =====
#check @op114_px_alien_master_law
#check @op114_px_alien_master_law_plain
#check @op114_px_jump_six_iff_destroy
#check @op114_px_three_lifts
#print axioms op114_px_alien_master_law

-- ===== LANE-ONLY: closed-numeral instances of the two cases of the master law at s = 3 (t = 0) =====
-- DESTROY case: b = 43 (K = 3^3 * 43 = 321): rows 0..7 of 4^321 are 1,0,0,0,1,1,1,1 and 3^8 | W_3(43), 3^9 ∤ W_3(43).
-- NEITHER case: b = 7 (K = 189): rows 0..7 are 1,0,0,0,1,1,0,1 and 3^7 ∤ W_3(7).
-- REPAIR (wave-19/RY): `by decide` on the first example below exceeded the elaborator's recursion depth on the
-- kernel lane (the power `4 ^ 1161` is above the exponentiation threshold, so it was unfolded one factor at a time).
-- The statements are unchanged.  A digit of `R` is read off the residue `R % 3 ^ (p + 1)` (the lemma below, core
-- arithmetic only); each residue is decided after splitting the exponent with `Nat.pow_mul` / `Nat.pow_mod`, so the
-- decided numerals are `4 ^ 27` and `(4 ^ 27 % 3 ^ 8) ^ 43` instead of `4 ^ 1161`.
theorem op114_px_digit_of_residue (R p c : Nat) (h : R % 3 ^ (p + 1) = c) : digit3 R p = c / 3 ^ p % 3 := by
  obtain ⟨Q, hR⟩ : ∃ Q, R = c + 3 ^ (p + 1) * Q :=
    ⟨R / 3 ^ (p + 1), by rw [← h]; exact (Nat.mod_add_div R (3 ^ (p + 1))).symm⟩
  rw [hR]
  show (c + 3 ^ (p + 1) * Q) / 3 ^ p % 3 = c / 3 ^ p % 3
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.add_mul_mod_self_left]

example : digit3 (4^(3^3 * 43)) 6 = 1 ∧ digit3 (4^(3^3 * 43)) 7 = 1 := by
  have h6 : 4 ^ (3 ^ 3 * 43) % 3 ^ (6 + 1) = 1054 :=
    calc 4 ^ (3 ^ 3 * 43) % 3 ^ (6 + 1)
        = (4 ^ 3 ^ 3 % 3 ^ (6 + 1)) ^ 43 % 3 ^ (6 + 1) := by rw [Nat.pow_mul, Nat.pow_mod]
      _ = 1054 := by decide
  have h7 : 4 ^ (3 ^ 3 * 43) % 3 ^ (7 + 1) = 3241 :=
    calc 4 ^ (3 ^ 3 * 43) % 3 ^ (7 + 1)
        = (4 ^ 3 ^ 3 % 3 ^ (7 + 1)) ^ 43 % 3 ^ (7 + 1) := by rw [Nat.pow_mul, Nat.pow_mod]
      _ = 3241 := by decide
  exact ⟨(op114_px_digit_of_residue _ _ _ h6).trans (by decide),
         (op114_px_digit_of_residue _ _ _ h7).trans (by decide)⟩
example : digit3 (4^(3^3 * 7)) 6 = 0 := by decide
example : (3 : Int)^8 ∣ GSTWorldtraceMahler.worldtraceWitness 43 3 := by decide
example : ¬ (3 : Int)^9 ∣ GSTWorldtraceMahler.worldtraceWitness 43 3 := by decide
example : ¬ (3 : Int)^7 ∣ GSTWorldtraceMahler.worldtraceWitness 7 3 := by decide
