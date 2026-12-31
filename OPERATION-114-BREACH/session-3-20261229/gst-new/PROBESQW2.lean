-- Operation 114, seat QW2 (GST-only law builder: reviving the snapshot-only laws as root modules): probe file for
-- the compile lane (Mathlib present).  Returns the exact signatures of every ingredient used by
-- QW2SnapshotRevivalLaw.lean and checks the definitional coincidences the harness relies on.
-- Import convention: lakefile.toml declares lean_lib "ErdosTernary2".  Every ingredient below is reachable from
-- `import ErdosTernary2` alone (transitive imports; see operation-114/reports/QW2.md section 2).
import ErdosTernary2
import QW2SnapshotRevivalLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GST2DMixedEmergence (outDigit nextCarry)
open GSTU2DEventTransport (HappyCell)

-- ===== definitions (verbatim copies in the harness prelude HarnessQW2.lean) =====
#check @GSTCanonicalSevenAxisBridge.digit3          -- GSTCanonicalSevenAxisBridge.lean L22 (root file)
#check @GSTCanonicalSevenAxisBridge.carry4          -- GSTCanonicalSevenAxisBridge.lean L25 (root file)
#check @GST2DMixedEmergence.outDigit                -- GST2DMixedEmergence.lean L20 (root file)
#check @GST2DMixedEmergence.nextCarry               -- GST2DMixedEmergence.lean L23 (root file)
#check @gstDigitS                                   -- ErdosTernary2.lean L8993
#check @gstCarryS                                   -- ErdosTernary2.lean L8991
#check @gstStepCarryS                               -- ErdosTernary2.lean L8995
#check @gstAffineMulCarryS                          -- ErdosTernary2.lean L8997
#check @GSTBadPairS                                 -- ErdosTernary2.lean L9318
#check @GSTSeededBadTraceS                          -- ErdosTernary2.lean L9999
#check @GSTSeededHappyS                             -- ErdosTernary2.lean L14068
#check @gstStripQuotientS                           -- ErdosTernary2.lean L12464 (attached CarryWordScratch.lean)
#check @gstStripCarryS                              -- ErdosTernary2.lean L12467
#check @gstWideCarryS                               -- ErdosTernary2.lean L12896 (attached StripConservationScratch.lean)
#check @gstWideDigitS                               -- ErdosTernary2.lean L12899
#check @gstLocalRotateS                             -- ErdosTernary2.lean L12216 (attached GSTGraphV2Scratch.lean)
#check @gstPrefixedModulusS                         -- ErdosTernary2.lean L12247
#check @GSTDoubleJumpS                              -- ErdosTernary2.lean L12336
#check @GSTCanonicalOriginEnergyS                   -- ErdosTernary2.lean L8861
#check @GSTU2DEventTransport.HappyCell               -- GSTU2DEventTransport.lean L11 (root file)

-- ===== definitional coincidences (must be `rfl`; the snapshot and root vocabularies coincide) =====
example : GSTCanonicalSevenAxisBridge.digit3 = gstDigitS := rfl
example : GSTCanonicalSevenAxisBridge.carry4 = gstCarryS := rfl
example : GSTCanonicalSevenAxisBridge.digit3 = gstWideDigitS := rfl
example : GSTCanonicalSevenAxisBridge.carry4 = gstWideCarryS 4 := rfl
example (R p i : Nat) : gstWideCarryS (4^i) R p = gstStripQuotientS (R % 3^p) (3^p) i := rfl
example (C d : Nat) :
    gstLocalRotateS (C, d) = (GST2DMixedEmergence.nextCarry C d, GST2DMixedEmergence.outDigit C d) := rfl
example : GSTSeededHappyS =
    (fun D X j => gstDigitS X j = 2 ∧ (gstAffineMulCarryS 4 D X j = 0 ∨ gstAffineMulCarryS 4 D X j = 3)) := rfl
example (C d : Nat) : gstStepCarryS C d = GST2DMixedEmergence.nextCarry C d := rfl
example (C d : Nat) : GSTU2DEventTransport.HappyCell C d ↔ (d = 2 ∧ (C = 0 ∨ C = 3)) := Iff.rfl
-- NOT `rfl` (propositional, via Nat.zero_add): the seed-zero affine carry versus carry4.
example (T p : Nat) : gstAffineMulCarryS 4 0 T p = GSTCanonicalSevenAxisBridge.carry4 T p := by
  unfold gstAffineMulCarryS GSTCanonicalSevenAxisBridge.carry4
  rw [Nat.zero_add]

-- ===== ingredient theorems (axiom stand-ins in the harness; real statements in the compile lane) =====
#check @gst_wide_carry_forward_exactS                -- ErdosTernary2.lean L12903
#check @gst_wide_output_digit_exactS                 -- ErdosTernary2.lean L12939
#check @gst_strip_quotient_succS                     -- ErdosTernary2.lean L12471
#check @gst_strip_carry_lt_fourS                     -- ErdosTernary2.lean L12496
#check @gst_seeded_shared_information_equationS      -- ErdosTernary2.lean L13500
#check @gst_seeded_happy_iff_common_twoS             -- ErdosTernary2.lean L12176
#check @gst_phase0_common_two_iff_double_jumpS      -- ErdosTernary2.lean L12344
#check @gst_phase1_common_two_iff_double_jumpS      -- ErdosTernary2.lean L12359
#check @gst_seeded_bad_iff_no_common_twoS           -- ErdosTernary2.lean L12199
#check @gst_pow4_mod3_oneS                           -- ErdosTernary2.lean L12387
#check @gst_pow4_exponent_lift_one_digitS           -- ErdosTernary2.lean L12393
#check @gst_pow4_exponent_lift_two_digitS           -- ErdosTernary2.lean L12415
#check @gst_pow4_exponent_trit_lift_digitS          -- ErdosTernary2.lean L12432
#check @gst_local_rotate_fiveS                       -- ErdosTernary2.lean L12222
#check @gst_canonical_Q_one_two_eq_455S             -- ErdosTernary2.lean L9699
#check @gst_power_four_strip_conservationS          -- ErdosTernary2.lean L12978
#print axioms gst_wide_carry_forward_exactS
#print axioms gst_wide_output_digit_exactS
#print axioms gst_strip_quotient_succS
#print axioms gst_strip_carry_lt_fourS
#print axioms gst_seeded_shared_information_equationS
#print axioms gst_seeded_happy_iff_common_twoS
#print axioms gst_phase0_common_two_iff_double_jumpS
#print axioms gst_phase1_common_two_iff_double_jumpS
#print axioms gst_seeded_bad_iff_no_common_twoS
#print axioms gst_pow4_mod3_oneS
#print axioms gst_pow4_exponent_lift_one_digitS
#print axioms gst_pow4_exponent_lift_two_digitS
#print axioms gst_pow4_exponent_trit_lift_digitS
#print axioms gst_local_rotate_fiveS
#print axioms gst_canonical_Q_one_two_eq_455S
#print axioms gst_power_four_strip_conservationS

-- ===== the revived laws (signatures; axioms printed by the law module itself) =====
#check @op114_qw2_power_wide_carry_is_strip_quotient       -- revives gst_power_wide_carry_is_strip_quotientS
#check @op114_qw2_four_pow_mod_three                       -- revives gst_four_pow_mod_threeS
#check @op114_qw2_power_strip_quotient_step               -- revives gst_power_strip_quotient_stepS
#check @op114_qw2_power_strip_digit_transport              -- revives gst_power_strip_digit_transportS
#check @op114_qw2_power_strip_digit_from_two              -- revives gst_power_strip_digit_from_twoS
#check @op114_qw2_power_strip_digit_two_of_quotient_mod_three_zero
#check @op114_qw2_power_strip_digit_two_iff_quotient_mod_three_zero
#check @op114_qw2_power_strip_survive_pair_iff            -- revives gst_power_strip_survive_pair_iffS
#check @op114_qw2_power_wide_carry_commuting_square        -- revives gst_power_wide_carry_commuting_squareS
#check @op114_qw2_power_wide_correction_forward            -- revives gst_power_wide_correction_forwardS
#check @op114_qw2_power_common_two_crosses_same_row_iff    -- revives gst_power_common_two_crosses_same_row_iffS
#check @op114_qw2_power_common_two_corrections_forward     -- revives gst_power_common_two_corrections_forwardS
#check @op114_qw2_power_common_two_failed_same_row_has_live_correction
#check @op114_qw2_phase0_seeded_happy_iff_double_jump     -- revives gst_phase0_seeded_happy_iff_double_jumpS
#check @op114_qw2_phase1_seeded_happy_iff_double_jump     -- revives gst_phase1_seeded_happy_iff_double_jumpS
#check @op114_qw2_phase1_seeded_bad_iff_no_double_jump    -- revives gst_phase1_seeded_bad_iff_no_double_jumpS
#check @op114_qw2_physical_crossing_contradicts_parent_bad
#check @op114_qw2_word_1210_resets                       -- revives gst_word_1210_resetsS
#check @op114_qw2_word_12102_synchronizes
#check @op114_qw2_bad_trace_forbids_12102                -- revives gst_bad_trace_forbids_12102S
#check @op114_qw2_level_one_Q2_eq_455                     -- revives gst_level_one_Q2_eq_455S
#check @op114_qw2_level_one_Q2_ternary_121212             -- revives gst_level_one_Q2_ternary_121212S
#check @op114_qw2_level_one_Q1_eq_7                       -- revives gst_level_one_Q1_eq_7S
#check @op114_qw2_level_one_z_eq_2                        -- revives gst_level_one_z_eq_2S
#check @op114_qw2_level_one_455_canonical_factor          -- revives gst_level_one_455_canonical_factorS
#check @op114_qw2_level_one_455_six_world_factor          -- revives gst_level_one_455_six_world_factorS
#check @op114_qw2_nonfixed_five_orbit_charge_zero         -- revives gst_nonfixed_five_orbit_charge_zeroS
#check @op114_qw2_space_charge_table                      -- revives gst_v2_space_charge_tableS
#check @op114_qw2_fixed_cell_charges
#check @op114_qw2_null_big2_orbit_explicit                -- revives gst_null_big2_orbit_explicitS
