-- Operation 114, seat PF (Division F — unified equations and carry geometry): probe file for the compile lane.
-- Compile lane (Mathlib present): returns the exact signatures of every ingredient used by
-- PFDivisionFCarryGeometryLaw.lean, and checks the definitional coincidences the harness relies on.
-- Import convention: lakefile.toml declares lean_lib "ErdosTernary2".  Every ingredient below is reachable
-- from `import ErdosTernary2` alone (transitive imports; see operation-114/reports/PF.md section 4).
-- Ingredient line numbers: operation-114/reports/PF.md (section 2).
import ErdosTernary2
import PFDivisionFCarryGeometryLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
open GST2DMixedEmergence (outDigit nextCarry)

-- ===== definitions (verbatim copies in the harness header) =====
#check @GSTCanonicalSevenAxisBridge.digit3                    -- GSTCanonicalSevenAxisBridge.lean L22
#check @GSTCanonicalSevenAxisBridge.carry4                    -- L25
#check @GST2DMixedEmergence.outDigit                          -- GST2DMixedEmergence.lean L20
#check @GST2DMixedEmergence.nextCarry                         -- L23
#check @GSTU2DEventTransport.HappyCell                        -- GSTU2DEventTransport.lean L11
#check @gstDigitS                                             -- ErdosTernary2.lean L8993
#check @gstCarryS                                             -- L8991
#check @gstStepCarryS                                         -- L8995
#check @gstAffineMulCarryS                                    -- L8997
#check @gstCellMassV2S                                        -- L13005
#check @gstCellOutputV2S                                      -- L13007
#check @gstCellNextCarryV2S                                   -- L13009
#check @gstWideCarryS                                         -- L12896 (attached StripConservationScratch.lean)
#check @gstWideDigitS                                         -- L12899
#check @GSTFourPowerDirectResidue.digit3                      -- GSTFourPowerDirectResidue.lean L9
#check @GSTFourPowerDirectAdditionCarry.directCarry4          -- GSTFourPowerDirectAdditionCarry.lean L11
#check @GSTFourPowerDirectAdditionCarry.binaryCarry           -- L16
#check @GSTFourPowerDirectExistence.CommonTwo                 -- GSTFourPowerDirectExistence.lean L19

-- ===== definitional coincidences (must be `rfl`; the snapshot and root vocabularies coincide) =====
example : GSTCanonicalSevenAxisBridge.digit3 = gstDigitS := rfl
example : GSTCanonicalSevenAxisBridge.carry4 = gstCarryS := rfl
example : GSTCanonicalSevenAxisBridge.digit3 = GSTFourPowerDirectResidue.digit3 := rfl
example : GSTCanonicalSevenAxisBridge.carry4 = GSTFourPowerDirectAdditionCarry.directCarry4 := rfl
example : GSTCanonicalSevenAxisBridge.digit3 = gstWideDigitS := rfl
example : GSTCanonicalSevenAxisBridge.carry4 = gstWideCarryS 4 := rfl
example : GST2DMixedEmergence.outDigit = gstCellOutputV2S := rfl
example : GST2DMixedEmergence.nextCarry = gstCellNextCarryV2S := rfl
example : GST2DMixedEmergence.nextCarry = gstStepCarryS := rfl

-- ===== ingredient theorems (exact statements; stand-ins in the harness header) =====
#check @GSTCanonicalSevenAxisBridge.carry4_forward_exact     -- GSTCanonicalSevenAxisBridge.lean L52
#check @GSTCanonicalSevenAxisBridge.digit3_mul_four_exact     -- L67
#check @GSTFourPowerDirectAdditionCarry.digit3_lt_three      -- GSTFourPowerDirectAdditionCarry.lean L20
#check @GSTFourPowerDirectAdditionCarry.directCarry4_lt_four -- L25
#check @GSTFourPowerDirectAdditionCarry.binaryCarry_lt_two   -- L69
#check @gst_cell_mass_conservationV2S                         -- ErdosTernary2.lean L13012
#check @gst_cell_survive_iff_massV2S                          -- L13020
#check @gst_cell_create_iff_massV2S                           -- L13031
#check @gst_cell_destroy_iff_massV2S                          -- L13042
#check @gst_carryS_lt_four_allS                               -- L14671
#check @gst_two_two_forces_happy_gateS                        -- L9220
#check @gst_seed_zero_affine_carry_eq_physicalS               -- L15183
#check @gst_power_four_strip_conservationS                    -- L12978
#check @gst_seeded_shared_information_equationS               -- L13500
#check @GSTFourPowerDirectFailedRelocationState.failed_relocation_forces_post_witness_state      -- GSTFourPowerDirectFailedRelocationState.lean L25
#check @GSTFourPowerDirectFailedRelocationState.failed_relocation_forces_equal_non_two_row       -- L59
#check @GSTFourPowerDirectFailedRelocationState.carry_three_non_two_state_next_carry             -- L142

-- ===== the laws of this seat (PFDivisionFCarryGeometryLaw.lean) =====
#check @op114_pf_digit3_eq_gstDigitS
#check @op114_pf_carry4_eq_gstCarryS
#check @op114_pf_carry4_eq_directCarry4
#check @op114_pf_digit3_eq_direct
#check @op114_pf_carry4_eq_wide
#check @op114_pf_digit3_eq_wide
#check @op114_pf_outDigit_eq
#check @op114_pf_nextCarry_eq
#check @op114_pf_nextCarry_eq_step
#check @op114_pf_carry4_zero
#check @op114_pf_carry4_lt_four
#check @op114_pf_digit3_lt_three
#check @op114_pf_cell_vertical
#check @op114_pf_cell_horizontal
#check @op114_pf_cell_mass
#check @op114_pf_strip_conservation_root
#check @op114_pf_strip_conservation_eq_cell_mass
#check @op114_pf_quiet_move_table
#check @op114_pf_quiet_next_ne_three
#check @op114_pf_quiet_next_eq_digit
#check @op114_pf_band_next_ne_two
#check @op114_pf_quiet_create_iff
#check @op114_pf_band_create_iff
#check @op114_pf_carry_three_entry
#check @op114_pf_carry_three_exit
#check @op114_pf_carry_two_entry
#check @op114_pf_carry_zero_entry
#check @op114_pf_after_digit_two
#check @op114_pf_quiet_band
#check @op114_pf_quiet_carry_is_previous_digit
#check @op114_pf_quiet_cells_and_moves
#check @op114_pf_power_quiet_band
#check @op114_pf_first_two_carry
#check @op114_pf_first_two_species
#check @op114_pf_first_two_species_of_row_below
#check @op114_pf_two_two_forces_happy
#check @op114_pf_two_two_repository_form
#check @op114_pf_failed_relocation_fourth_species
#check @op114_pf_binary_one_iff
#check @op114_pf_failed_relocation_binary_carry
#check @op114_pf_wide_carry_square
#check @op114_pf_power_wide_carry_square
#check @op114_pf_wide_carry_additive
#check @op114_pf_power_wide_carry_additive
#check @op114_pf_power_wide_carry_square_both_sides
