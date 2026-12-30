-- Operation 114, seat PH (Division H — determinant surplus and integrality): probe file for the compile lane.
-- Compile lane (Mathlib present): returns the exact signatures of every ingredient used by
-- PHDivisionHDeterminantLaw.lean, and checks the definitional coincidences the harness relies on.
-- Import convention: lakefile.toml declares lean_lib "ErdosTernary2".  The law modules of gst-new are
-- imported by module name (PFDivisionFCarryGeometryLaw, PBDivisionBTransformationLaw, S2MirrorLaw).
-- Ingredient line numbers: operation-114/reports/PH.md (section 2).
import ErdosTernary2
import PFDivisionFCarryGeometryLaw
import PBDivisionBTransformationLaw
import S2MirrorLaw
import PHDivisionHDeterminantLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)

-- ===== cell lattice (verbatim copies in the harness prelude) =====
#check @GSTCanonicalSevenAxisBridge.digit3                    -- GSTCanonicalSevenAxisBridge.lean L22
#check @GSTCanonicalSevenAxisBridge.carry4                    -- L25
#check @GSTU2DEventTransport.HappyCell                        -- GSTU2DEventTransport.lean L11
#check @gstCarryS                                             -- ErdosTernary2.lean L8991
#check @gstDigitS                                             -- L8993
#check @gstCellMassV2S                                        -- L13005
#check @gstCellOutputV2S                                      -- L13007
#check @gstCellNextCarryV2S                                   -- L13009
#check @gst_cell_survive_iff_massV2S                          -- L13020
#check @gst_cell_create_iff_massV2S                           -- L13031
#check @gst_cell_destroy_iff_massV2S                          -- L13042
#check @GSTFourPowerDirectResidue.digit3                      -- GSTFourPowerDirectResidue.lean L9
#check @GSTFourPowerDirectAdditionCarry.pow4_binary_initial_state   -- GSTFourPowerDirectAdditionCarry.lean L169

-- ===== event lattice (verbatim copies in the harness prelude) =====
#check @GSTOmegaState                                         -- ErdosTernary2.lean L6844
#check @GSTOmegaEvent                                         -- L8023
#check @gstOmegaParentOutputDigit                             -- L8030
#check @gstOmegaEventOfState                                  -- L8033
#check @GSTOmegaEvent.mirror                                  -- L8066
#check @gst_omega_event_survive_iff_raw                       -- L8044

-- ===== PF carry-geometry laws (ingredients) =====
#check @op114_pf_digit3_eq_direct                             -- PFDivisionFCarryGeometryLaw.lean L34
#check @op114_pf_carry4_zero                                  -- L49
#check @op114_pf_cell_vertical                                -- L63
#check @op114_pf_quiet_band                                   -- L223
#check @op114_pf_quiet_carry_is_previous_digit                -- L245
#check @op114_pf_first_two_carry                              -- L290

-- ===== S2 mirror law and PB signed mirror cell (ingredients) =====
#check @gst_omega_event_create_iff_raw                        -- S2MirrorLaw.lean L26
#check @gst_omega_parent_output_digit_eq_cell_outputV2S       -- S2MirrorLaw.lean L83
#check @pbMirrorCell                                          -- PBDivisionBTransformationLaw.lean L90
#check @pbMirrorCell_parentCarry                              -- L101
#check @pbMirrorCell_parentDigit                              -- L103
#check @pbMirrorCell_event                                    -- L116

-- ===== definitional coincidences the harness relies on =====
example (R p : Nat) : digit3 R p = gstDigitS R p := rfl
example (R p : Nat) : carry4 R p = gstCarryS R p := rfl
example (C d : Nat) : gstCellNextCarryV2S C d = (C + 4 * d) / 3 := rfl
example (w : GSTOmegaState) :
    gstOmegaParentOutputDigit w = gstCellOutputV2S w.parentCarry w.parentDigit := rfl
example (w : GSTOmegaState) :
    (pbMirrorCell w).parentCarry = (3 - w.parentCarry % 3) % 3 := rfl

-- ===== the PH laws (signatures for the record) =====
#check @op114_ph_cellDet
#check @op114_ph_rowDet
#check @op114_ph_detSum
#check @op114_ph_mirrorCarry
#check @op114_ph_mirrorDigit
#check @op114_ph_mirrorDet
#check @op114_ph_rowDet_eq
#check @op114_ph_quiet_rowDet_eq
#check @op114_ph_quiet_rowDet_unit
#check @op114_ph_quiet_rowDet_table
#check @op114_ph_quiet_cell_kernel
#check @op114_ph_quiet_rowDet_kernel
#check @op114_ph_surplus_upper
#check @op114_ph_surplus_abs
#check @op114_ph_power_surplus
#check @op114_ph_exit_det
#check @op114_ph_create_two_det_four
#check @op114_ph_mirror_create_mass_two
#check @op114_ph_mirror_survive_mass_eleven
#check @op114_ph_quiet_mirror_linear
#check @op114_ph_quiet_mirror_kernel
