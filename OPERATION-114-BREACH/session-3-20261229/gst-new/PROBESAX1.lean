-- Operation 114, seat AX1: compile-lane probes for AX1MasterTransformationLaw.lean (ingredients by name, rfl coincidences).
import ErdosTernary2
import GSTBladeWave
import S1NavigationParadox
import S2MirrorLaw
import S3ResidueNavigationLaw
import S4OdometerCutLaw
import PBDivisionBTransformationLaw
import PDDivisionDDecimationLaw
import QW3DualityCriterionLaw

open GSTU2DEventTransport (HappyCell)  -- REPAIR (wave-18/RX): the name lives in that namespace
#check @gst_canonical_prefix_residueS
#check @gst_navigation_constant_origin_energyS
#check @gst_infinite_paradox_energy_conservation
#check @gst_omega_event_survive_iff_raw
#check @gst_omega_event_create_iff_raw
#check @gst_omega_event_destroy_iff_raw
#check @gst_carryS_lt_four_allS
#check @gst_digitS_lt_three_allS
#check @gst_omega_event_of_state_eq_if
#check @op114_s4_navigation_digit_is_power_digit
#check @op114_s4_navigation_cut_law_via_odometerS
#check @op114_s3_class_mod27
#check @op114_pd_free_lift
#check @op114_pd_prefix_law
#check @op114_qw3_cell_criterion
#check @op114_qw3_two_cell_iff_event
#check @pbCell
#check @pbRowEvent
#check @pbMirrorCell
#check @pbRotate
#check @pb_event_cell
#check @pb_lift_carry
#check @pb_lift_residue
#check @pb_lift_past
#check @pb_lift_digit_below
#check @pb_orbit_digit
#check @pb_orbit_output
#check @pb_orbit_survive_iff
#check @pb_orbit_create_iff
#check @pb_orbit_destroy_iff
#check @pb_orbit_carry_zero_sheet
#check @pb_orbit_signed_sheets
#check @pb_cut_forcing_trit
#check @pbRotate_conserves_energy
#check @pbRotate_event
#check @pbRotate_event_of_past
/-- vocabulary coincidences (all `rfl`) -/
example (R p : Nat) : (pbCell R R p).parentCarry = gstCarryS R p := rfl
example (R p : Nat) : (pbCell R R p).parentDigit = gstDigitS R p := rfl
example (C d : Nat) : gstCellOutputV2S C d = (C + 4 * d) % 3 := rfl
example (C d : Nat) : HappyCell C d = (d = 2 ∧ (C = 0 ∨ C = 3)) := rfl
example (w : GSTOmegaState) : gstOmegaParentOutputDigit (pbMirrorCell w) = gstOutputDigit ((3 - w.parentCarry % 3) % 3) (gstOmegaParentOutputDigit w) := rfl
