-- Operation 114, seat AX3: compile-lane probes for AX3CancellationCreationLaw.lean (ingredients by name).
import QW3DualityCriterionLaw
import PBDivisionBTransformationLaw
import S3ResidueNavigationLaw
open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
#check @op114_pf_cell_horizontal
#check @op114_pf_carry4_lt_four
#check @op114_pf_digit3_lt_three
#check @op114_qw3_row_criterion
#check @gst_omega_event_create_iff_raw
#check @gst_omega_event_destroy_iff_raw
#check @gst_omega_event_survive_iff_raw
#check @gst_mirror_exchanges_create_destroy
#check @gst_omega_active_mirror_fixed_iff_survive
#check @pbRowEvent_eq
#check @pb_event_cell
#check @pb_lift_carry
#check @pb_orbit_mirror_create_to_destroy
#check @pb_orbit_mirror_destroy_to_create
#check @op114_s4_odometer_law
#check @four_pow_mod27
#check @gstNavigationWitness_of_digit_carry_zero
/-- vocabulary coincidences (all `rfl`) -/
example (R p : Nat) : digit3 R p = gstDigitS R p := rfl
example (R p : Nat) : carry4 R p = gstCarryS R p := rfl
example (C d : Nat) : gstOutputDigit C d = (C + 4 * d) % 3 := rfl
example (R p : Nat) : pbRowEvent R p = gstOmegaEventOfState (pbCell R R p) := rfl
