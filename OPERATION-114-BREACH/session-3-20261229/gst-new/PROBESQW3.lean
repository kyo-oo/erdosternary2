-- Operation 114, seat QW3: compile-lane probes for QW3DualityCriterionLaw.lean (ingredients by name, rfl coincidences).
import PFDivisionFCarryGeometryLaw
import S2MirrorLaw
open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
#check @gst_cell_survive_iff_massV2S
#check @gst_cell_create_iff_massV2S
#check @gst_cell_destroy_iff_massV2S
#check @hasTernaryTwo_of_digit
#check @hasTernaryTwo_pos
#check @gst_duality
#check @gst_omega_event_survive_iff_raw
#check @gst_omega_event_create_iff_raw
#check @gst_omega_parent_output_digit_eq_cell_outputV2S
#check @op114_pf_cell_horizontal
#check @op114_pf_cell_vertical
#check @op114_pf_cell_mass
#check @op114_pf_carry_three_entry
#check @op114_pf_quiet_create_iff
#check @op114_pf_quiet_move_table
#check @op114_pf_carry4_lt_four
#check @op114_pf_digit3_lt_three
#check @d_identity
#check @three_pow_2j_pos
#check @gst_navigation_decomposition
#check @gst_three_world_factor_rawS
#check @gst_three_world_mixed_factor_exactS
#check @gst_handwritten_three_world_joined_prefix_closedS
#check @GSTGraphV2SixAdicSynchronizedShadows.six_iso_iff_synchronized_shadows
#check @gst_affine_prefix_digit
#check @gstDigit
#check @gstMixedWorldFactorS
/-- vocabulary coincidences (all `rfl`) -/
example (R p : Nat) : digit3 R p = gstDigit R p := rfl
example (R p : Nat) : carry4 R p = gstCarry R p := rfl
example (R p : Nat) : carry4 R p = gstCarryS R p := rfl
example (R p : Nat) : digit3 R p = gstDigitS R p := rfl
example (C d : Nat) : HappyCell C d = (d = 2 ∧ (C = 0 ∨ C = 3)) := rfl
-- (the law theorems `op114_qw3_*` themselves are #checked in the lane by importing QW3DualityCriterionLaw;
--  the harness cannot see them.  The body of `op114_qw3_hCreation` is checked verbatim against the monolith's
--  `gst_duality` hypothesis by operation-114/wave-16/QW3/check_statements.py.)
