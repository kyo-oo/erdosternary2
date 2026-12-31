-- Operation 114, seat PY: LANE PROBE for PYResidualFaceLaw.lean (compile lane).  Checks that every
-- ingredient used by the deliverable exists with the expected statement in the repository build.
import ErdosTernary2
import GSTTailFFourthDimension
import GSTGraphV2OmegaWaveLaw
import GSTClimbInfiniteFamily
import PDDivisionDDecimationLaw
import S4OdometerCutLaw
import PADivisionAForcingLaw
import GSTInfiniteFourPowerNavigation
import PYResidualFaceLaw

-- the six open statements (verbatim in operation-114/wave-15/PY/NOTES-statements.md)
#check @GSTTailFFourthDimension.tailF_row_primitive
#check @GSTTailFFourthDimension.tailF_tower_primitive
#check @GSTResidualBoundary
#check @GSTResidualOmegaTermination
#check @GSTCanonicalResidualInfiniteSupportBridgeS
#check @GSTInfiniteFourPowerNavigation.four_power_happy_climb
-- ingredients
#check @GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF
#check @GSTGraphV2OmegaWaveLaw.omega_row_level_digit_two
#check @GSTGraphV2OmegaWaveLaw.omegaCutWord
#check @gst_residual_navigation_lift_of_omega_termination
#check @gst_navigation_witness_all_of_residual
#check @gst_omega_gate_polynomial_zero_iff
#check @gst_omega_parent_projection
#check @gst_origin_not_closed_boundary
#check @gst_residual_prefix_one_no_bad_of_infinite_support_bridgeS
#check @finite_origin_contradictionS
#check @op114_pd_omega_cut_word_eq_navigation
#check @op114_pd_tower_c_eq_navigation
#check @op114_pd_cut_diagonal
#check @op114_s4_navigation_digit_is_power_digit
#check @op114_pa_exists_digit_two_of_not_cantorian
#check @op114_pa_omega_bad_of_quiet
-- the deliverable
#print axioms op114_py_lower_bound_of_digit_two
#print axioms op114_py_row_primitive_of_power_digit_two
#print axioms op114_py_row_primitive_of_not_cantorian
#print axioms op114_py_tailF_of_row_and_termination
#print axioms op114_py_tower_primitive_of_termination_and_window
#print axioms op114_py_not_closed_of_boundary
#print axioms op114_py_termination_iff_boundary
#print axioms op114_py_bridge_iff_termination_level_one
#print axioms op114_py_bridge_of_termination
#print axioms op114_py_termination_iff_u_descent
#print axioms op114_py_termination_forces_parent_two
