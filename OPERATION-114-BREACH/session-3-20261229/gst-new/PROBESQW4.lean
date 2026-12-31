-- Operation 114, seat QW4: probe file for the compile lane (signatures of every ingredient; `#print axioms` in the law file).
import ErdosTernary2
import QW4RegenerationLaw
#check @gstOmega
#check @GSTOmegaBadSet
#check @GSTOmegaInfiniteBadTrace
#check @GSTOmegaChildZeroSet
#check @GSTOmegaBadBlock
#check @GSTSeededAffineBadTrace
#check @GSTSeededBadTraceS
-- REPAIR (wave-18/RX): `GSTPrefixOneUPotentialTailS` is not a repository declaration (the name is
-- `gstPrefixOneUPotentialTailS`, checked on the next line); the stale check is commented out, nothing else changed.
-- #check @GSTPrefixOneUPotentialTailS
#check @gstPrefixOneUPotentialTailS
#check @GSTHardPrefixOneTailS
#check @GSTCanonicalBlockS
#check @gstCanonicalPrefixOffsetS
#check @GSTOriginClosed
#check @GSTResidualBoundary
#check @GSTResidualOmegaTermination
#check @gst_omega_infiniteBadTrace_iff_seededAffine
#check @gst_seeded_bad_trace_regenerates_tailS
#check @gst_seeded_affine_carry_semigroupS
#check @gst_seeded_affine_digit_shiftS
#check @gstNavigationWitness_iff_not_badTrace
#check @gst_hard_tail_parent_navigationS
#check @gst_navigation_constant_unit_prefixS
#check @gst_canonical_prefix_offset_mod3S
#check @gst_canonical_block_unit_mod3S
#check @gst_residual_null_branch_reductionS
#check @gst_residual_null_origin_one_bad_impossible_allS
#check @gst_origin_not_closed_boundary
#check @gst_omega_childZeroSet_nonempty_of_navigation_witness
#check @gst_omega_infiniteBadTrace_blocks
#check @gst_omega_affine_tail_block_echo
#check @gst_omega_origin_exact
#check @gst_omega_universal_equation
#check @gst_residual_origin_descent_certificate
#check @op114_qw4_regen_iff_trit_one_branch
#check @op114_qw4_regen_of_termination
#check @op114_qw4_termination_iff_three_worlds
#check @op114_qw4_block_steps_live
#check @op114_qw4_world_stable_iff_block
#check @op114_qw4_s1_k_ge_four_orbit
