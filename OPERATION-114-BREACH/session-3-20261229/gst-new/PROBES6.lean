-- Operation 114, seat S6 (GST-only law builder). Probe file: the compile lane returns exact signatures.
-- Ingredients of S6GhostRayLockLaw.lean (line numbers in the repository root files / the monolith).
import ErdosTernary2
import GSTGhostRayExclusion
import GSTTowerFire
import GSTCanonicalTailLTE
import GSTFourPowerDirectResidue
import GSTFourPowerDirectResidue27
import GSTFourPowerDirectResidue81
import GSTFourPowerDirectExistence
import GSTFourPowerDirectHappyBridge
import GSTFourPowerHappyProvider
import GSTPrefixOneSeedCore
import GSTGraphV2CanonicalPhaseSteering
import GSTGraphV2CanonicalPhaseWaveProbe
import GSTGraphV2FourPowerRelocation
import GSTGraphV2CoupledUFlux
import GSTGraphV2InfiniteControl
import GSTCanonicalSevenAxisBridge
import GSTU2DEventTransport
import GSTCanonicalTailStateIso
import GSTGraphV2CanonicalTerminalExtinctionProbe

-- Definitions used
#check @GSTGhostRay.GhostRay                              -- GSTGhostRayExclusion.lean L46
#check @GSTTowerFire.c                                    -- GSTTowerFire.lean L50
#check @GSTCanonicalTailLTE.lteCoeff                      -- GSTCanonicalTailLTE.lean L9
#check @GSTFourPowerDirectResidue.lteCoeff                -- GSTFourPowerDirectResidue.lean L14 (the monolith's, used from ErdosTernary2.lean L17154)
#check @GSTFourPowerDirectResidue.digit3                  -- GSTFourPowerDirectResidue.lean L9
#check @GSTFourPowerDirectResidue81.RowFourClass          -- GSTFourPowerDirectResidue81.lean L13
#check @GSTFourPowerDirectExistence.CommonTwo             -- GSTFourPowerDirectExistence.lean L19
#check @GSTFourPowerDirectExistence.FourPowerDirectExistence -- GSTFourPowerDirectExistence.lean L26
#check @GSTPrefixOneSeedCore.unitTail                     -- GSTPrefixOneSeedCore.lean L18
#check @GSTPrefixOneSeedCore.prefixOffset                 -- GSTPrefixOneSeedCore.lean L21
#check @GSTCanonicalSevenAxisBridge.digit3                -- GSTCanonicalSevenAxisBridge.lean L22
#check @GSTCanonicalSevenAxisBridge.carry4                -- GSTCanonicalSevenAxisBridge.lean L25
#check @GSTCanonicalSevenAxisBridge.vertex                -- GSTCanonicalSevenAxisBridge.lean L41
#check @GSTU2DEventTransport.HappyCell                    -- GSTU2DEventTransport.lean L11
#check @GSTCanonicalTailStateIso.HappyCell                -- GSTCanonicalTailStateIso.lean L15
#check @GSTGraphV2InfiniteControl.graph                   -- GSTGraphV2InfiniteControl.lean L51
#check @GSTGraphV2CoupledUFlux.gstUJumpExact              -- GSTGraphV2CoupledUFlux.lean L133
#check @c                                                 -- ErdosTernary2.lean L255 (the monolith's LTE coefficient)

-- Theorems used
#check @GSTGhostRay.c_eq_lteCoeff                         -- GSTGhostRayExclusion.lean L56
#check @GSTGhostRay.ghost_congruence                      -- GSTGhostRayExclusion.lean L143
#check @GSTGhostRay.ghost_tower_lock                      -- GSTGhostRayExclusion.lean L157
#check @GSTGhostRay.ghost_witness                         -- GSTGhostRayExclusion.lean L182
#check @GSTGhostRay.ghost_convergence                     -- GSTGhostRayExclusion.lean L196
#check @GSTGhostRay.ghost_head_unit                       -- GSTGhostRayExclusion.lean L210
#check @GSTTowerFire.four_pow_three_pow_eq                -- GSTTowerFire.lean L55
#check @GSTCanonicalTailLTE.pow4_three_power_lte_exact    -- GSTCanonicalTailLTE.lean L16
#check @GSTFourPowerDirectResidue.pow4_three_power_lte_exact -- GSTFourPowerDirectResidue.lean L21
#check @GSTFourPowerDirectResidue.row_two_overlap_of_mod9_five_or_six -- GSTFourPowerDirectResidue.lean L177
#check @GSTFourPowerDirectResidue27.row_three_overlap_of_mod27_classes -- GSTFourPowerDirectResidue27.lean L14
#check @GSTFourPowerDirectResidue81.row_four_overlap_of_mod81_classes -- GSTFourPowerDirectResidue81.lean L45
#check @GSTFourPowerHappyProvider.commonTwoAt_ge_three_to_physical_happy -- GSTFourPowerHappyProvider.lean L42
#check @GSTFourPowerDirectHappyBridge.commonTwo_to_physical_happy_row -- GSTFourPowerDirectHappyBridge.lean L20
#check @GSTGraphV2FourPowerRelocation.four_power_happy_iff_consecutive_digit_two -- GSTGraphV2FourPowerRelocation.lean L77
#check @GSTGraphV2FourPowerRelocation.graph_happy_iff_consecutive_digit_two -- GSTGraphV2FourPowerRelocation.lean L31
#check @GSTGraphV2CanonicalTerminalExtinctionProbe.physical_happy_forces_negative_u_jump -- GSTGraphV2CanonicalTerminalExtinctionProbe.lean L18
#check @GSTGraphV2CanonicalTerminalExtinctionProbe.physical_bad_forces_nonnegative_u_jump -- GSTGraphV2CanonicalTerminalExtinctionProbe.lean L31
#check @GSTGraphV2CoupledUFlux.gst_u_jump_exact_table     -- GSTGraphV2CoupledUFlux.lean L136
#check @GSTPrefixOneSeedCore.unitTail_eq_lteCoeff         -- GSTPrefixOneSeedCore.lean L24
#check @GSTPrefixOneSeedCore.unitTail_prefix_one          -- GSTPrefixOneSeedCore.lean L39
#check @lte_identity                                      -- ErdosTernary2.lean L371
#check @c_mod3                                            -- ErdosTernary2.lean L435

-- M6's remaining proposed compositions of this seat (not used in the law file; signatures for the record)
#check @GSTGraphV2CanonicalPhaseSteering.lteCoeff_mod9_seven_of_one_le -- GSTGraphV2CanonicalPhaseSteering.lean L20
#check @GSTGraphV2CanonicalPhaseSteering.prefixOffset_mod3_two         -- GSTGraphV2CanonicalPhaseSteering.lean L48
#check @GSTGraphV2CanonicalPhaseWaveProbe.lteCoeff_mod27_sixteen_of_two_le -- GSTGraphV2CanonicalPhaseWaveProbe.lean L68
#check @GSTGraphV2CanonicalPhaseWaveProbe.prefixOffset_mod9_five       -- GSTGraphV2CanonicalPhaseWaveProbe.lean L102
