-- Operation 114, seat PA (Division A — GST-only law builder): probe file for the compile lane.
-- Compile lane (Mathlib present): returns the exact signatures of every ingredient used by
-- PADivisionAForcingLaw.lean.  Import convention: lakefile.toml declares lean_lib "ErdosTernary2".
-- Ingredient line numbers: operation-114/reports/PA.md (section 2).
import ErdosTernary2
import GSTClimbInfiniteFamily
import GSTGraphV2OmegaWaveLaw
import GSTGraphV2PerfectPowerBlockProbe
import GSTGraphV2Production
import GSTWorldtraceArithmetic
import S1NavigationParadox
import S4OdometerCutLaw
import S7OmegaObservedDigitLaw
import PADivisionAForcingLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
open GSTClimbInfiniteFamily (CantorianPower cantorian_no_two noTernaryTwo_of_forall_digit)

-- Definitions used (ErdosTernary2.lean line numbers)
#check @noTernaryTwo                                  -- L148
#check @hasTernaryTwo                                  -- L195
#check @GSTSpace                                       -- L4759
#check @gstCarry                                       -- L4766
#check @gstDigit                                       -- L4769
#check @gstSpaceAt                                     -- L4778
#check @GSTBadPair                                     -- L4996
#check @gstNavigationConstant                          -- L5102
#check @GSTNavigationWitness                           -- L5108
#check @GSTOmegaState                                  -- L6844 (structure; fields parentCarry, parentDigit)
#check @gstOmega                                       -- L6870
#check @GSTOmegaGatePolynomial                         -- L6939
#check @GSTOmegaBadSet                                 -- L7030
#check @GSTOmegaInfiniteBadTrace                       -- L7035
#check @gstParadoxOrigin                               -- L8274
#check @gstParadoxFuture                               -- L8276
#check @gstParadoxPast                                 -- L8279
#check @GSTCompleteBadTrace                            -- L8484
#check @gstCarryS                                      -- L8991
#check @gstDigitS                                      -- L8993
#check @gstStepCarryS                                  -- L8995
#check @gstAffineMulCarryS                             -- L8997
#check @GSTBadPairS                                    -- L9318
#check @gstHandwrittenUChargeS                         -- L9381
#check @GSTNo22S                                       -- L12669

-- Theorems used (ErdosTernary2.lean)
#check @hasTernaryTwo_of_digit                         -- L3414
#check @has_two_imp_not_no_two                         -- L661
#check @gst_omega_gate_polynomial_zero_iff             -- L6943
#check @gst_omega_gate_zero_closes_parent              -- L6973
#check @gst_omega_noInfiniteBadTrace_iff_zeroSet_nonempty -- L7040 (probe only)
#check @gst_omega_parent_projection                    -- L6925 (probe only)
#check @gst_omega_infiniteBadTrace_iff_seededAffine    -- L7276 (the Ω∞ route to the U-bounds; probe only)
#check @gst_complete_bad_of_no_navigation              -- L8495
#check @gst_no_navigation_of_complete_bad              -- L8488 (probe only)
#check @gst_origin_digit2_bad_impossible               -- L8519
#check @gst_origin_one_bad_impossible                  -- L8531
#check @gst_seeded_affine_digit_shiftS                 -- L9042
#check @gstAffineS_forward_exact_all                   -- L9212
#check @gst_bad_trace_forbids_22S                      -- L9322 (probe only)
#check @gst_bad_prefix_u_potential_boundS              -- L9458
#check @gst_complete_bad_u_potential_terminal_boundS   -- L9506
#check @gst_seed_one_complete_bad_u_boundS             -- L9525
#check @gst_prefix_one_omega_bad_u_potential_boundS    -- L9579 (probe only; the brief's Ω U-potential bound)
#check @gst_prefix_one_omega_bad_u_terminal_boundS     -- L9593 (probe only)
#check @gst_residual_null_origin_one_bad_impossible_allS -- L10653
#check @gst_residual_null_bad_forces_deeper_originS    -- L10668
#check @gst_residual_null_second_trit_one_impossibleS  -- L10897
#check @gst_no22_of_seeded_badS                        -- L12673 (probe only)
#check @gst_no22_div_three_powS                        -- L12682
#check @gst_no22_nine_power_boundS                     -- L12734
#check @gst_seeded_bad_nine_power_boundS               -- L12766 (probe only)

-- Root files
#check @GSTCanonicalSevenAxisBridge.digit3             -- GSTCanonicalSevenAxisBridge.lean L22
#check @GSTCanonicalSevenAxisBridge.carry4             -- GSTCanonicalSevenAxisBridge.lean L25
#check @GSTU2DEventTransport.HappyCell                 -- GSTU2DEventTransport.lean L11
#check @GSTClimbInfiniteFamily.CantorianPower          -- GSTClimbInfiniteFamily.lean L390
#check @GSTClimbInfiniteFamily.noTernaryTwo_of_forall_digit -- GSTClimbInfiniteFamily.lean L405
#check @GSTClimbInfiniteFamily.cantorian_no_two        -- GSTClimbInfiniteFamily.lean L428
#check @GSTClimbInfiniteFamily.pow4_mod3               -- GSTClimbInfiniteFamily.lean L394 (probe only)
#check @GSTClimbInfiniteFamily.the_act_iff_no_cantorian -- GSTClimbInfiniteFamily.lean L439 (probe only)
#check @GSTGraphV2OmegaWaveLaw.omegaCutWord            -- GSTGraphV2OmegaWaveLaw.lean L138 (probe only)
#check @GSTGraphV2OmegaWaveLaw.omega_cut_digit         -- GSTGraphV2OmegaWaveLaw.lean L187 (the ν-law behind S7)
#check @GSTGraphV2OmegaWaveLaw.omega_cut_happy_gate    -- GSTGraphV2OmegaWaveLaw.lean L228 (probe only)
#check @GSTGraphV2Production.residualGateRow           -- GSTGraphV2Production.lean L273
-- removed, name does not exist on this branch: #check @GSTGraphV2PerfectPowerBlock.digit3_window      -- GSTGraphV2PerfectPowerBlockProbe.lean L901 (probe only)
#check @GSTWorldtraceArithmetic.wt_row_five_read       -- GSTWorldtraceArithmetic.lean L229

-- Kernel-checked law files (gst-new)
#check @op114_s1_paradox_past_navigation_power_residueS -- S1NavigationParadox.lean L43
#check @op114_s4_digit3_eq_gstDigitS                   -- S4OdometerCutLaw.lean L14
#check @op114_s4_navigation_digit_is_power_digit       -- S4OdometerCutLaw.lean L20
#check @op114_s4_odometer_law                          -- S4OdometerCutLaw.lean L43
#check @op114_s4_navigation_cut_law_via_odometerS      -- S4OdometerCutLaw.lean L138
#check @op114_s4_odometer_cut_witnessS                 -- S4OdometerCutLaw.lean L152 (probe only)
#check @op114_s7_gate_row_eq_succ                      -- S7OmegaObservedDigitLaw.lean L123
#check @op114_s7_gate_row_cut_digit                    -- S7OmegaObservedDigitLaw.lean L131
#check @op114_s7_gate_row_happy                        -- S7OmegaObservedDigitLaw.lean L146 (probe only)
#check @op114_s7_window_prefix_nat                     -- S7OmegaObservedDigitLaw.lean L46 (probe only)

-- The deliverable
#check @op114_pa_cantorian_complete_bad
#check @op114_pa_cantorian_omega_bad
#check @op114_pa_cantorian_forbids_origin_two
#check @op114_pa_cantorian_forbids_origin_one
#check @op114_pa_cantorian_forbids_origin_four
#check @op114_pa_cantorian_forbids_second_trit
#check @op114_pa_odometer_forces_lift
#check @op114_pa_cut_forces_origin_trit
#check @op114_pa_quiet_u_potential_bound
#check @op114_pa_quiet_u_terminal_bound_seed_one
#check @op114_pa_quiet_nine_power_bound
#check @op114_pa_cantorian_two_ceilings
#check @op114_pa_quiet_power_residue_of_origin_prefix
#check @op114_pa_cantorian_forces_worldtrace_row_five
#check @op114_pa_forced_configuration_realized
