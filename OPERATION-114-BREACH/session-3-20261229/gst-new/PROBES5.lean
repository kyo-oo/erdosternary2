-- Operation 114, seat S5 (GST-only law builder). Probe file: the compile lane returns exact signatures.
-- Ingredient line numbers are in operation-114/reports/S5.md.
import ErdosTernary2
import GSTWorldtraceArithmetic

-- Monolith ErdosTernary2.lean (root namespace)
#check @noTernaryTwo                        -- L148
#check @gstDigitS                           -- L8993
#check @gstAffineMulCarryS                  -- L8997
#check @GSTBadPairS                         -- L9318
#check @gst_bad_trace_forbids_22S           -- L9322
#check @gst_seeded_affine_digit_shiftS      -- L9042
#check @gstPrefixedModulusS                 -- L12247
#check @gst_prefixed_residue_exactS         -- L12250
#check @gst_prefixed_residue_stepS          -- L12278
#check @gst_prefixed_digit_two_iff_residue_jumpS   -- L12288
#check @gst_prefixed_common_two_iff_double_residue_jumpS -- L12321
#check @GSTNo22S                            -- L12669
#check @gst_no22_of_seeded_badS             -- L12673
#check @gst_no22_div_three_powS             -- L12682
#check @gst_no22_nine_power_boundS          -- L12734

-- GSTWorldtraceArithmetic.lean (namespace GSTWorldtraceArithmetic)
#check @GSTWorldtraceArithmetic.one_add_pow_three_term  -- L88
#check @GSTWorldtraceArithmetic.wt_rebase                -- L156
#check @GSTWorldtraceArithmetic.wt_quad_mod729           -- L163
#check @GSTWorldtraceArithmetic.wt_row_five_read         -- L229
#check @GSTWorldtraceArithmetic.dust_fire_row_seven      -- L301
#check @GSTWorldtraceArithmetic.no22_of_cascade_six      -- L415
#check @GSTWorldtraceArithmetic.pair_read_formula        -- L671
#check @GSTWorldtraceArithmetic.pair_read_fire           -- L736
#check @GSTWorldtraceArithmetic.no22_of_pair_read        -- L761
#check @GSTWorldtraceArithmetic.digit3_row_two_of_residue -- L782
#check @GSTWorldtraceArithmetic.pair_residue_mod27       -- L792
#check @GSTWorldtraceArithmetic.pair_read_fire_general   -- L810
#check @GSTWorldtraceArithmetic.no22_of_pair_read_general -- L821
#check @GSTWorldtraceArithmetic.four_pow_mod9            -- L1010

-- GSTTowerFire.lean (namespace GSTTowerFire)
#check @GSTTowerFire.c                       -- L50
#check @GSTTowerFire.four_pow_three_pow_eq   -- L55
#check @GSTTowerFire.c_mod81                 -- L143

-- Other root files
#check @GSTFourPowerDirectResidue.digit3_eq_of_mod_next   -- GSTFourPowerDirectResidue.lean L77
#check @GSTClimbInfiniteFamily.no22_of_digit_two          -- GSTClimbInfiniteFamily.lean L356
#check @GSTCanonicalSevenAxisBridge.digit3                -- GSTCanonicalSevenAxisBridge.lean L22
