-- Operation 114, seat PE (Division E — Worldtrace witness law): probe file for the compile lane.
-- Compile lane (Mathlib present): returns the exact signatures of every ingredient used by
-- PEDivisionEWorldtraceLaw.lean, then the signatures of the new laws.  Import convention:
-- lakefile.toml declares lean_lib "ErdosTernary2"; the gst-new modules are imported by module name.
-- Ingredient line numbers: operation-114/reports/PE.md (section 2).
import ErdosTernary2
import GSTTowerFire
import GSTWorldtraceArithmetic
import GSTWorldtraceMahlerRelativePrecision
import GSTClimbInfiniteFamily
import GSTTailFOneLane
import S5WorldtraceTailLaw
import PEDivisionEWorldtraceLaw

open GSTCanonicalSevenAxisBridge (digit3)

-- ===== ingredients (exact statements, with line numbers) =====
#check @GSTCanonicalSevenAxisBridge.digit3              -- GSTCanonicalSevenAxisBridge.lean L22
#check @noTernaryTwo                                    -- ErdosTernary2.lean L148
#check @GSTTowerFire.c                                  -- GSTTowerFire.lean L50
#check @GSTTowerFire.four_pow_three_pow_eq              -- L55
#check @GSTTowerFire.c_mod9                             -- L121
#check @GSTTowerFire.c_mod81                            -- L143
#check @GSTTowerFire.prefaced_digit                     -- L159
#check @GSTFourPowerDirectResidue.digit3_eq_of_mod_next -- GSTFourPowerDirectResidue.lean L77
#check @GSTWorldtraceArithmetic.one_add_pow_three_term  -- GSTWorldtraceArithmetic.lean L88
#check @GSTWorldtraceArithmetic.wt_rebase               -- L156
#check @GSTWorldtraceArithmetic.wt_row_eight_read       -- L249
#check @GSTWorldtraceArithmetic.digit3_row_two_of_residue -- L782
#check @GSTWorldtraceArithmetic.pair_residue_mod27      -- L792
#check @GSTWorldtraceArithmetic.pair_read_fire_general  -- L810
#check @GSTWorldtraceMahler.worldtraceHead              -- GSTWorldtraceMahlerRelativePrecision.lean L31
#check @GSTWorldtraceMahler.worldtraceWitness           -- L35
#check @GSTWorldtraceMahler.worldtraceWitness_factor    -- L75
#check @GSTWorldtraceMahler.worldtraceWitness_baseline  -- L89
#check @GSTClimbInfiniteFamily.no22_of_digit_two        -- GSTClimbInfiniteFamily.lean L356
#check @GSTTailFOneLane.one_lane_three_free_decomposition -- GSTTailFOneLane.lean L67
#check @GSTTailFOneLane.one_lane_fire_of_mod3_two      -- L98
#check @GSTTailFOneLane.one_lane_fire_of_tower_mod9_one -- L105
#check @GSTTailFOneLane.one_lane_row2_fire              -- L113
#check @op114_s5_wtTail                                 -- S5WorldtraceTailLaw.lean L29
#check @op114_s5_wtTail_eq                              -- S5WorldtraceTailLaw.lean L33

-- ===== the new laws =====
#check @op114_pe_quietTo
#check @op114_pe_head_is_product_residue
#check @op114_pe_witness_row_form
#check @op114_pe_witness_automatic
#check @op114_pe_automatic_split
#check @op114_pe_automatic_floor_sharp
#check @op114_pe_three_dvd_two_add_one
#check @op114_pe_digit_div_three
#check @op114_pe_row_factor_precision
#check @op114_pe_row_factor_precision_from_two
#check @op114_pe_mul_factor
#check @op114_pe_dvd_cancel_pow
#check @op114_pe_witness_precision_nat
#check @op114_pe_witness_precision
#check @op114_pe_sq
#check @op114_pe_cube
#check @op114_pe_mul_sq
#check @op114_pe_mul_cube
#check @op114_pe_mul_lin
#check @op114_pe_regroup
#check @op114_pe_prefaced_tower_read
#check @op114_pe_worldtrace_witness_law
#check @op114_pe_witness_row_dichotomy
#check @op114_pe_quiet_precision_exact
#check @op114_pe_row_two_quiet_iff
#check @op114_pe_rows_two_three_of_residue
#check @op114_pe_product_residue_mod27
#check @op114_pe_witness_row_kill
#check @op114_pe_witness_row_quiet_iff
#check @op114_pe_witness_row_kills
#check @op114_pe_pair_read_agrees
#check @op114_pe_double_witness_row
#check @op114_pe_two_sheets_two_witness_rows
#check @op114_pe_quiet_row_two
#check @op114_pe_quiet_row_eight
#check @op114_pe_quiet_dust_family
#check @op114_pe_quiet_exponent_family
#check @op114_pe_c_one
#check @op114_pe_dust_rows_exact
#check @op114_pe_dust_witness_law
#check @op114_pe_quiet_does_not_force_precision
