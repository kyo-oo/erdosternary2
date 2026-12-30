-- Operation 114, seat PC (Division C — infinite-family amplification, GST-only law builder):
-- THE AMPLIFICATION LAW AND ITS CONVERSE.  Probe file: the compile lane returns the exact
-- signatures.  Line numbers: operation-114/reports/PC.md.
-- Import convention: every compiling root file is importable by its file name on the compile lane
-- (the workflow turns each needed root file into a module).  The ingredients of this seat live in
-- the monolith, three root files and the kernel-checked law module S4OdometerCutLaw.
import S4OdometerCutLaw
import GSTClimbInfiniteFamily
import GSTInfiniteFourPowerNavigation

-- Definitions (file, line)
#check @gstDigitS                                             -- ErdosTernary2.lean L8993
#check @gstNavigationConstant                                 -- ErdosTernary2.lean L5102
#check @c                                                     -- ErdosTernary2.lean L255
#check @noTernaryTwo                                          -- ErdosTernary2.lean L148
#check @hasTernaryTwo                                         -- ErdosTernary2.lean L195
#check @GSTCanonicalSevenAxisBridge.digit3                    -- GSTCanonicalSevenAxisBridge.lean L22
#check @GSTCanonicalSevenAxisBridge.carry4                    -- GSTCanonicalSevenAxisBridge.lean L25
#check @GSTU2DEventTransport.HappyCell                        -- GSTU2DEventTransport.lean L11
#check @GSTClimbInfiniteFamily.CantorianPower                 -- GSTClimbInfiniteFamily.lean L390
#check @GSTInfiniteFourPowerNavigation.four_power_happy_climb -- GSTInfiniteFourPowerNavigation.lean L141

-- Ingredient theorems (law: uniformity + row shift)
#check @GSTBladeWave.wave_digit_periodic                      -- GSTBladeWave.lean L252
#check @op114_s4_odometer_law                                 -- S4OdometerCutLaw.lean L43
#check @op114_s4_trit_splitS                                  -- S4OdometerCutLaw.lean L59
#check @op114_s4_navigation_digit_is_power_digit              -- S4OdometerCutLaw.lean L20

-- Ingredient theorems (law: repository predicates)
#check @gst_pow4_mod3_oneS                                    -- ErdosTernary2.lean L12387
#check @hasTernaryTwo_of_digit                                -- ErdosTernary2.lean L3414
#check @has_two_imp_not_no_two                                -- ErdosTernary2.lean L661
#check @GSTClimbInfiniteFamily.noTernaryTwo_of_forall_digit   -- GSTClimbInfiniteFamily.lean L405

-- Ingredient theorems (law: the same three-free core at the next scale is loud)
#check @lte_identity                                          -- ErdosTernary2.lean L371
#check @c_mod9                                                -- ErdosTernary2.lean L424
#check @c_mod3                                                -- ErdosTernary2.lean L435

-- Core lemmas used by the proofs of PCDivisionCAmplificationLaw.lean
#check @Nat.mod_lt
#check @Nat.div_add_mod
#check @Nat.mod_add_div
#check @Nat.add_mul_div_left
#check @Nat.pow_pos
#check @Nat.pow_succ
#check @Nat.pow_add
#check @Nat.pow_zero
#check @Nat.pow_dvd_pow
#check @Nat.pow_le_pow_right
#check @Nat.mod_eq_zero_of_dvd
#check @Nat.dvd_mul_right_of_dvd
#check @Nat.div_eq_of_lt
#check @Nat.div_one
#check @Nat.one_lt_pow
#check @Nat.add_mul_mod_self_right
#check @Nat.eq_of_mul_eq_mul_right
#check @Nat.mul_lt_mul_of_pos_left
#check @Nat.mul_le_mul_left
#check @Nat.add_le_add
#check @Nat.add_lt_add_right
#check @Nat.add_right_comm
#check @Nat.le_of_lt_succ
#check @Nat.lt_of_lt_of_le
#check @Nat.lt_or_ge
#check @Nat.eq_zero_of_le_zero
#check @Bool.eq_iff_iff
#check @bne_iff_ne
#check @List.mem_filter
#check @List.mem_range
#check @List.mem_singleton
#check @List.filter_cons
#check @List.nodup_cons
#check @List.mem_flatMap
#check @List.flatMap_cons
#check @List.length_flatMap
#check @List.mem_map
#check @List.mem_append
#check @List.append_of_mem
#check @List.nodup_append
#check @List.all_eq_true
#check @List.length_map
#check @List.sum_cons
#check @List.map_cons
#check @List.length_cons
#check @List.length_append
