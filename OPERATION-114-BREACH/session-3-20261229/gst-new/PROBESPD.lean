-- Operation 114, seat PD (Division D — integer-point exclusion, GST-only law builder): PROBE FILE.
-- The compile lane returns the exact signatures of every ingredient used by
-- PDDivisionDDecimationLaw.lean.  Line numbers: operation-114/reports/PD.md.
-- Import convention: every compiling root file is importable by its file name on the compile lane;
-- S4OdometerCutLaw is the kernel-checked seat module of gst-new/.
import ErdosTernary2
import GSTGraphV2OmegaWaveLaw
import GSTHypothesisKill
import GSTTowerFire
import GSTGhostRayExclusion
import GSTClimbInfiniteFamily
import GSTWorldtraceMahlerRelativePrecision
import GSTInfiniteFourPowerNavigation
import GSTCanonicalTailLTE
import GSTFourPowerDirectResidue
import GSTCanonicalSevenAxisBridge
import S4OdometerCutLaw

-- Definitions (file, line)
#check @gstNavigationConstant                       -- ErdosTernary2.lean L5102
#check @gstDigitS                                   -- ErdosTernary2.lean L8993
#check @gstDigit                                    -- ErdosTernary2.lean L4769
#check @noTernaryTwo                                -- ErdosTernary2.lean L148
#check @GSTCanonicalSevenAxisBridge.digit3          -- GSTCanonicalSevenAxisBridge.lean L22
#check @GSTCanonicalTailLTE.lteCoeff                -- GSTCanonicalTailLTE.lean L9
#check @GSTFourPowerDirectResidue.lteCoeff          -- GSTFourPowerDirectResidue.lean L14
#check @GSTTowerFire.c                              -- GSTTowerFire.lean L50
#check @GSTTowerFire.c_zero                         -- GSTTowerFire.lean L52
#check @GSTGhostRay.GhostRay                        -- GSTGhostRayExclusion.lean L46
#check @GSTGraphV2OmegaWaveLaw.omegaGeoSum          -- GSTGraphV2OmegaWaveLaw.lean L133
#check @GSTGraphV2OmegaWaveLaw.omegaCutWord         -- GSTGraphV2OmegaWaveLaw.lean L138
#check @GSTGraphV2OmegaWaveLaw.omegaShadow          -- GSTGraphV2OmegaWaveLaw.lean L617
#check @GSTClimbInfiniteFamily.CantorianPower       -- GSTClimbInfiniteFamily.lean L390
#check @GSTWorldtraceMahler.ResidualGhostCompression -- GSTWorldtraceMahlerRelativePrecision.lean L57
#check @GSTInfiniteFourPowerNavigation.four_power_happy_climb -- GSTInfiniteFourPowerNavigation.lean L141
#check @GSTHypothesisKill.TheHypothesis             -- GSTHypothesisKill.lean L94
#check @GSTHypothesisKill.pi1000Head1               -- GSTHypothesisKill.lean L332
#check @GSTHypothesisKill.pi1000Head2               -- GSTHypothesisKill.lean L334
#check @GSTHypothesisKill.pi1000Head4               -- GSTHypothesisKill.lean L336
#check @GSTHypothesisKill.pi1000Head5               -- GSTHypothesisKill.lean L338
#check @GSTHypothesisKill.pi1000Head7               -- GSTHypothesisKill.lean L340
#check @GSTHypothesisKill.pi1000Head8               -- GSTHypothesisKill.lean L342
#check @GSTHypothesisKill.head9                     -- GSTHypothesisKill.lean L382

-- Ingredient theorems (monolith)
#check @erdos_ternary_2_unconditional_except_shadow -- ErdosTernary2.lean L17017
#check @no_two_false_digit_witness                  -- ErdosTernary2.lean L18354
#check @gst_canonical_prefix_recurrenceS            -- ErdosTernary2.lean L8919 (the prefix law, s ≥ 1)
#check @gst_canonical_origin_cut_digitS             -- ErdosTernary2.lean L11037 (the cut law, s ≥ 1)
#check @gst_navigation_constant_origin_energyS      -- ErdosTernary2.lean L10354
#check @lte_identity                                -- ErdosTernary2.lean L371
#check @c_mod3                                      -- ErdosTernary2.lean L435

-- Ingredient theorems (root files)
#check @GSTGraphV2OmegaWaveLaw.omega_cut_factor     -- GSTGraphV2OmegaWaveLaw.lean L145
#check @GSTGraphV2OmegaWaveLaw.omega_digit_two_cases -- GSTGraphV2OmegaWaveLaw.lean L631
#check @GSTClimbInfiniteFamily.pow4_mod3            -- GSTClimbInfiniteFamily.lean L394
#check @GSTClimbInfiniteFamily.no22_of_digit_two    -- GSTClimbInfiniteFamily.lean L356
#check @GSTGhostRay.c_eq_lteCoeff                   -- GSTGhostRayExclusion.lean L56
#check @GSTGhostRay.c_stable                        -- GSTGhostRayExclusion.lean L67
#check @GSTGhostRay.exists_three_free_decomp        -- GSTGhostRayExclusion.lean L230
#check @GSTTowerFire.four_pow_three_pow_eq          -- GSTTowerFire.lean L55
#check @GSTCanonicalTailLTE.pow4_three_power_lte_exact   -- GSTCanonicalTailLTE.lean L16
#check @GSTFourPowerDirectResidue.pow4_three_power_lte_exact -- GSTFourPowerDirectResidue.lean L21
#check @GSTHypothesisKill.omega_cut_diagonal        -- GSTHypothesisKill.lean L652
#check @GSTHypothesisKill.wave_word_freeze          -- GSTHypothesisKill.lean L700
#check @GSTHypothesisKill.head9_mod3                -- GSTHypothesisKill.lean L547
#check @GSTHypothesisKill.ghost_pin                 -- GSTHypothesisKill.lean L489
#check @GSTHypothesisKill.ghost_ray_wall            -- GSTHypothesisKill.lean L532
#check @GSTHypothesisKill.tower_candidate_wall      -- GSTHypothesisKill.lean L710
#check @GSTHypothesisKill.hypothesis_faces          -- GSTHypothesisKill.lean L100
#check @GSTHypothesisKill.the_hypothesis_of_climb   -- GSTHypothesisKill.lean L132

-- Ingredient theorems (seat module S4, kernel-checked)
#check @op114_s4_digit3_eq_gstDigitS                -- S4OdometerCutLaw.lean L14
#check @op114_s4_navigation_digit_is_power_digit    -- S4OdometerCutLaw.lean L20
#check @op114_s4_odometer_law                       -- S4OdometerCutLaw.lean L43
#check @op114_s4_navigation_cut_law_via_odometerS   -- S4OdometerCutLaw.lean L138

-- Core lemmas the composition proofs rely on (signatures must be unchanged on the lane)
#check @Nat.pow_pos
#check @Nat.one_lt_pow
#check @Nat.pow_le_pow_right
#check @Nat.add_mul_div_left
#check @Nat.div_add_mod
#check @Nat.mod_mod_of_dvd
#check @Nat.pow_dvd_pow
#check @Nat.mod_mul_mod
#check @Nat.add_mul_mod_self_left
#check @Nat.mul_mod_right
#check @Nat.pow_mul
#check @Nat.pow_succ
#check @Nat.div_eq_of_lt
#check @Nat.mod_lt
#check @Nat.mod_eq_of_lt
#check @Nat.dvd_iff_mod_eq_zero
#check @Nat.eq_of_mul_eq_mul_left
#check @List.filter_cons
#check @List.mem_filter
#check @List.mem_range
#check @List.mem_flatMap
#check @List.flatMap_cons
#check @List.length_flatMap
#check @List.mem_singleton
#check @false_or
#check @Nat.le_mul_of_pos_right
#check @Nat.mul_lt_mul_of_pos_left
#check @Nat.mul_le_mul_left
