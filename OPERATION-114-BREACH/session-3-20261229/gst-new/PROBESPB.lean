-- Operation 114, seat PB (Division B -- exotic space of ternary).  Probe file: the compile lane
-- returns the exact signatures of everything PBDivisionBTransformationLaw.lean uses.
-- Import convention: lakefile.toml declares lean_lib "ErdosTernary2" (the monolith; import first, as
-- PROBES1.lean) and lean_lib "GSTLocalClosure" with root GSTBladeWave (as PROBES4.lean).  The three
-- law modules S1/S2/S4 live next to this file (gst-new/) and import only the monolith (+ GSTBladeWave).
-- In this sandbox (core Lean, no Mathlib) the file was elaborated against a prelude of verbatim
-- definition copies + axiom stand-ins (operation-114/wave-13/PB/HarnessPB.lean); the compile lane
-- replaces that prelude by the real imports below.
import ErdosTernary2
import GSTBladeWave
import S1NavigationParadox
import S2MirrorLaw
import S4OdometerCutLaw

-- Definitions used (ErdosTernary2.lean line numbers)
#check @gstDigit                                -- L4769
#check @gstOutputDigit                          -- L4874
#check @gstNavigationConstant                   -- L5102
#check @gstInfiniteParadoxEnergy                -- L6827
#check @GSTOmegaState                           -- L6844
#check @GSTOmegaEvent                           -- L8023
#check @GSTOmegaEvent.mirror                    -- L8066
#check @GSTOmegaEvent.Active                    -- L8072
#check @gstOmegaParentOutputDigit               -- L8030
#check @gstOmegaEventOfState                    -- L8033
#check @gstParadoxFuture                        -- L8276
#check @gstParadoxPast                          -- L8279
#check @gstCarryS                               -- L8991
#check @gstDigitS                               -- L8993
#check @gstCellMassV2S                          -- L13005
#check @gstCellOutputV2S                        -- L13007
#check @GSTCanonicalSevenAxisBridge.digit3      -- GSTCanonicalSevenAxisBridge.lean L22

-- Repository theorems used
#check @gst_infinite_paradox_energy_conservation -- L6830
#check @gst_omega_event_survive_iff_raw          -- L8044
#check @gst_omega_event_mirror_involutive        -- L8078
#check @four_mul_digit_equation                  -- L4248
#check @gst_carryS_lt_four_allS                  -- L14671
#check @gst_digitS_lt_three_allS                 -- L14678
#check @gst_cell_survive_iff_massV2S             -- L13020
#check @gst_cell_create_iff_massV2S              -- L13031
#check @gst_cell_destroy_iff_massV2S             -- L13042
#check @GSTBladeWave.digit3_mod_pow              -- GSTBladeWave.lean L56
#check @GSTBladeWave.digit3_congr                -- GSTBladeWave.lean L72
#check @GSTBladeWave.wave_mod                    -- GSTBladeWave.lean L223
#check @gst_omega_event_of_state_eq_if           -- S2MirrorLaw.lean L14
#check @gst_omega_event_create_iff_raw           -- S2MirrorLaw.lean L26
#check @gst_omega_event_destroy_iff_raw          -- S2MirrorLaw.lean L54
#check @gst_omega_parent_output_digit_eq_cell_outputV2S -- S2MirrorLaw.lean L83
#check @op114_s4_digit3_eq_gstDigitS             -- S4OdometerCutLaw.lean L14
#check @op114_s4_navigation_digit_is_power_digit -- S4OdometerCutLaw.lean L20
#check @op114_s4_odometer_law                    -- S4OdometerCutLaw.lean L43
#check @op114_s4_lift_exponentS                  -- S4OdometerCutLaw.lean L53
#check @op114_s4_navigation_cut_law_via_odometerS -- S4OdometerCutLaw.lean L138
#check @op114_s1_paradox_past_navigation_power_residueS -- S1NavigationParadox.lean L43

-- Core Lean facts the proofs rely on (kernel-checked here on 4.33.0-rc2, no Mathlib)
#check @Nat.mod_mod_of_dvd
#check @Nat.pow_succ
#check @Nat.pow_dvd_pow
#check @Nat.mul_le_mul_left
#check @Nat.mod_eq_of_lt
#check @Nat.mod_add_div
#check @Nat.add_mul_mod_self_left
#check @Nat.add_mul_mod_self_left
#check @Nat.mul_comm
#check @Nat.mul_add
#check @Nat.add_assoc
#check @GSTOmegaState.mk.injEq
