-- Operation 114, seat PG (Division G -- cardinal worlds and Navigation).  Probe file: the compile lane
-- returns the exact signatures of everything PGDivisionGNavigationLaw.lean uses.
-- Import convention: lakefile.toml declares lean_lib "ErdosTernary2" (the monolith; import first, as
-- PROBES1.lean); the law modules S1/S2/PB live next to this file (gst-new/) and import the monolith
-- (PB also GSTBladeWave and S4OdometerCutLaw).  `GSTGraphV2OmegaWaveLaw.omegaCutWord` (the cut word of the
-- `hTailF` hypothesis, used at ErdosTernary2.lean L17097) is in the monolith's import closure.
-- In this sandbox (core Lean, no Mathlib) the file was elaborated against a prelude of verbatim definition
-- copies + axiom stand-ins (operation-114/wave-13/PG/HarnessPG.lean); the compile lane replaces that prelude
-- by the real imports below.
import ErdosTernary2
import S1NavigationParadox
import S2MirrorLaw
import PBDivisionBTransformationLaw

-- Definitions used (ErdosTernary2.lean line numbers)
#check @c                                     -- L255
#check @gstNavigationConstant                 -- L5102
#check @gstInfiniteParadoxEnergy              -- L6827
#check @GSTOmegaState                         -- L6844
#check @GSTOmegaEvent                         -- L8023
#check @gstOmegaEventOfState                  -- L8033
#check @GSTOmegaEvent.mirror                  -- L8066
#check @GSTOmegaEvent.Active                  -- L8072
#check @gstParadoxOrigin                      -- L8273
#check @gstParadoxFuture                      -- L8276
#check @gstParadoxPast                        -- L8279
#check @gstCarryS                             -- L8991
#check @gstDigitS                             -- L8993
#check @GSTGraphV2OmegaWaveLaw.omegaCutWord   -- GSTGraphV2OmegaWaveLaw.lean L138

-- Repository theorems used (ErdosTernary2.lean line numbers)
#check @gst_navigation_decomposition                    -- L5220
#check @gst_navigation_constant_b1_recurrence           -- L5320
#check @gst_navigation_constant_general_recurrence      -- L5378
#check @gstNavigationConstant_one                       -- L5845
#check @gst_navigation_constant_mul3                    -- L5815
#check @lte_identity                                    -- L371
#check @gst_canonical_origin_cut_multiplier_mod3S       -- L11009
#check @gst_infinite_paradox_energy_conservation        -- L6830
#check @gst_infinite_paradox_energy_split               -- L8282
#check @gst_omega_event_mirror_involutive               -- L8078
#check @gst_omega_active_mirror_fixed_iff_survive       -- L8083
#check @gst_omega_active_nonfixed_iff_create_or_destroy -- L8087
#check @GSTGraphV2OmegaWaveLaw.omega_cut_factor         -- GSTGraphV2OmegaWaveLaw.lean L145
#check @op114_s1_paradox_past_navigation_power_residueS -- S1NavigationParadox.lean L43
#check @gst_mirror_exchanges_create_destroy             -- S2MirrorLaw.lean L101
#check @pb_orbit_survive_iff                            -- PBDivisionBTransformationLaw.lean L350
#check @pb_orbit_mirror_create_to_destroy               -- PBDivisionBTransformationLaw.lean L427
#check @pb_orbit_mirror_destroy_to_create               -- PBDivisionBTransformationLaw.lean L443
#check @pbMirrorCell_event                              -- PBDivisionBTransformationLaw.lean L116
#check @pbMirrorCell_returns_event                      -- PBDivisionBTransformationLaw.lean L185
#check @pbRotate_event                                  -- PBDivisionBTransformationLaw.lean L478
#check @pbRotate_returns_event                          -- PBDivisionBTransformationLaw.lean L517
#check @pbRowEvent                                      -- PBDivisionBTransformationLaw.lean L41
#check @pbRotate                                        -- PBDivisionBTransformationLaw.lean L464

-- Core Lean facts the proofs rely on (kernel-checked here on 4.33.0-rc2, no Mathlib)
#check @Nat.mod_lt
#check @Nat.mul_lt_mul_left
#check @Nat.mul_le_mul_left
#check @Nat.mul_succ
#check @Nat.succ_le_of_lt
#check @Nat.add_lt_add_left
#check @Nat.pow_pos
#check @Nat.one_lt_pow
#check @Nat.pow_succ
#check @Nat.pow_add
#check @Nat.pow_one
#check @Nat.pow_zero
#check @Nat.pow_dvd_pow
#check @Nat.mod_mod_of_dvd
#check @Nat.mod_add_div
#check @Nat.add_mul_div_left
#check @Nat.mod_eq_of_lt
#check @Nat.add_mul_mod_self_left
#check @Nat.add_mod
#check @Nat.add_mod_mod
#check @Nat.mul_mod
#check @Nat.mod_mod
#check @Nat.mul_mod_mul_left
#check @Nat.mul_add
#check @Nat.mul_one
#check @Nat.mul_assoc
#check @Nat.mul_left_comm
#check @Nat.mul_comm
#check @Nat.add_assoc
#check @Nat.add_comm
#check @Nat.add_left_cancel
#check @Nat.mul_left_cancel

-- Closed-numeral probes (kernel reduction by `decide`; no native_decide)
theorem probes_pg_c1 : c 1 = 7 := by decide
theorem probes_pg_unit_zero : gstNavigationConstant 0 1 = 1 := by decide
theorem probes_pg_c0_convention : c 0 = 7 := by decide
theorem probes_pg_recurrence_s1 : gstNavigationConstant 1 (1 + 3*2)
    = c 1 + 3 * 4^(3^1) * gstNavigationConstant 2 2 := by decide
theorem probes_pg_recurrence_s0 : gstNavigationConstant 0 (1 + 3*1)
    = gstNavigationConstant 0 1 + 3 * 4^(3^0) * gstNavigationConstant 1 1 := by decide
theorem probes_pg_past_transport_s1 : gstParadoxPast 1 (gstNavigationConstant 1 (1 + 3*1)) 2
    = (gstParadoxPast 1 (c 1) 2 + 4^(3^1) * gstParadoxPast 2 (gstNavigationConstant 2 1) 1) % 3^(1+1+2) := by
  decide
theorem probes_pg_past_transport_multiplicative : 1 + gstParadoxPast 1 (gstNavigationConstant 1 (1 + 3*1)) 2
    = 4^(3^1) * (1 + gstParadoxPast 2 (gstNavigationConstant 2 1) 1) % 3^(1+1+2) := by decide
theorem probes_pg_energy_transport : gstInfiniteParadoxEnergy 1 (gstNavigationConstant 1 (1 + 3*1)) 2
    = 4^(3^1) * gstInfiniteParadoxEnergy 2 (gstNavigationConstant 2 1) 0 := by decide
theorem probes_pg_mirror_twice (e : GSTOmegaEvent) : (e.mirror).mirror = e := by cases e <;> decide
theorem probes_pg_signed_mirror_survive :
    gstOmegaEventOfState (pbMirrorCell (pbCell 1 1 0)) = (gstOmegaEventOfState (pbCell 1 1 0)).mirror := by
  decide
theorem probes_pg_lifted_event_create : pbRowEvent (4^(3^1 * (1 + 3^1 * 2))) (1 + 1 + 1) = GSTOmegaEvent.create := by
  decide
theorem probes_pg_lifted_event_is_mirror : pbRowEvent (4^(3^1 * (1 + 3^1 * ((2 + gstCarryS (4^(3^1 * 1)) (1 + 1 + 1)) % 3)))) (1 + 1 + 1)
    = (pbRowEvent (4^(3^1 * (1 + 3^1 * 2))) (1 + 1 + 1)).mirror := by decide
theorem probes_pg_c2 : c 2 = 9709 := by decide

#print axioms probes_pg_c1
#print axioms probes_pg_unit_zero
#print axioms probes_pg_c0_convention
#print axioms probes_pg_recurrence_s1
#print axioms probes_pg_recurrence_s0
#print axioms probes_pg_past_transport_s1
#print axioms probes_pg_past_transport_multiplicative
#print axioms probes_pg_energy_transport
#print axioms probes_pg_mirror_twice
#print axioms probes_pg_signed_mirror_survive
#print axioms probes_pg_lifted_event_create
#print axioms probes_pg_lifted_event_is_mirror
#print axioms probes_pg_c2
