-- Operation 114, seat S4 (GST-only law builder): exponent-trit odometer x Navigation cut digit.
-- Probe file: the compile lane returns the exact signatures.  Line numbers: operation-114/reports/S4.md.
-- Import convention: lakefile.toml declares lean_lib "ErdosTernary2" (the monolith); import it first
-- (as PROBES1.lean).  GSTBladeWave is a root of lean_lib "GSTLocalClosure" (lakefile.toml) and carries
-- the theorem behind Main.lean L86-88.  Main.lean itself is the root of lean_exe "erdosternary2" and
-- imports the monolith, so it is NOT imported here (see the note at the bottom).
import ErdosTernary2
import GSTBladeWave

-- Definitions used
#check @gstDigitS                                    -- ErdosTernary2.lean L8993
#check @gstCarryS                                    -- ErdosTernary2.lean L8991
#check @gstNavigationConstant                        -- ErdosTernary2.lean L5102
#check @GSTNavigationWitness                         -- ErdosTernary2.lean L5108
#check @c                                            -- ErdosTernary2.lean L255
#check @GSTCanonicalSevenAxisBridge.digit3           -- GSTCanonicalSevenAxisBridge.lean L22 (same body as gstDigitS)

-- The exponent-trit odometer (monolith tail, block GSTExponentLiftScratch)
#check @gst_pow4_mod3_oneS                           -- L12387
#check @gst_pow4_exponent_lift_one_digitS            -- L12393
#check @gst_pow4_exponent_lift_two_digitS            -- L12415
#check @gst_pow4_exponent_trit_lift_digitS           -- L12432  (TARGET ingredient 1)

-- The LTE block at every level (discharges hA and hc of the odometer for p >= 1)
#check @lte_identity                                 -- L371
#check @c_mod3                                       -- L435

-- The Navigation cut block (monolith tail, block CanonicalOriginCutIntersectionScratch)
#check @gst_canonical_origin_cut_carryS              -- L10979
#check @gst_navigation_constant_mod3_allS            -- L11017
#check @gst_canonical_origin_cut_digitS              -- L11037  (TARGET ingredient 2)
#check @gst_canonical_origin_cut_witnessS            -- L11065
#check @gst_canonical_bad_forbids_cut_shiftS         -- L11096

-- The blade wave's periodicity (root file; Main.lean L86-88 is its packaging)  (TARGET ingredient 3)
#check @GSTBladeWave.wave_mod                        -- GSTBladeWave.lean L223
#check @GSTBladeWave.wave_digit_periodic             -- GSTBladeWave.lean L252
#check @GSTBladeWave.digit_two_of_dust_root          -- GSTBladeWave.lean L105
#check @GSTBladeWave.digit_three_of_dust_root        -- GSTBladeWave.lean L119

-- Main.lean L81-92, fourth conjunct L86-88 = GSTBladeWave.wave_digit_periodic (Main.lean L89-92).
-- If the lane has built the executable's modules, replace the two imports above by `import Main` and run:
-- import Main
-- #check @the_blade_wave_wire
