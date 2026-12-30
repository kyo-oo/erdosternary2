-- Operation 114, seat S1 (GST-only law builder). Probe file: compile lane returns exact signatures.
-- Import convention: lakefile.toml declares lean_lib "ErdosTernary2" (the monolith).
import ErdosTernary2

-- Definitions used (ErdosTernary2.lean line numbers in reports/S1.md)
#check @gstParadoxPast                        -- L8279
#check @gstParadoxFuture                      -- L8276
#check @gstParadoxOrigin                      -- L8274
#check @gstOmegaNaturalPastS                  -- L11599
#check @GSTCanonicalOriginEnergyS             -- L8861
#check @gstNavigationConstant                 -- L5102

-- Theorems used
#check @gst_canonical_prefix_residueS         -- L8973
#check @gst_navigation_decomposition          -- L5220
#check @gst_navigation_constant_origin_energyS -- L10354
#check @gst_omega_past_is_origin_prefixS      -- L11789
#check @gst_omega_past_origin_power_fingerprintS -- L11800
#check @gst_infinite_paradox_energy_split     -- L8282
