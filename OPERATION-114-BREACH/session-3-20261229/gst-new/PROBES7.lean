-- Operation 114, seat S7 (GST-only law builder): Ω observed digit × weighted prefix (window law),
-- and the residual gate row as an LTE cut row.  Probe file: the compile lane returns the exact
-- signatures.  Line numbers: operation-114/reports/S7.md.
-- Import convention: every compiling root file is importable by its file name on the compile lane
-- (the workflow turns each needed root file into a module).  The ingredients of this seat live in
-- three root files; the monolith is not needed (none of the ingredients is stated in it).
import GSTGraphV2OmegaWaveLaw
import GSTGraphV2PerfectPowerBlockProbe
import GSTGraphV2Production

-- Definitions (file, line)
#check @GSTCanonicalSevenAxisBridge.digit3                   -- GSTCanonicalSevenAxisBridge.lean L22
#check @GSTCanonicalSevenAxisBridge.carry4                   -- GSTCanonicalSevenAxisBridge.lean L25
#check @GSTCanonicalSevenAxisBridge.vertex                   -- GSTCanonicalSevenAxisBridge.lean L41
#check @GSTU2DEventTransport.HappyCell                       -- GSTU2DEventTransport.lean L11
#check @GSTGraphV2InfiniteControl.graph                      -- GSTGraphV2InfiniteControl.lean L51
#check @GSTGraphV2OmegaWaveLaw.omegaGeoSum                   -- GSTGraphV2OmegaWaveLaw.lean L133
#check @GSTGraphV2OmegaWaveLaw.omegaCutWord                  -- GSTGraphV2OmegaWaveLaw.lean L138
#check @GSTGraphV2HandwrittenOmegaUBlock.originTrit          -- GSTGraphV2HandwrittenOmegaUBlock.lean L23
#check @GSTGraphV2HandwrittenOmegaUBlock.originTail          -- GSTGraphV2HandwrittenOmegaUBlock.lean L25
#check @GSTGraphV2HandwrittenOmegaUBlock.residualEnergy      -- GSTGraphV2HandwrittenOmegaUBlock.lean L54
#check @GSTGraphV2Production.cell                            -- GSTGraphV2Production.lean L69
#check @GSTGraphV2Production.rectangle                       -- GSTGraphV2Production.lean L159
#check @GSTGraphV2Production.originFrame                     -- GSTGraphV2Production.lean L204
#check @GSTGraphV2Production.residualFrame                   -- GSTGraphV2Production.lean L255
#check @GSTGraphV2Production.residualGateRow                 -- GSTGraphV2Production.lean L273
#check @GSTGraphV2Production.residualGateFrame               -- GSTGraphV2Production.lean L287

-- Ingredient theorems (law a): observer law × weighted prefix
#check @GSTGraphV2OmegaWaveLaw.omega_cut_factor              -- GSTGraphV2OmegaWaveLaw.lean L145
#check @GSTGraphV2OmegaWaveLaw.omega_cut_word_linear         -- GSTGraphV2OmegaWaveLaw.lean L2786
#check @GSTGraphV2OmegaWaveLaw.omega_observed_digit          -- GSTGraphV2OmegaWaveLaw.lean L2827
#check @GSTGraphV2OmegaWaveLaw.digit3_window                 -- GSTGraphV2OmegaWaveLaw.lean L901
#check @GSTGraphV2PerfectPowerBlock.digit3_weighted_prefix_nat -- GSTGraphV2PerfectPowerBlockProbe.lean L84
#check @GSTGraphV2PerfectPowerBlock.digit3_weighted_prefix_int -- GSTGraphV2PerfectPowerBlockProbe.lean L95
#check @GSTGraphV2PerfectPowerBlock.digit3_add_shift         -- GSTGraphV2PerfectPowerBlockProbe.lean L210

-- Ingredient theorems (law b): the gate row as an LTE cut row
#check @GSTGraphV2OmegaWaveLaw.omega_cut_digit               -- GSTGraphV2OmegaWaveLaw.lean L187
#check @GSTGraphV2OmegaWaveLaw.omega_cut_carry_zero          -- GSTGraphV2OmegaWaveLaw.lean L211
#check @GSTGraphV2OmegaWaveLaw.omega_cut_happy_gate          -- GSTGraphV2OmegaWaveLaw.lean L228
#check @GSTGraphV2OmegaWaveLaw.graph_column_digit_exact       -- GSTGraphV2OmegaWaveLaw.lean L2514
#check @GSTGraphV2OmegaWaveLaw.graph_column_carry_exact       -- GSTGraphV2OmegaWaveLaw.lean L2519
#check @GSTGraphV2HandwrittenOmegaUBlock.residual_energy_u_mul_div_exact -- GSTGraphV2HandwrittenOmegaUBlock.lean L68

-- Core / Mathlib lemmas used by the proofs of S7OmegaObservedDigitLaw.lean
#check @Finset.sum_congr
#check @Finset.mem_range
#check @Nat.add_sub_cancel
#check @Nat.le_trans
#check @Nat.succ_pos
#check @Nat.pow_pos
#check @Nat.pow_le_pow_of_le
#check @Nat.add_mul_div_left
#check @Nat.mul_mod_right
#check @Nat.div_eq_of_lt
