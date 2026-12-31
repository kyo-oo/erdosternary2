import ErdosTernary2
import GSTFourPowerDirectResidue
import GSTFourPowerThirdWave
import S4OdometerCutLaw
import PCDivisionCAmplificationLaw
import PDDivisionDDecimationLaw
import S3ResidueNavigationLaw
import S7OmegaObservedDigitLaw

-- Operation 114, seat MX4 (wave 18): PROBES for the spectral counting law.  Seat file, not a law: each probe
-- checks ONE definitional or arithmetic step the deliverable MX4SpectralCountingLaw.lean relies on, against
-- the byte-exact harness HarnessMX4.lean (mk_harness.py).  Repository mathematics only.  No sorry / admit /
-- axiom / native_decide / set_option.  A failing probe is reported, never patched around.

open GSTFourPowerThirdWave GSTFourPowerDirectResidue GSTFourPowerDirectExistence

/-- Decidability of the repository's gate and band through their definitions (core Lean's instance search does
not look through a plain `def`; the law file reads the gate through `mx4GateB`, which is this unfolding). -/
instance mx4_probe_decBand (K p : Nat) : Decidable (prefixBand K p) := by
  unfold prefixBand
  exact inferInstance

instance mx4_probe_decRow (K p : Nat) : Decidable (thirdWaveRow K p) := by
  unfold thirdWaveRow
  exact inferInstance

-- P1: the monolith's digit copy, the direct-residue copy and the seven-axis copies ARE the GST digit / carry
-- (definitional; the Third Wave's gate unfolds through them).
theorem mx4_probe_1  (R p : Nat) : gstDigitS R p = gstDigit R p := rfl
theorem mx4_probe_1a  (R p : Nat) : digit3 R p = gstDigit R p := rfl
theorem mx4_probe_1b  (R p : Nat) : GSTCanonicalSevenAxisBridge.digit3 R p = gstDigit R p := rfl
theorem mx4_probe_1c  (R p : Nat) : GSTCanonicalSevenAxisBridge.carry4 R p = gstCarry R p := rfl

-- P2: the carry recurrence has the form the lift law uses (rows `p + 1` from row `p`, `p >= 1`).
theorem mx4_probe_2  (R : Nat) (hp : 1 ≤ 7) : gstCarry R (7 + 1) = gstStepCarry (gstCarry R 7) (gstDigit R 7) :=
  gstCarry_forward_exact R 7 hp

-- P3: THE BAND IS THE CARRY SET {0, 3} on closed numerals: every row 1..8 of 4^K, K <= 40.
theorem mx4_probe_3  :
    (List.range 41).all (fun K =>
      (List.range 8).all (fun p =>
        decide (prefixBand K (p + 1)) =
          (decide (gstCarry (4 ^ K) (p + 1) = 0) || decide (gstCarry (4 ^ K) (p + 1) = 3)))) = true := by
  decide

-- P4: row 0 of every power carries the digit 1 (so no gate at row 0).
theorem mx4_probe_4  (K : Nat) : gstDigit (4 ^ K) 0 = 1 := by
  unfold gstDigit
  rw [Nat.pow_zero, Nat.div_one, pow4_mod3_one]

-- P5: the trie period (the direct-residue law): `4 ^ (3^r * u)` is `1` below the cut `3^(r+1)`.
theorem mx4_probe_5  (u : Nat) : 4 ^ (3 ^ 2 * u) % 3 ^ (2 + 1) = 1 := pow4_scaled_mod_next 2 u

-- P6: the rows of the power are periodic in the exponent: rows <= 3 depend on the class mod 3^3 (closed numerals).
theorem mx4_probe_6  :
    (List.range 20).all (fun K =>
      (List.range 3).all (fun t =>
        (List.range 3).all (fun p =>
          decide (thirdWaveRow (K + 3 ^ 3 * (t + 1)) (p + 1)) = decide (thirdWaveRow K (p + 1))))) = true := by
  decide

-- P7: THE DODGING CLASSES OF LEVELS 0 AND 1, read from the repository gate alone.
theorem mx4_probe_7  : (List.range 3).filter (fun a => !decide (thirdWaveRow a 1)) = [0, 1, 2] := by decide
theorem mx4_probe_7a  :
    (List.range 9).filter (fun a => !(decide (thirdWaveRow a 1) || decide (thirdWaveRow a 2))) =
      [0, 1, 2, 3, 4, 7, 8] := by decide

-- P8: THE LIFT LAW AT LEVEL 1 (closed numerals): each dodging class keeps 3 lifts, except the classes whose carry
-- entering row 3 is 0 or 3 (classes 0, 1, 7), which keep 2.
theorem mx4_probe_8  :
    ((List.range 9).filter (fun a => !(decide (thirdWaveRow a 1) || decide (thirdWaveRow a 2)))).map
      (fun a => ((List.range 3).filter (fun t =>
        !(decide (thirdWaveRow (a + 9 * t) 1) || decide (thirdWaveRow (a + 9 * t) 2) ||
          decide (thirdWaveRow (a + 9 * t) 3)))).length) = [2, 2, 3, 3, 3, 2, 3] := by decide
theorem mx4_probe_8a  :
    ((List.range 9).filter (fun a => !(decide (thirdWaveRow a 1) || decide (thirdWaveRow a 2)))).map
      (fun a => gstCarry (4 ^ a) 3) = [0, 0, 2, 1, 1, 3, 1] := by decide

-- P9: the odometer (S4) has the form the lift law uses: the digit at row `p + 1` of `4 ^ (m + a * 3^p)`.
theorem mx4_probe_9  (p m a : Nat) (ha : a < 3) : gstDigitS (4 ^ (m + a * 3 ^ p)) (p + 1) = (gstDigitS (4 ^ m) (p + 1) + a) % 3 :=
  op114_s4_odometer_law p m a ha
theorem mx4_probe_9a  (R p : Nat) : GSTCanonicalSevenAxisBridge.digit3 R p = gstDigitS R p := op114_s4_digit3_eq_gstDigitS R p

-- P10: the count matrix M of the digit-two branches (rows = carry 0,1,2,3 entering a row): a branch survives
-- the Happy Gate except at carry 0 or 3, and the next carry is `(C + 4 e) / 3`.
theorem mx4_probe_10  :
    (List.range 4).all (fun C =>
      (List.range 4).all (fun C' =>
        decide (((List.range 3).filter (fun e =>
          !(decide (e = 2) && (decide (C = 0) || decide (C = 3))) && decide (gstStepCarry C e = C'))).length =
            (([[1, 1, 0, 0], [1, 1, 0, 1], [1, 0, 1, 1], [0, 1, 1, 0]] : List (List Nat))[C]!)[C']!))) = true := by
  decide

-- P11: the Navigation-state survivors of PD number `2^(s+1)` and lie below `3^(s+1)`; the quiet classes of PC
-- have the amplification count `2^n` (the statements the comparison laws read).
theorem mx4_probe_11  (s : Nat) : (op114_pd_surv s).length = 2 ^ (s + 1) := op114_pd_surv_length s
theorem mx4_probe_11a  (s a : Nat) (ha : op114_pc_survivingS s a) (n : Nat) :
    ((List.range (3 ^ n)).filter (fun β => op114_pc_quietB (s + n + 1) (a + 3 ^ s * β))).length = 2 ^ n :=
  op114_pc_amplification_countS a s ha n

-- P12: the quiet classes dodge the gate at level 1 (closed numerals): a class with no digit two in rows 0..2
-- has no gate in rows 1..2.
theorem mx4_probe_12  :
    (List.range 9).all (fun a =>
      decide (op114_pc_quietB 3 a) → !decide (thirdWaveRow a 1) && !decide (thirdWaveRow a 2)) = true := by
  decide

-- P13: the S7 cut-row gate and the S3 residue law instantiate as the law file reads them.
theorem mx4_probe_13  (c : Nat) (hc : c % 3 = 2) :
    GSTU2DEventTransport.HappyCell
      (GSTCanonicalSevenAxisBridge.carry4 (4 ^ (3 ^ (3 + 0 + 0) * (c / 3 ^ 0))) (GSTGraphV2Production.residualGateRow 3 0 0))
      (GSTCanonicalSevenAxisBridge.digit3 (4 ^ (3 ^ (3 + 0 + 0) * (c / 3 ^ 0))) (GSTGraphV2Production.residualGateRow 3 0 0)) :=
  op114_s7_gate_row_happy 3 0 c 0 (by decide) (by rw [Nat.pow_zero, Nat.div_one]; exact hc)
theorem mx4_probe_13a  : gstDigit (gstNavigationConstant 2 9) 3 = 2 := (op114_s3_residue_navigation_law 2 (by decide : 2 ≤ 2)).1.2.2.1

-- P14: THE EXCEPTION SET among `0..7` (closed numerals): exactly `0, 1, 2, 3, 4, 7` have no gate in rows 1..21,
-- and `8..13` have their first gate at rows 4, 7, 10, 10, 10, 14.
theorem mx4_probe_14a :
    (List.range 8).filter (fun K => !(List.range 20).any (fun p => decide (thirdWaveRow K (p + 1)))) =
      [0, 1, 2, 3, 4, 7] := by decide
theorem mx4_probe_14b : (List.range 6).map (fun K =>
    ((List.range 20).filter (fun p => decide (thirdWaveRow (8 + K) (p + 1)))).head?) =
    [some 3, some 6, some 9, some 9, some 9, some 13] := by decide

-- P15: the Third Wave's two bridges have the forms the exception-set statement reads.
theorem mx4_probe_15  (K : Nat) : thirdWave K ↔ GSTFourPowerDirectExistence.CommonTwo K := thirdWave_iff_commonTwo K
theorem mx4_probe_15a  : FourPowerDirectExistence ↔ ∀ K, 5 ≤ K → K ≠ 7 → thirdWave K :=
  fourPowerDirectExistence_iff_thirdWave

#print axioms mx4_probe_decBand
#print axioms mx4_probe_decRow
#print axioms mx4_probe_1
#print axioms mx4_probe_1a
#print axioms mx4_probe_1b
#print axioms mx4_probe_1c
#print axioms mx4_probe_2
#print axioms mx4_probe_3
#print axioms mx4_probe_4
#print axioms mx4_probe_5
#print axioms mx4_probe_6
#print axioms mx4_probe_7
#print axioms mx4_probe_7a
#print axioms mx4_probe_8
#print axioms mx4_probe_8a
#print axioms mx4_probe_9
#print axioms mx4_probe_9a
#print axioms mx4_probe_10
#print axioms mx4_probe_11
#print axioms mx4_probe_11a
#print axioms mx4_probe_12
#print axioms mx4_probe_13
#print axioms mx4_probe_13a
#print axioms mx4_probe_15
#print axioms mx4_probe_15a
