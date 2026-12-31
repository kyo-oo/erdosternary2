import ErdosTernary2
import S3ResidueNavigationLaw
import PFDivisionFCarryGeometryLaw
import PADivisionAForcingLaw
import PYResidualFaceLaw
import PZOmegaDescentLaw

-- Operation 114, seat MX3 (wave 18): PROBES for the bad-space greatest-fixed-point law.  Seat file, not a law:
-- each probe checks ONE definitional or arithmetic step the deliverable MX3BadSpaceFixedPointLaw.lean relies on,
-- against the byte-exact harness HarnessMX3.lean (mk_harness.py).  No sorry / admit / axiom / native_decide /
-- set_option.  A failing probe is reported, never patched around.  Numerals only up to 4^8 = 65536.

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTClimbInfiniteFamily (CantorianPower)

local instance mx3probeBadPairDecidable (C d : Nat) : Decidable (GSTBadPair C d) := by
  unfold GSTBadPair
  infer_instance

def mx3probeApprox (D X N : Nat) : Prop := ∀ j, j < N → GSTBadPair (gstAffineMulCarry 4 D X j) (gstDigit X j)

local instance mx3probeApproxDecidable (D X N : Nat) : Decidable (mx3probeApprox D X N) :=
  Nat.decidableBallLT N _

-- P1: the seed zero carry is the monolith's carry (NOT `rfl`: `0 + a` does not reduce for a variable `a`).
example (X j : Nat) : gstAffineMulCarry 4 0 X j = gstCarry X j := by
  simp only [gstAffineMulCarry, gstCarry, Nat.zero_add]


-- P2: the universal equation reversed (the deliverable iterates it).
example (s k m j : Nat) : gstOmegaStep (4^(3^s)) (gstOmega s k m j) = gstOmega s k m (j+1) :=
  (gst_omega_universal_equation s k m j).symm

-- P4: the twelve cells of the transition table `(C, d) ↦ (output, next carry)`.
example : gstStepCarry 0 0 = 0 ∧ gstStepCarry 0 1 = 1 ∧ gstStepCarry 0 2 = 2 ∧
    gstStepCarry 1 0 = 0 ∧ gstStepCarry 1 1 = 1 ∧ gstStepCarry 1 2 = 3 ∧
    gstStepCarry 2 0 = 0 ∧ gstStepCarry 2 1 = 2 ∧ gstStepCarry 2 2 = 3 ∧
    gstStepCarry 3 0 = 1 ∧ gstStepCarry 3 1 = 2 ∧ gstStepCarry 3 2 = 3 := by decide

-- P5: the two gate cells of the bad-wave automaton.
example : ¬ GSTBadPair 0 2 ∧ ¬ GSTBadPair 3 2 := by decide

-- P6: the ten bad cells.
example : GSTBadPair 0 0 ∧ GSTBadPair 0 1 ∧ GSTBadPair 1 0 ∧ GSTBadPair 1 1 ∧ GSTBadPair 1 2 ∧
    GSTBadPair 2 0 ∧ GSTBadPair 2 1 ∧ GSTBadPair 2 2 ∧ GSTBadPair 3 0 ∧ GSTBadPair 3 1 := by decide

-- P7: `4^5 = 1024 = 1101221₃` (rows 0..6), carries 0..4.
example : 4^5 = 1024 ∧ [gstDigit 1024 0, gstDigit 1024 1, gstDigit 1024 2, gstDigit 1024 3, gstDigit 1024 4,
    gstDigit 1024 5, gstDigit 1024 6] = [1, 2, 2, 1, 0, 1, 1] ∧
    [gstCarry 1024 0, gstCarry 1024 1, gstCarry 1024 2, gstCarry 1024 3, gstCarry 1024 4] = [0, 1, 3, 3, 2] := by decide

-- P8: the exit level of `4^5` is 2 (row 2 is the GST+ cell `(3,2)`): in the approximation through 2, not through 3.
example : mx3probeApprox 0 (4^5) 2 ∧ ¬ mx3probeApprox 0 (4^5) 3 := by decide

-- P9: `4^6 = 4096 = 12012121₃`: row 2 is the NULL cell `(0,2)`; exit level 2.
example : mx3probeApprox 0 (4^6) 2 ∧ ¬ mx3probeApprox 0 (4^6) 3 := by decide

-- P10: `4^8`: exit level 4 (row 4 is the NULL cell `(0,2)`).
example : mx3probeApprox 0 (4^8) 4 ∧ ¬ mx3probeApprox 0 (4^8) 5 := by decide

-- P11: `4^2 = 16` and `4^3 = 64` are bad through level 12 (they never leave: the deliverable proves it).
example : mx3probeApprox 0 (4^2) 12 ∧ mx3probeApprox 0 (4^3) 12 := by decide

-- P12: after its digit two, `16` settles to the zero stream from the NULL carry: carry 4 is 0 and `16 / 3^4 = 0`.
example : gstAffineMulCarry 4 0 16 4 = 0 ∧ 16 / 3^4 = 0 := by decide

-- P13: after its digit two, `64` settles to the zero stream: carry 6 is 0 and `64 / 3^6 = 0`.
example : gstAffineMulCarry 4 0 64 6 = 0 ∧ 64 / 3^6 = 0 := by decide

-- P14: the quiet power `4^4 = 256` is quiet through row 7 (`256 < 3^6`).
example : ∀ j < 8, gstDigit (4^4) j ≠ 2 := by decide

-- P15: the twelve surviving residue classes mod 27, each with the carry it hands to row 3.
example : List.map (fun r => gstAffineMulCarry 4 0 r 3) [0, 1, 3, 4, 7, 9, 10, 12, 13, 16, 21, 22] =
    [0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 3, 3] := by decide

-- P16: the fifteen excluded residue classes mod 27.
example : ∀ r < 27, (mx3probeApprox 0 r 3 ↔ r ∈ [0, 1, 3, 4, 7, 9, 10, 12, 13, 16, 21, 22]) := by decide

-- P17: S3's classes: `18, 19, 20` carry a NULL gate at row 2; `23` at row 0; `24` at row 1.
example : (gstCarry 18 2, gstDigit 18 2, gstCarry 19 2, gstDigit 19 2, gstCarry 20 2, gstDigit 20 2) =
    (0, 2, 0, 2, 0, 2) ∧ (gstCarry 23 0, gstDigit 23 0) = (0, 2) ∧ (gstCarry 24 1, gstDigit 24 1) = (0, 2) := by
  decide

-- P18: S3's digit-2-with-carry classes `21, 22`: row 2 is `(1,2)`, row 3 is entered with carry 3 (GST+).
example : (gstCarry 21 2, gstDigit 21 2, gstCarry 21 3) = (1, 2, 3) ∧ (gstCarry 22 2, gstDigit 22 2, gstCarry 22 3) =
    (1, 2, 3) := by decide

-- P19: the cells of `21 = 210₃` and `22 = 211₃` at rows 0 and 1 are quiet cells.
example : [gstDigit 21 0, gstDigit 21 1, gstDigit 22 0, gstDigit 22 1] = [0, 1, 1, 1] ∧
    [gstCarry 21 0, gstCarry 21 1, gstCarry 22 0, gstCarry 22 1] = [0, 0, 0, 1] := by decide

-- P20: `3^j` divides 27 for `j ≤ 3` and the residue mod 27 fixes the first three cells.
example (X : Nat) : gstAffineMulCarry 4 0 X 3 = 4 * (X % 27) / 27 := by
  simp only [gstAffineMulCarry, show (3 : Nat) ^ 3 = 27 from by decide, Nat.zero_add]

-- P21: the depth-three carry of the residue classes `21` and `22` is the GST+ carry, by PF's entry law.
example : carry4 21 3 = 3 ∧ carry4 22 3 = 3 := by decide

-- P22: the repository's `GSTResidualBoundary` at `k = 1` for `r = 1, 2` and the closed-origin refutation shape.
example (s : Nat) : ¬ GSTOriginClosed s 1 1 ∧ ¬ GSTOriginClosed s 1 2 := by
  constructor <;> intro h <;> simp only [GSTOriginClosed, GSTLargePrefixClosed] at h <;> omega

theorem mx3probe_digit_zero (X : Nat) : gstDigit X 0 = X % 3 := by simp only [gstDigit, Nat.pow_zero, Nat.div_one]

-- P23: `gstDigit (d + 3 * X') 0 = d` and `(d + 3 * X') / 3 = X'` for the three digits.
example (X' : Nat) : gstDigit (0 + 3 * X') 0 = 0 ∧ gstDigit (1 + 3 * X') 0 = 1 ∧ gstDigit (2 + 3 * X') 0 = 2 ∧
    (0 + 3 * X') / 3 = X' ∧ (1 + 3 * X') / 3 = X' ∧ (2 + 3 * X') / 3 = X' := by
  rw [mx3probe_digit_zero, mx3probe_digit_zero, mx3probe_digit_zero]
  refine ⟨?_, ?_, ?_, by omega, by omega, by omega⟩
  · rw [Nat.add_mul_mod_self_left]
  · rw [Nat.add_mul_mod_self_left]
  · rw [Nat.add_mul_mod_self_left]

-- P24: the digit shift `gstDigit X (j+1) = gstDigit (X / 3) j` on numerals (`16 = 121₃`).
example : gstDigit 16 2 = gstDigit (16 / 3) 1 ∧ gstDigit 16 2 = 1 := by decide

-- P25: the gate polynomial of a state is nonzero iff its parent cell is a bad pair (the monolith's iff, both ways).
example (w : GSTOmegaState) (h : w.parentDigit = 2 ∧ (w.parentCarry = 0 ∨ w.parentCarry = 3)) :
    GSTOmegaGatePolynomial w = 0 := (gst_omega_gate_polynomial_zero_iff w).2 h

def mx3probe_origin_state : GSTOmegaState :=
  { paradoxEnergy := 0, descent := 0, childCarry := 0, childDigit := 0, affineCarry := 0, parentCarry := 0, parentDigit := 0, bridgeResidue := 0, cascadeDepth := 0 }

-- P26: the gate polynomial is nonzero on a bad cell (row 0 of the stepped origin state) and zero on a gate cell.
example : GSTOmegaGatePolynomial (gstOmegaStep 0 mx3probe_origin_state) ≠ 0 := by decide

example : GSTOmegaGatePolynomial { mx3probe_origin_state with parentDigit := 2, parentCarry := 1 } ≠ 0 := by decide

example : GSTOmegaGatePolynomial { mx3probe_origin_state with parentDigit := 2, parentCarry := 0 } = 0 :=
  (gst_omega_gate_polynomial_zero_iff _).2 ⟨rfl, Or.inl rfl⟩

-- P27: the PA forcing statements in the harness shape (statement-level identity, both directions of PZ's law).
example (s k m : Nat) (hs : 1 ≤ s) (hC : CantorianPower (3^s * (1 + 3^k * m))) : GSTOmegaInfiniteBadTrace s k m :=
  op114_pa_cantorian_omega_bad s k m hs hC

-- P28: `CantorianPower 1 ∧ CantorianPower 4` (PA), so the stream bad space contains `4^1` and `4^4`.
example (K : Nat) (hC : CantorianPower K) : GSTCompleteBadTrace (4^K) :=
  op114_pa_complete_bad_of_quiet _ (op114_pa_cantorian_power_quiet K hC)

-- P29: `4^1` and `4^4` are bad through level 12 from the NULL carry.
example : mx3probeApprox 0 (4^1) 12 ∧ mx3probeApprox 0 (4^4) 12 := by decide

-- P30: the bad prefixes of length 1..4 from the NULL carry counted over `R < 3^N`: 2, 5, 12, 30 (kernel-checked).
example : (List.filter (fun r => decide (mx3probeApprox 0 r 1)) (List.range 3)).length = 2 ∧
    (List.filter (fun r => decide (mx3probeApprox 0 r 2)) (List.range 9)).length = 5 ∧
    (List.filter (fun r => decide (mx3probeApprox 0 r 3)) (List.range 27)).length = 12 ∧
    (List.filter (fun r => decide (mx3probeApprox 0 r 4)) (List.range 81)).length = 30 := by decide

#print axioms mx3probe_digit_zero
