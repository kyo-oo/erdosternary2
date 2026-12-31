import ErdosTernary2
import S1NavigationParadox
import S2MirrorLaw
import PBDivisionBTransformationLaw
import PGDivisionGNavigationLaw
import PHDivisionHDeterminantLaw
import PADivisionAForcingLaw

-- Operation 114, seat MX1 (wave 17): PROBES for the Paradox-Mirror Omega-infinity law.  Seat file, not a law:
-- each probe checks ONE definitional or arithmetic step the deliverable MX1ParadoxMirrorOmegaLaw.lean relies on,
-- against the byte-exact harness HarnessMX1.lean (mk_harness.py).  No sorry / admit / axiom / native_decide /
-- set_option.  A failing probe is reported, never patched around.

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
open GSTClimbInfiniteFamily (CantorianPower)

-- P1: the orbit's Paradox energy IS the child Navigation state's energy (definitional).
example (s k m j : Nat) :
    (gstOmega s k m j).paradoxEnergy = gstInfiniteParadoxEnergy (s+k) (gstNavigationConstant (s+k) m) j := rfl

-- P2: the orbit's child digit is the child Navigation state's digit (definitional).
example (s k m j : Nat) :
    (gstOmega s k m j).childDigit = gstDigit (gstNavigationConstant (s+k) m) j := rfl

-- P3: the orbit's parent digit is a ternary digit (the monolith's bound applies through the unfolding).
example (s k m j : Nat) : (gstOmega s k m j).parentDigit < 3 := gstDigit_lt_three _ _

-- P4: the Omega step keeps the Paradox energy (definitional).
example (A : Nat) (w : GSTOmegaState) : (gstOmegaStep A w).paradoxEnergy = w.paradoxEnergy := rfl

-- P5: the orbit's parent carry is < 4 (rows >= 1 through the parent projection, row 0 by computation).
example (s k m j : Nat) (hs : 1 ≤ s) (hj : 1 ≤ k + j) : (gstOmega s k m j).parentCarry < 4 := by
  rw [← (gst_omega_parent_projection s k m j hs).2]
  exact gstCarry_lt_four _ _ hj

-- P6: output digit two at digit two <-> carry 0 or 3, inside the 12-cell lattice.
example (C : Nat) (hC : C < 4) : gstOutputDigit C 2 = 2 ↔ C = 0 ∨ C = 3 := by
  unfold gstOutputDigit
  omega

-- P7: membership in the repository's bad set IS the gate-polynomial inequality (definitional, no unfolding).
example (s k m : Nat) (hBad : GSTOmegaInfiniteBadTrace s k m) (j : Nat) :
    GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0 := hBad j

example (s k m : Nat) (h : ∀ j, GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0) :
    GSTOmegaInfiniteBadTrace s k m := h

-- P8: the forward edge is injective and surjective on the 12 cells (core omega).
example (C d C' d' : Nat) (hC : C < 4) (hd : d < 3) (hC' : C' < 4) (hd' : d' < 3)
    (h1 : gstStepCarry C d = gstStepCarry C' d') (h2 : gstOutputDigit C d = gstOutputDigit C' d') :
    C = C' ∧ d = d' := by
  unfold gstStepCarry at h1
  unfold gstOutputDigit at h2
  omega

example (e C' : Nat) (he : e < 3) (hC' : C' < 4) :
    (gstOutputDigit ((3 * C' + e) % 4) ((3 * C' + e) / 4) = e ∧
      gstStepCarry ((3 * C' + e) % 4) ((3 * C' + e) / 4) = C') := by
  unfold gstStepCarry gstOutputDigit
  omega

-- P9: the signed mirror cell reads the edge backwards: its output digit is the original digit.
example (C d : Nat) (hd : d < 3) :
    gstOutputDigit ((3 - C % 3) % 3) ((C + 4 * d) % 3) = d := by
  unfold gstOutputDigit
  omega

-- P10: energy conservation along the orbit through the universal equation.
example (s k m j : Nat) :
    (gstOmega s k m (j+1)).paradoxEnergy = (gstOmega s k m j).paradoxEnergy := by
  rw [gst_omega_universal_equation s k m j]
  rfl

-- P11: digit3 / carry4 (seven-axis bridge) and gstDigitS / gstCarryS (monolith) are the same functions.
example (R p : Nat) : digit3 R p = gstDigitS R p := rfl
example (R p : Nat) : carry4 R p = gstCarryS R p := rfl

-- P12: the physical cell of the exit row has digit two and carry < 4.
example (R p E : Nat) (hf : digit3 R (p+2) = 2) :
    gstOmegaEventOfState (pbCell E R (p+2)) = GSTOmegaEvent.survive ↔ carry4 R (p+2) = 0 ∨ carry4 R (p+2) = 3 := by
  rw [gst_omega_event_survive_iff_raw, pbCell_parentDigit, pbCell_output]
  unfold gstOutputDigit
  have h1 : gstDigitS R (p+2) = 2 := hf
  have h2 : gstCarryS R (p+2) < 4 := gst_carryS_lt_four_allS _ _
  have h3 : carry4 R (p+2) = gstCarryS R (p+2) := rfl
  rw [h3]
  omega

-- P13: signatures of the ingredients the deliverable composes (names only, never invented).
#check @gst_omega_active_mirror_fixed_iff_survive
#check @gst_omega_active_nonfixed_iff_create_or_destroy
#check @gst_omega_gate_polynomial_zero_iff
#check @gst_omega_gate_zero_closes_parent
#check @gst_paradox_transfer_exact
#check @op114_s1_paradox_past_navigation_power_residueS
#check @pg_energy_transport
#check @pg_signed_mirror_return_iff
#check @pbMirrorCell_event
#check @pbMirrorCell_involutive
#check @op114_ph_exit_det
#check @op114_pf_first_two_carry
#check @op114_pa_navigation_quiet_of_cantorian
#check @op114_pa_cantorian_omega_bad
#check @gst_nat_lt_three_pow_succ
#check @gstDigit_eq_zero_above_nat_ceiling
