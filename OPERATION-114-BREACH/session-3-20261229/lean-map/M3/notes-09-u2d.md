# M3 notes 09 — GSTTactic, GSTU2D* (7), GSTV2InfiniteCore (all PASS)

## GSTTactic.lean (160) PASS  imports: Mathlib. (root namespace; a Lean library "GSTTactic" per CI report)
- nat_lt_four_cases (n) (hn : n < 4) : n = 0 ∨ 1 ∨ 2 ∨ 3 ; nat_lt_three_cases (d) (hd : d < 3) ; nat_succ_lt_or_eq (n m) (hn : n < m) : n+1 < m ∨ n+1 = m
- nat_lt_four_imp_eq_two (n) (hn) (hne0) (hne1) (hne3) : n = 2 ; nat_lt_four_imp_one_or_two (n) (hn) (hne0) (hne3) : n = 1 ∨ n = 2
- gst_three_ne_zero : (3 : Nat) ≠ 0 ; carry3_at_bridge_contradicts (R N) (hC1_3 : (4*(R % 3^N))/3^N = 3) (h_bridge : ... = 0) : False
- def is_gst_positive (R p) : Prop := (4 * (R % 3^p)) / 3^p % 3 = 0 ; def is_alt_negative (R p) : Prop := (4 * (R % 3^p)) / 3^p % 3 ≠ 0 ; def is_null_space (R p) : Prop := (4 * (R % 3^p)) / 3^p = 0
- bridge_is_null_space (R N) (h_bridge) : is_null_space R N ; gst_or_alt (R p) : is_gst_positive R p ∨ is_alt_negative R p ; null_imp_gst_positive (R p) (h_null) : is_gst_positive R p
- witness_is_gst_positive (R p) (hd2 : R / 3^p % 3 = 2) (hc0 : ... % 3 = 0) : is_gst_positive R p ; cascade_is_alt_negative (R p) (hd2) (hc_ne0) : is_alt_negative R p
- nat_lt_of_add_one_le (n m) (h : n + 1 ≤ m) : n < m ; nat_lt_succ_of_le' (n m) (h : n ≤ m) : n < m + 1
- elab "gst_omega" (tactic) ; syntax gst_carry_cases / gst_digit_cases / gst_carry_eq_cases / gst_origin_residue_cases (macros) ; elab "gst_end" (tactic)

## GSTV2InfiniteCore.lean (89) PASS  imports: Mathlib   namespace GSTV2
- inductive Space | null | altMinus | gstPlus
- def digit (N k) := N / 3^k % 3 ; def cellMass (carry d) := carry + 4*d ; def cellOutput (carry d) := cellMass carry d % 3 ; def cellNextCarry (carry d) := cellMass carry d / 3
- cell_mass_conservation (carry d) : cellMass carry d = cellOutput carry d + 3 * cellNextCarry carry d
- def omegaTransfer (t N k) := 3^(t+1+k) * digit N k ; def omegaPast (t N K) := ∑_{k<K} omegaTransfer t N k ; def omegaFuture (t N K) := 3^(t+1+K) * (N / 3^K)
- digit_prefix_value (N K) : ∑_{k<K} 3^k * digit N k = N % 3^K
- omega_past_closed (t N K) : omegaPast t N K = 3^(t+1) * (N % 3^K)
- omega_past_future_conservation (t N K) : omegaPast t N K + omegaFuture t N K = 3^(t+1) * N
- omega_past_step (t N K) : omegaPast t N (K+1) = omegaPast t N K + omegaTransfer t N K

## GSTU2DEventTransport.lean (140) PASS  imports: GSTU2DAtomicBridge   namespace GSTU2DEventTransport
- def HappyCell (C d) : Prop := d = 2 ∧ (C = 0 ∨ C = 3)
- def eventCarryPotential (C) : Int := if C = 0 then 3 else if C = 1 then 1 else 0
- def eventDensity (C d) : Int := twoI (outDigit C d) - twoI d + eventCarryPotential C - 3 * eventCarryPotential (nextCarry C d) + surviveI C d
- eventDensity_physical_table (12 values: Happy cells 3 and 2; others ≤ 0, floor -8)
- eventDensity_ge_neg_eight (C d) (hC : C < 4) (hd : d < 3) : -8 ≤ eventDensity C d
- eventDensity_big2_nonnegative (C) (hC : C < 4) : 0 ≤ eventDensity C 2
- happyCell_positive_and_preserves_big2 (C d) (h : HappyCell C d) : 2 ≤ eventDensity C d ∧ outDigit C d = 2
- def reverseEventCode (C d) : Nat → Int (reverse base-4 accumulation of eventDensity)
- reverseEventCode_ge_eight_of_leading_happy (C d) (hfirst : HappyCell (C 0) (d 0)) : ∀ N, 2 ≤ N → (C t < 4) → (d t < 3) → (outDigit (C t) (d t) = d (t+1)) → 8 ≤ reverseEventCode C d N
- reverseEventCode_positive_one (C d) (hfirst) : 0 < reverseEventCode C d 1

## GSTU2DAtomicBridge.lean (168) PASS  imports: GSTGraphV2CoupledUPhysicalBridge, GST2DMixedEmergence
- gst_u_charge_as_carry_potential (C) (hC : C < 4) : gstUChargeExact C = 8 * C - carryPotential C
- gst_coupled_potential_as_mixed_boundary (A) (st : PhysicalState) (hInv : PhysicalInvariant A st) (hParent : st.core.parentSeed < 4) (hChild : st.core.childCarry < 4) : potentialWith gstUChargeExact A st.core = A * carryPotential st.core.childCarry - carryPotential st.core.parentSeed + 8 * (childResidue - parentOffset)
- weighted_mixed_row_emergence (w : Nat → Int) (C Cnext d) (N) (hcell) : Σ w t * mixedDensity = Σ w t * (infoPotential (d (t+1)) - infoPotential (d t)) + 7 * (Σ w t * carryPotential (C t) - 3 Σ w t * carryPotential (Cnext t)) + 56 Σ w t * surviveI
- weighted_mixed_rectangle_emergence (w) (C d) (N K) (hcell) : Σ_p 3^p Σ_t w t * mixedDensity = digit terms + 7 * (Σ w t carryPotential (C t 0) - 3^K Σ w t carryPotential (C t K)) + 56 * survive terms
- weighted_info_boundary_exact (f : Nat → Int) (N) : Σ_{t<N+1} 4^t * (f (t+1) - f t) = 4^N * f (N+1) - f 0 - 3 * Σ_{t<N} 4^t * f (t+1)
- infoPotential_nonpositive (d) (hd : d < 3) : infoPotential d ≤ 0

## GSTU2DCanonicalPhaseDensity.lean (289) PASS  imports: GSTGraphV2InfiniteControl
- def phaseDigitPotential (d) : Int := d - 1 ; def phaseCarryPotential (C) : Int := if C = 0 then 2 else if C = 1 then 1 else 0
- def phaseDensity (C d) : Int := phaseDigitPotential (outDigit C d) - phaseDigitPotential d + phaseCarryPotential C - 3 * phaseCarryPotential (nextCarry C d) + surviveI C d
- phaseDensity_physical_table (Happy cells +2, bad cells ≤ 0, floor -4)
- happy_iff_phaseDensity_positive (C d) (hC : C < 4) (hd : d < 3) : HappyCell C d ↔ 0 < phaseDensity C d
- phaseDensity_ge_neg_four (C d) (hC) (hd) : -4 ≤ phaseDensity C d ; phaseDensity_nonpositive_of_not_happy (C d) (hC) (hd) (hbad) : phaseDensity C d ≤ 0
- def weightedPhaseColumnPrefix (C d) : Nat → Int (base-3 weighted column prefix)
- weightedPhaseColumnPrefix_ge_floor (C d) (K) (hC) (hd) : -2 * (3^K - 1) ≤ weightedPhaseColumnPrefix C d K
- weightedPhaseColumnPrefix_positive_of_top_happy (C d) (q) (hC) (hd) (hHappy : HappyCell (C q) (d q)) : 0 < weightedPhaseColumnPrefix C d (q+1)
- horizontal_phase_digit_telescope (d) (N) ; vertical_phase_carry_telescope (C) (K) ; phaseColumn_exact (C d dNext) (K) (hcell) ; phaseRectangle_exact (C d) (N K) (hcell)

## GSTU2DExactCrossingCharge.lean (305) PASS  imports: GSTU2DEventTransport
- def digitPotential (d) : Int := if d = 0 then 19 else if d = 1 then 56 else 21 ; def carryPotentialX (C) : Int := if C = 1 then -19 else if C = 2 then -56 else 0
- def crossDensity (C d) : Int := digitPotential (outDigit C d) - 4 * digitPotential d + carryPotentialX C - 3 * carryPotentialX (nextCarry C d) + 84 * surviveI C d
- crossDensity_physical_table (Happy cells 105; floor -111) ; crossDensity_ge_neg111 (C d) (hC) (hd) : -111 ≤ crossDensity C d
- crossDensity_happy_exact (C d) (h : HappyCell C d) : crossDensity C d = 105 ; crossDensity_nonpositive_of_not_happy (C d) (hC) (hd) (hbad) : crossDensity C d ≤ 0
- def reverseCrossCode (C d) ; def reverseCarryCode (C) ; def reverseSurviveCode (C d)  (reverse base-4 accumulations)
- reverseCrossCode_exact (C Cnext d) (N) (hout) (hnext) : telescope identity
- reverseCrossCode_ge_105_of_leading_happy (C d) (hfirst) : ∀ N ≥ 1, 105 ≤ reverseCrossCode C d N
- reverseCrossCode_ge_exponential_of_leading_happy (C d) (hfirst) : ∀ N ≥ 1, 17 * 4^N + 37 ≤ reverseCrossCode C d N
- ternaryWeightedDiff_telescope (g) (K) ; reverseCrossRectangle_exact (C d) (N K) (hcell)
- happy_iff_crossDensity_positive (C d) (hC) (hd) : HappyCell C d ↔ 0 < crossDensity C d

## GSTU2DSharpCrossingBlock.lean (290) PASS  imports: GSTU2DExactCrossingCharge   [NOTE: declares namespace GSTU2DExactCrossingCharge, same as the imported file]
- def sharpTerminalPotential (d) : Int := if d = 0 then 176 else if d = 1 then 185 else 149
- sharpTerminalPotential_step (C d) (hC) (hd) : sharpTerminalPotential (outDigit C d) ≤ 4 * sharpTerminalPotential d + 5 * crossDensity C d
- reverseCrossCode_ge_sharp_of_leading_happy (C d) (hfirst) : ∀ N ≥ 1 (physical hyps), 94 * 4^N + sharpTerminalPotential (d N) ≤ 5 * reverseCrossCode C d N
- reverseCrossCode_ge_global_floor (C d) (N) (hC) (hd) : 37 - 37 * 4^N ≤ reverseCrossCode C d N
- sharpTerminalPotential_ge_149 (d) : 149 ≤ sharpTerminalPotential d
- reverseCrossCode_ge_sharp149_of_leading_happy (C d) (hfirst) (N) (hN) (hC) (hd) (hout) : 94 * 4^N + 149 ≤ 5 * reverseCrossCode C d N
- def weightedCrossPrefix (C d) (N) : Nat → Int
- weightedCrossPrefix_ge_global_floor (C d) (N) (K) (hC) (hd) : (37 - 37 * 4^N) * (3^K - 1) ≤ 2 * weightedCrossPrefix C d N K
- weightedCrossPrefix_positive_of_top_leading_happy (C d) (N q) (hN : 1 ≤ N) (hC) (hd) (hout) (hHappy : HappyCell (C 0 q) (d 0 q)) : 0 < weightedCrossPrefix C d N (q+1)

## GSTU2DPureDivergence83.lean (371) PASS  imports: GSTGraphV2InfiniteControl
- def digitPotential83 (d) : Int := if d = 0 then 15 else if d = 1 then -48 else -132 ; def carryPotential83 (C) : Int := if C = 0 then 0 else if C = 1 then 140 else if C = 2 then 252 else 420
- def density83 (C d) : Int := digitPotential83 (outDigit C d) - 8 * digitPotential83 d + carryPotential83 C - 3 * carryPotential83 (nextCarry C d)
- density83_physical_table (Happy cells 168 and 84; floor -105) ; happy_iff_density83_positive (C d) (hC) (hd) : HappyCell C d ↔ 0 < density83 C d
- density83_ge_neg105 (C d) (hC) (hd) ; density83_nonpositive_of_not_happy (C d) (hC) (hd) (hbad)
- def reverseDensity83 (C d) ; def reverseCarry83 (C)   (reverse base-8 accumulations)
- reverseDensity83_ge_floor (C d) (N) (hC) (hd) : -15 * (8^N - 1) ≤ reverseDensity83 C d N
- reverseDensity83_ge_of_leading_happy (C d) (hHappy) : ∀ N ≥ 1 (physical hyps), 69 * 8^(N-1) + 15 ≤ reverseDensity83 C d N
- reverseDensity83_exact (C Cnext d) (N) (hout) (hnext) ; ternaryWeightedDiff83 (g) (K) ; density83_rectangle_exact (C d) (N K) (hcell)
- def weightedRectanglePrefix83 (C d) (N) ; weightedRectanglePrefix83_ge_floor ; weightedRectanglePrefix83_positive_of_top_leading_happy (C d) (N q) (hN) (hC) (hd) (hHappy) : 0 < weightedRectanglePrefix83 C d N (q+1)
- graph_density83_rectangle_exact (E N K) : the rectangle identity on the production graph

## GSTU2DCanonicalShiftedTerminalProbe.lean (89) PASS  imports: GSTU2DPureDivergence83
- graph_density83_rectangle_shifted_exact (E start N K) : rectangle identity on the window start..start+K-1
- reverseCarry83_zero_of_neutral (C) (N) (h : ∀ t < N, C t = 0) : reverseCarry83 C N = 0
- graph_density83_rectangle_shifted_terminal_exact (E start N K) (hTop : ∀ t < N, (graph E t (start+K)).seven.carry = 0) : rectangle loses its upper boundary

## GSTU2DAtomicSmoke.lean (9) PASS  imports: GSTU2DAtomicBridge, GSTU2DSharpCrossingBlock — only #check lines (smoke test)
