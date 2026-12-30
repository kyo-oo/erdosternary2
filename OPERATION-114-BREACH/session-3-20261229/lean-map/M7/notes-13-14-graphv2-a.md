# notes 13/14 — GSTGraphV2ProductionLaws.lean (212 lines, compile), GSTGraphV2Scratch.lean (254 lines, compile)
## 13 ProductionLaws (imports GSTGraphV2Production, GSTGraphV2HandwrittenExponentialLTE; set_options 1e6/1e7; namespace GSTGraphV2ProductionLaws; opens GSTCanonicalSevenAxisBridge, GSTU2DEventTransport, GSTGraphV2Production, GSTGraphV2HandwrittenOmegaUBlock, GSTGraphV2HandwrittenExponentialCascade, GSTGraphV2HandwrittenExponentialLTE)
- theorem horizontal_digit_exact (E t p : Nat) : outDigit (cell E t p).seven.carry (cell E t p).seven.digit = (cell E (t+1) p).seven.digit   (horizontal edge = exact x4 digit edge)
- theorem vertical_carry_exact (E t p : Nat) : nextCarry (cell E t p).seven.carry (cell E t p).seven.digit = (cell E t (p+1)).seven.carry   (vertical edge = exact ternary carry edge)
- theorem navigation_nullspace_flux_exact (E t p : Nat) : 4 * ((cell E t p).absoluteEnergy % 3^p) = (cell E t p).navigationNullspace + 3^p * (cell E t p).seven.carry   (Equation I as a cell coordinate identity)
- theorem origin_frame_phased_state_exact (t n K x p : Nat) : (originFrame t n K x p).full.seven.carry = (originFrame …).phasedTail.seven.carry ∧ (digit equality)
- theorem canonical_cut_neutral_tail (s n q : Nat) (hs : 1 ≤ s) : let F := canonicalCutFrame s n q; F.uFrame.neutralTail.seven.carry = 0 ∧ …digit = 0 ∧ …space = .null
- theorem residual_gate_neutral_tail (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) : let F := residualGateFrame s k m j; F.originFrame.neutralTail.seven.carry = 0 ∧ digit = 0 ∧ space = .null   ("absolute Graph-V2 form of consuming j+1 origin trits before re-applying the finite phase")
- theorem residual_gate_left_is_phased_tail (s k m j : Nat) : let F := residualGateFrame s k m j; F.residual.block.left.seven.carry = F.originFrame.phasedTail.seven.carry ∧ digit equality
- theorem residual_right_absolute_state_exact (s k m p : Nat) : let F := residualFrame s k m p; F.block.right.{seven.carry, seven.digit, eventCode, uCharge, mixedCharge, crossingCharge, survive} = (cell 1 F.parentExponent p).{same}   (right endpoint = absolute parent perfect-power sheet)
- theorem residual_level_one_width (k m p : Nat) : (residualFrame 1 k m p).parentWidth = 3
- theorem residual_level_one_parent_exponent (k m p : Nat) : (residualFrame 1 k m p).parentExponent = 3 + 3^(k+1) * m
- theorem residual_level_one_origin_one_energy_step (k m p : Nat) (hm1 : m % 3 = 1) : (residualFrame 1 k m p).childEnergy = 4^(3^(k+1)) * (residualFrame 1 k m p).nextTailEnergy   (one natural-origin trit consumed exactly)
## 14 Scratch (imports InformationRegenerationScratch, InformationBadTraceScratch; set_options 1e6/1e7; NO namespace (root); chronological label header #0484/1132, 8 commits 2026-08-16)
Purpose: "GST Graph V2 scratch" — V2 does NOT replace the original GST ontology; keeps the seven axes and three spaces; every vertex may additionally be read through shared-information, phase-cycle, canonical-energy overlays. Semantic correction: NULL is a genuine space, no absorbing/terminal axiom; digit-two in NULL regenerates to carry two.
- inductive GSTSpaceV2S | null | altMinus | gstPlus
- def gstSpaceV2S (C : Nat) : GSTSpaceV2S := if C = 0 then .null else if C = 3 then .gstPlus else .altMinus
- structure GSTSevenAxisVertexV2S where x, xNext, carry : Nat; space : GSTSpaceV2S; digit, boundary, descent, nextDescent : Nat
- def gstSevenAxisVertexV2S (R N p : Nat) : GSTSevenAxisVertexV2S (carry := gstCarryS R p; digit := gstDigitS R p; boundary := N - p; descent := R / 3^p; nextDescent := R / 3^(p+1))
- structure GSTGraphV2OverlayS where sharedCarrier, affineQuotient, highRemainder, phase, paradoxEnergy : Nat
- def GSTParentHappyResidue12S (S r : Nat) : Prop := match r with | 0 => S % 12 = 8 ∨ S % 12 = 11 | 1 => S % 12 = 4 ∨ S % 12 = 7 | 2 => S % 12 = 0 ∨ S % 12 = 3 | _ => False
- theorem gst_parent_happy_iff_shared_residue12S (S D Z r : Nat) (hD : D < 4) (hr : r < 3) (hS : S = D + 4*Z) : (((Z + r) % 3 = 2) ∧ (D = 0 ∨ D = 3)) ↔ GSTParentHappyResidue12S S r
- theorem gst_parent_bad_iff_avoids_shared_residue12S (S D Z r : Nat) (hD : D < 4) (hr : r < 3) (hS : S = D + 4*Z) : GSTBadPairS D ((Z+r) % 3) ↔ ¬ GSTParentHappyResidue12S S r
- theorem gst_parent_bad_at_child_two_residue12S (S D Z : Nat) (hD : D < 4) (hS : S = D + 4*Z) (hbad : GSTBadPairS D ((Z+2) % 3)) : S % 12 ≠ 0 ∧ S % 12 ≠ 3
- theorem gst_phase_micro_output01S (A z H0 H1 : Nat) (hH1 : H1 = z + A*H0) : 1 + 4*H1 = (1 + 4*z) + A*(4*H0)
- theorem gst_phase_micro_output12S (A N c z H1 H2 : Nat) (hA : A = 1 + 3*N*c) (hc : c = 1 + 3*z) (hH2 : H2 = z + N*c + A*H1) : 2 + 4*H2 = (1 + 4*z + N*c) + A*(1 + 4*H1)
- theorem gst_phase_micro_output20S (A N c z H2 H0next : Nat) (hA : A = 1 + 3*N*c) (hc : c = 1 + 3*z) (hH0 : H0next = z + 1 + 2*N*c + A*H2) : 4*H0next = (2 + 4*z + 2*N*c) + A*(2 + 4*H2)
- theorem gst_phase_micro_output_energyS (E D p H : Nat) (hE : E = 1 + p*D + 3*D*H) : 4*E = 4 + p*D + 3*D*(p + 4*H)
- theorem gst_seeded_output_digit_exactS (seed H q : Nat) : gstDigitS (seed + 4*H) q = (gstAffineMulCarryS 4 seed H q + gstDigitS H q) % 3
- theorem gst_seeded_happy_iff_common_twoS (seed H q : Nat) (hseed : seed < 4) : (gstDigitS H q = 2 ∧ (gstAffineMulCarryS 4 seed H q = 0 ∨ gstAffineMulCarryS 4 seed H q = 3)) ↔ (gstDigitS H q = 2 ∧ gstDigitS (seed + 4*H) q = 2)   (seeded Happy Gate = common ternary digit two between H and seed+4H)
- theorem gst_seeded_bad_iff_no_common_twoS (seed H : Nat) (hseed : seed < 4) : GSTSeededBadTraceS seed H ↔ ∀ q, ¬ (gstDigitS H q = 2 ∧ gstDigitS (seed + 4*H) q = 2)
- def gstLocalRotateS (x : Nat × Nat) : Nat × Nat := ((x.1 + 4*x.2) / 3, (x.1 + 4*x.2) % 3)   (local re-coordinate map of one legal GST cell, not a global mirror)
- theorem gst_local_rotate_fiveS (C d : Nat) (hC : C < 4) (hd : d < 3) : gstLocalRotateS^5 (C,d) = (C,d)   (LOCAL FIVE-ROTATION LAW: fixed states (0,0) and (3,2); other ten states form two five-cycles)
