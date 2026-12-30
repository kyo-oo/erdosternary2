# GSTGraphV2CanonicalDescentOntology.lean (245 lines) PASS | imports: GSTGraphV2DescentOntology, GSTPrefixOneSeedCore, GSTGraphV2PerfectPowerBlockProbe | set_option maxRecDepth 1000000, maxHeartbeats 10000000 | namespace same | sorry 0 native_decide 0
- theorem canonicalEnergy_cut_decomposition (s n : Nat) : canonicalEnergy s n = 1 + 3^(s+2) * canonicalTail (s+1) n [L23]
- theorem canonical_right_energy_cut_decomposition (s n : Nat) : 4^(canonicalWidth s) * canonicalEnergy s n = (1 + 3^(s+1)) + 3^(s+2) * (prefixOffset s + 4^(3^s) * canonicalTail (s+1) n) [L32]
- theorem canonical_right_low_prefix_lt_cut (s : Nat) : 1 + 3^(s+1) < 3^(s+2) [L51]
- theorem canonical_right_low_prefix_seed_one (s : Nat) (hs : 1 ≤ s) : (4 * (1 + 3^(s+1))) / 3^(s+2) = 1 [L60]
- theorem canonical_graph_childCarry_cut_zero (s n : Nat) (hs : 1 ≤ s) : (graph (canonicalEnergy s n) 0 (s+2)).seven.carry = 0 [L83]
- theorem canonical_graph_childTail_cut_exact (s n : Nat) : (graphCoupledState (canonicalEnergy s n) (canonicalWidth s) (s+2)).childTail = canonicalTail (s+1) n [L100]
- theorem canonical_graph_right_descent_cut_exact (s n : Nat) : (graph (canonicalEnergy s n) (canonicalWidth s) (s+2)).seven.descent = prefixOffset s + 4^(3^s) * canonicalTail (s+1) n [L109]
- theorem canonical_graph_parentSeed_cut_one (s n : Nat) (hs : 1 ≤ s) : (graph (canonicalEnergy s n) (canonicalWidth s) (s+2)).seven.carry = 1 [L126]
- theorem canonical_graph_parentOffset_cut_exact (s n : Nat) : (graphCoupledState (canonicalEnergy s n) (canonicalWidth s) (s+2)).parentOffset = prefixOffset s [L148]
- theorem canonical_graph_childResidue_cut_exact (s n : Nat) (hs : 1 ≤ s) : (graphCoupledState .. (s+2)).childResidue = 1 + 4 * prefixOffset s [L179]
- theorem canonical_graph_parentWord_cut_exact (s n : Nat) : (graphCoupledState .. (s+2)).parentWord (4^(canonicalWidth s)) = prefixOffset s + 4^(3^s) * canonicalTail (s+1) n [L201]
- theorem canonical_graphCoupledState_cut_packet (s n : Nat) (hs : 1 ≤ s) : let st := graphCoupledState (canonicalEnergy s n) (canonicalWidth s) (s+2); st.parentSeed = 1 ∧ st.parentOffset = prefixOffset s ∧ st.childResidue = 1 + 4 * prefixOffset s ∧ st.childCarry = 0 ∧ st.childTail = canonicalTail (s+1) n ∧ st.parentWord (4^(canonicalWidth s)) = prefixOffset s + 4^(3^s) * canonicalTail (s+1) n [L213]
Purpose: every coordinate of the transplanted controller at the production cut s+2 is identified with the canonical affine arithmetic sheet.

# GSTGraphV2DescentOntology.lean (212 lines) PASS | imports: GSTGraphV2InfiniteControllerBridge | same opts | namespace same | sorry 0 native_decide 0
- theorem graph_descent_vertical_exact (E t p : Nat) : (graph E t p).seven.descent = (graph E t p).seven.digit + 3 * (graph E t p).seven.nextDescent [L28]
- theorem graph_descent_horizontal_step_exact (E t p : Nat) : (graph E (t+1) p).seven.descent = (graph E t p).seven.carry + 4 * (graph E t p).seven.descent [L39]
- theorem graph_descent_horizontal_block_exact (E p start : Nat) : ∀ N : Nat, (graph E (start+N) p).seven.descent = carryWord E p start N + 4^N * (graph E start p).seven.descent [L67]
- theorem coupledInvariant_euclidean_decode (A : Nat) (st : CoupledState) (hA : 0 < A) (hInv : CoupledInvariant A st) : st.childCarry = (st.parentSeed + 4 * st.parentOffset) / A ∧ st.childResidue = (st.parentSeed + 4 * st.parentOffset) % A [L86]
- theorem coupledInvariant_sector_bounds (A : Nat) (st : CoupledState) (hInv : CoupledInvariant A st) : A * st.childCarry ≤ st.parentSeed + 4 * st.parentOffset ∧ st.parentSeed + 4 * st.parentOffset < A * (st.childCarry + 1) [L102]
- theorem child_happy_extreme_sector (A : Nat) (st : CoupledState) (hInv : CoupledInvariant A st) (hHappy : Happy st.childCarry (st.childTail % 3)) : ((st.childTail % 3 = 2) ∧ st.childCarry = 0 ∧ st.parentSeed + 4 * st.parentOffset < A) ∨ ((st.childTail % 3 = 2) ∧ st.childCarry = 3 ∧ 3 * A ≤ st.parentSeed + 4 * st.parentOffset ∧ st.parentSeed + 4 * st.parentOffset < 4 * A) [L119]
- theorem graphCoupledState_childTail_eq_left_descent (E N p : Nat) : (graphCoupledState E N p).childTail = (graph E 0 p).seven.descent [L148]
- theorem graphCoupledState_parentOffset_descent_exact (E N p : Nat) : (graph E N p).seven.descent = (graphCoupledState E N p).parentOffset + 4^N * (graph E 0 p).seven.descent [L157]
- theorem graphCoupledState_parentWord_eq_right_descent (E N p : Nat) : (graphCoupledState E N p).parentWord (4^N) = (graph E N p).seven.descent [L167]
- theorem graphCoupledState_childResidue_descent_exact (E N p : Nat) : (graph E (N+1) p).seven.descent = (graphCoupledState E N p).childResidue + 4^N * (graph E 1 p).seven.descent [L177]
- theorem graphCoupledState_euclidean_decode (E N p : Nat) : (graphCoupledState E N p).childCarry = (parentSeed + 4 * parentOffset) / 4^N ∧ childResidue = (parentSeed + 4 * parentOffset) % 4^N [L186]
Purpose: the descent coordinate Q(t,p) = floor(4^t E / 3^p) is the arithmetic memory: vertical, horizontal (affine x4 with carry as defect), block transport by carryWord; the coupled invariant is a Euclidean division by A = 4^N.
