# GSTGraphV2CoupledUFlux.lean (173 lines) PASS | imports: Mathlib | set_option maxRecDepth 1000000, maxHeartbeats 10000000 | namespace same | sorry 0 native_decide 0 | deliberately does NOT import ErdosTernary2
- structure State where parentSeed : Nat; parentOffset : Nat; childCarry : Nat; childTail : Nat [L19]
- def childDigit (st : State) : Nat := st.childTail % 3 [L26]
- def parentDigit (A : Nat) (st : State) : Nat := (st.parentOffset + A * childDigit st) % 3 [L28]
- def stepWith (nextCarry : Nat → Nat → Nat) (A : Nat) (st : State) : State := { parentSeed := nextCarry st.parentSeed (parentDigit A st), parentOffset := (st.parentOffset + A * childDigit st) / 3, childCarry := nextCarry st.childCarry (childDigit st), childTail := st.childTail / 3 } [L31]
- def jumpWith (charge : Nat → Int) (nextCarry) (C d : Nat) : Int := 3 * charge (nextCarry C d) - charge C - 24 * (d : Int) [L39]
- def parentJumpWith, childJumpWith [L44, L49]
- def potentialWith (charge) (A : Nat) (st : State) : Int := charge st.parentSeed - (A : Int) * charge st.childCarry + 24 * (st.parentOffset : Int) [L54]
- private coupled_u_flux_algebra [L58]
- theorem coupled_u_flux_step_exact (charge) (nextCarry) (A : Nat) (st : State) : parentJumpWith charge nextCarry A st - (A : Int) * childJumpWith charge nextCarry st = 3 * potentialWith charge A (stepWith nextCarry A st) - potentialWith charge A st [L66]  ("Equation III")
- def orbitWith (nextCarry) (A : Nat) (initial : State) : Nat → State | 0 => initial | K+1 => stepWith nextCarry A (orbitWith .. K) [L95]
- theorem coupled_u_flux_telescope_exact (charge) (nextCarry) (A) (initial) (K : Nat) : Σ_{j<K} 3^j * (parentJumpWith .. (orbitWith .. j) - A * childJumpWith .. (orbitWith .. j)) = 3^K * potentialWith charge A (orbitWith .. K) - potentialWith charge A initial [L102]
- def gstStepCarryExact (C d : Nat) : Nat := (C + 4*d) / 3 [L128]
- def gstUChargeExact (C : Nat) : Int := if C = 0 then 5 else if C = 3 then 21 else 15 [L130]
- def gstUJumpExact (C d : Nat) : Int := jumpWith gstUChargeExact gstStepCarryExact C d [L133]
- theorem gst_u_jump_exact_table : gstUJumpExact 0 0 = 10 ∧ 0 1 = 16 ∧ 0 2 = -8 ∧ 1 0 = 0 ∧ 1 1 = 6 ∧ 1 2 = 0 ∧ 2 0 = 0 ∧ 2 1 = 6 ∧ 2 2 = 0 ∧ 3 0 = 24 ∧ 3 1 = 0 ∧ 3 2 = -6 [L136]
- theorem gst_coupled_u_flux_step_exact (A : Nat) (st : State) : GST specialization of Equation III [L151]
- theorem mixed_world_scale_exact (K : Nat) : 6^K = 2^K * 3^K [L160]
Purpose: red-seam-independent core of the coupled U-flux: Equation III (one vertical step) and its base-3 weighted telescope; exact GST charge table.

# GSTGraphV2CoupledUPhysicalBridge.lean (174 lines) PASS | imports: GSTGraphV2CoupledUFlux | same opts | namespace same | sorry 0 native_decide 0
- structure PhysicalState where core : State; childResidue : Nat [L14]
- def PhysicalInvariant (A : Nat) (st : PhysicalState) : Prop := st.core.parentSeed + 4 * st.core.parentOffset = st.childResidue + A * st.core.childCarry [L20]
- def reducedChargeWith (charge : Nat → Int) (C : Nat) : Int := charge C - 6 * (C : Int) [L25]
- theorem potential_shared_rewrite (charge) (A : Nat) (st : PhysicalState) (hInv : PhysicalInvariant A st) : potentialWith charge A st.core = reducedChargeWith charge st.core.parentSeed - (A : Int) * reducedChargeWith charge st.core.childCarry + 6 * (st.childResidue : Int) [L29]
- def base4Digit (S i : Nat) : Nat := S / 4^i % 4 [L46]
- theorem base4_prefix_value (S N : Nat) : Σ_{i<N} 4^i * base4Digit S i = S % 4^N [L49]
- def horizontalFluxWith (charge) (S i : Nat) : Int := charge (base4Digit S i) - 4 * reducedChargeWith charge (base4Digit S (i+1)) [L62]
- theorem horizontal_flux_telescope_raw (charge) (S N : Nat) : Σ_{i<N} 4^i * horizontalFluxWith charge S i = reducedChargeWith charge (base4Digit S 0) - 4^N * reducedChargeWith charge (base4Digit S N) + 6 * Σ_{i<N} 4^i * base4Digit S i [L67]
- theorem horizontal_flux_telescope (charge) (S N : Nat) : same with the last term 6 * (S % 4^N) [L86]
- theorem coupled_potential_is_horizontal_base4_flux (charge) (A N : Nat) (st : PhysicalState) (hA : A = 4^N) (hInv : PhysicalInvariant A st) (hResidue : st.childResidue < A) (hParent : st.core.parentSeed < 4) (hChild : st.core.childCarry < 4) : potentialWith charge A st.core = Σ_{i<N} 4^i * horizontalFluxWith charge (st.core.parentSeed + 4 * st.core.parentOffset) i [L109]
- theorem gst_u_potential_is_horizontal_base4_flux : GST specialization [L151]
Purpose: when A = 4^N the coupled U-potential is exactly the weighted horizontal base-4 flux of the shared information word.

# GSTGraphV2FourPowerCanonicalParentObstruction.lean (55 lines) PASS | imports: GSTGraphV2FourPowerResidueObstruction, GSTGraphV2CanonicalEscape, GSTGraphV2CanonicalPhaseWaveProbe, GSTGraphV2PerfectPowerAncestry | set_option maxRecDepth 1000000, maxHeartbeats 20000000 | namespace same | sorry 0 native_decide 0
- theorem pure_power_right_edge_no_happy_to_parent_bad (s n : Nat) (hs : 1 ≤ s) (hNo : ¬ ∃ q : Nat, 1 ≤ q ∧ HappyCell (graph 1 (3^(s+1) * n + 3^s) q).seven.carry ..digit) : ∀ j : Nat, ¬ SeedHappy 1 1 (canonicalParentTail s n) j [L23]
- theorem pure_power_right_edge_bad_forbids_origin_mod9_three_four (s n : Nat) (hs : 2 ≤ s) (hNo : same) : n % 9 ≠ 3 ∧ n % 9 ≠ 4 [L41]
Purpose: no Happy cell on the unit-energy column at exponent 3^(s+1) n + 3^s ⟹ the canonical parent tail is all-bad ⟹ origin n avoids 3, 4 mod 9.

# GSTGraphV2FourPowerForcingBridge.lean (74 lines) PASS | imports: GSTFourPowerOntologicalAdapter, GSTFourPowerDirectHappyBridge | set_option maxRecDepth 1000000, maxHeartbeats 10000000 | namespace same | sorry 0 native_decide 0
- def FourPowerGraphForcing : Prop := ∀ K : Nat, 5 ≤ K → K ≠ 7 → ∃ p : Nat, 1 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p) [L17]
- theorem direct_existence_to_graph_forcing (hDirect : FourPowerDirectExistence) : FourPowerGraphForcing [L24]
- theorem graph_forcing_to_creation_master (hGraph : FourPowerGraphForcing) : FourPowerCreationMaster [L32]
- theorem creation_master_to_graph_forcing (hMaster : FourPowerCreationMaster) : FourPowerGraphForcing [L48]
- theorem graph_forcing_iff_creation_master : FourPowerGraphForcing ↔ FourPowerCreationMaster [L61]
Purpose: the Graph-V2 forcing law (a Happy cell on every relevant power sheet) is equivalent to the creation master and implied by direct existence.
