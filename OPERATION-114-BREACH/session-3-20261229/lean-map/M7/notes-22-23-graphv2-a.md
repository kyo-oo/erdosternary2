# notes 22/23 — GSTGraphV2UnifiedPowerRectangle.lean (245), GSTGraphV2UnifiedVerticalTelescope.lean (150) — both compile
## 22 UnifiedPowerRectangle (imports GSTGraphV2InfiniteControl, GSTGraphV2CoupledUPhysicalBridge; set_options 1e6/1e7; namespace GSTGraphV2UnifiedPowerRectangle; opens GST2DMixedEmergence, GSTU2DEventTransport, GSTGraphV2CoupledUFlux, GSTGraphV2CoupledUPhysicalBridge, GSTGraphV2InfiniteControl)
Purpose: "Old-Sol coupled state = one finite rectangle of the main infinite GST graph"; no new graph; carryWord reads a finite horizontal observation in the reverse-base-four orientation used by Old Sol's Equation-III physical bridge.
- def carryWord (E p start : Nat) : Nat → Nat | 0 => 0 | N+1 => 4 * carryWord E p start N + (graph E (start+N) p).seven.carry
- theorem carryWord_lt_pow_four (E p start : Nat) : ∀ N : Nat, carryWord E p start N < 4^N
- theorem carryWord_head_split (E p start : Nat) : ∀ N : Nat, carryWord E p start (N+1) = 4^N * (graph E start p).seven.carry + carryWord E p (start+1) N
- theorem carryWord_tail_split (E p N : Nat) : carryWord E p 0 (N+1) = (graph E N p).seven.carry + 4 * carryWord E p 0 N
- theorem carryWord_digit_transport (E p start : Nat) : ∀ N : Nat, (carryWord E p start N + 4^N * (graph E start p).seven.digit) % 3 = (graph E (start+N) p).seven.digit   (macro horizontal digit transport)
- def unifiedState (E N p : Nat) : PhysicalState := { core := { parentSeed := (graph E N p).seven.carry, parentOffset := carryWord E p 0 N, childCarry := (graph E 0 p).seven.carry, childTail := E / 3^p }, childResidue := carryWord E p 1 N }
- theorem unifiedState_physicalInvariant (E N p : Nat) : PhysicalInvariant (4^N) (unifiedState E N p)
- theorem unifiedState_residue_lt (E N p : Nat) : (unifiedState E N p).childResidue < 4^N
- theorem unifiedState_parentCarry_lt_four (E N p : Nat) : (unifiedState E N p).core.parentSeed < 4
- theorem unifiedState_childCarry_lt_four (E N p : Nat) : (unifiedState E N p).core.childCarry < 4
- theorem unifiedState_childDigit_exact (E N p : Nat) : childDigit (unifiedState E N p).core = (graph E 0 p).seven.digit
- theorem unifiedState_parentDigit_exact (E N p : Nat) : parentDigit (4^N) (unifiedState E N p).core = (graph E N p).seven.digit
- theorem unifiedState_childJump_exact (E N p : Nat) : childJumpWith gstUChargeExact gstStepCarryExact (unifiedState E N p).core = gstUJumpExact (graph E 0 p).seven.carry (graph E 0 p).seven.digit
- theorem unifiedState_parentJump_exact (E N p : Nat) : parentJumpWith gstUChargeExact gstStepCarryExact (4^N) (unifiedState E N p).core = gstUJumpExact (graph E N p).seven.carry (graph E N p).seven.digit
- theorem unified_equationIII_graph_exact (E N p : Nat) : gstUJumpExact (graph E N p) - (4^N : Int) * gstUJumpExact (graph E 0 p) = 3 * potentialWith gstUChargeExact (4^N) (stepWith gstStepCarryExact (4^N) (unifiedState E N p).core) - potentialWith gstUChargeExact (4^N) (unifiedState E N p).core   (UNIFIED EQUATION III on the main GST graph)
- theorem unified_u_potential_is_graph_horizontal_flux (E N p : Nat) : potentialWith gstUChargeExact (4^N) (unifiedState E N p).core = Finset.sum (Finset.range N) (fun i => ((4^i : Nat) : Int) * horizontalFluxWith gstUChargeExact ((unifiedState E N p).core.parentSeed + 4 * (unifiedState E N p).core.parentOffset) i)
## 23 UnifiedVerticalTelescope (imports GSTGraphV2UnifiedPowerRectangle; set_options 1e6/1e7; namespace GSTGraphV2UnifiedVerticalTelescope; opens GST2DMixedEmergence, GSTGraphV2CoupledUFlux, GSTGraphV2UnifiedPowerRectangle, GSTGraphV2InfiniteControl)
- private theorem state_eq_of_fields (a b : State) (hParentSeed, hParentOffset, hChildCarry, hChildTail) : a = b
- theorem carryWord_vertical_balance (E p start : Nat) : ∀ N : Nat, carryWord E p start N + 4^N * (graph E start p).seven.digit = (graph E (start+N) p).seven.digit + 3 * carryWord E (p+1) start N   (exact macro x4/base3 balance of one horizontal carry word)
- theorem unifiedState_parentOffset_step_exact (E N p : Nat) : ((unifiedState E N p).core.parentOffset + 4^N * childDigit (unifiedState E N p).core) / 3 = (unifiedState E N (p+1)).core.parentOffset
- theorem unifiedState_core_step_exact (E N p : Nat) : stepWith gstStepCarryExact (4^N) (unifiedState E N p).core = (unifiedState E N (p+1)).core   (a vertical Equation-III step = the next rectangle state)
- theorem unified_equationIII_graph_closed (E N p : Nat) : gstUJumpExact (graph E N p) - (4^N : Int) * gstUJumpExact (graph E 0 p) = 3 * potentialWith gstUChargeExact (4^N) (unifiedState E N (p+1)).core - potentialWith gstUChargeExact (4^N) (unifiedState E N p).core   (Equation III with its derivative closed entirely inside the existing graph)
- theorem unified_equationIII_vertical_telescope (E N p K : Nat) : Σ_{j<K} 3^j * (gstUJumpExact (graph E N (p+j)) - 4^N * gstUJumpExact (graph E 0 (p+j))) = 3^K * potentialWith … (unifiedState E N (p+K)).core - potentialWith … (unifiedState E N p).core
BATCH (a) COMPLETE: 23 files read in full (6,964 lines).
