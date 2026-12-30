# notes 01 — GSTGraphV2InfiniteControllerBridge.lean (221 lines, compile)
imports: GSTInfiniteGateTransport, GSTInfiniteCoupledLedger, GSTGraphV2UnifiedVerticalTelescope, GSTU2DEventTransport
set_option maxRecDepth 1000000, maxHeartbeats 10000000. namespace GSTGraphV2InfiniteControllerBridge; opens GSTGraphV2InfiniteControl, GSTGraphV2UnifiedPowerRectangle, GSTGraphV2UnifiedVerticalTelescope. no sorry.
Purpose: transplant the all-Nat coupled controller (GSTV2.CoupledState) onto one physical width-N rectangle of the canonical infinite Graph-V2 sheet (graph E N p, .seven.carry / .seven.digit, carryWord E p i N).
- def graphCoupledState (E N p : Nat) : GSTV2.CoupledState := { parentSeed := (graph E N p).seven.carry, parentOffset := carryWord E p 0 N, childResidue := carryWord E p 1 N, childCarry := (graph E 0 p).seven.carry, childTail := E / 3^p }
- private theorem coupled_state_eq_of_fields (a b : GSTV2.CoupledState) (hParentSeed, hParentOffset, hChildResidue, hChildCarry, hChildTail : field equalities) : a = b
- theorem graphCoupledState_childDigit_exact (E N p : Nat) : (graphCoupledState E N p).childTail % 3 = (graph E 0 p).seven.digit
- theorem graphCoupledState_parentDigit_exact (E N p : Nat) : ((graphCoupledState E N p).parentOffset + 4^N * ((graphCoupledState E N p).childTail % 3)) % 3 = (graph E N p).seven.digit
- theorem graphCoupledState_invariant (E N p : Nat) : GSTV2.CoupledInvariant (4^N) (graphCoupledState E N p)
- theorem graphCoupledState_step_exact (E N p : Nat) : GSTV2.coupledStep (4^N) (graphCoupledState E N p) = graphCoupledState E N (p+1)
- theorem graphCoupledOrbit_exact (E N b : Nat) : ∀ K, GSTV2.coupledOrbit (4^N) (graphCoupledState E N b) K = graphCoupledState E N (b+K)
- theorem graph_right_bad_to_seededBadTrace (E N b : Nat) (hRightBad : ∀ j, ¬ GSTU2DEventTransport.HappyCell (graph E N (b+j)).seven.carry (graph E N (b+j)).seven.digit) : GSTV2.SeededBadTrace (graphCoupledState E N b).parentSeed ((graphCoupledState E N b).parentWord (4^N))
- theorem graph_infinite_bad_control (E N b : Nat) (hChildCarryZero : (graph E 0 b).seven.carry = 0) (hRightBad : ∀ j, ¬ HappyCell (graph E N (b+j)).seven.carry (graph E N (b+j)).seven.digit) : GSTV2.InfiniteBadCoupledControl (4^N) (graphCoupledState E N b)
- theorem graph_child_happy_to_controller (E N b q : Nat) (hChild : HappyCell (graph E 0 (b+q)).seven.carry (graph E 0 (b+q)).seven.digit) : GSTV2.Happy (GSTV2.coupledOrbit (4^N) (graphCoupledState E N b) q).childCarry ((GSTV2.coupledOrbit (4^N) (graphCoupledState E N b) q).childTail % 3)
- theorem graph_child_happy_latent_transfer (E N b q : Nat) (hChildCarryZero) (hRightBad) (hChild : HappyCell at (graph E 0 (b+q))) : GSTV2.LatentGateTransfer (4^N) (graphCoupledState E N b) q  (proof = GSTV2.coupled_happy_transports_information applied to the two previous theorems)
Laws used from elsewhere: unifiedState_physicalInvariant, unifiedState_residue_lt, unifiedState_parentOffset_step_exact, graph_cell_exact, carryWord_vertical_balance, carryWord_digit_transport, graph_digit_lt_three, GSTV2.coupledOrbit_parentSeed_exact, GSTV2.coupledOrbit_parentDigit_exact, GSTV2.infinite_bad_coupled_control, GSTV2.coupled_happy_transports_information.
