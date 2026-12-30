# notes 03/04 — GSTGraphV2NonEuclideanLaws.lean (156 lines, compile), GSTGraphV2NonlocalCascade.lean (81 lines, compile)
## 03 NonEuclideanLaws  (imports GSTGraphV2NonEuclidean; set_options 1e6/1e7; namespace GSTGraphV2NonEuclideanLaws; opens GSTCanonicalSevenAxisBridge, GSTGraphV2InfiniteControl, GSTGraphV2NonEuclidean)
Purpose: laws of the seven-axis ambient graph: x -> x' forward edges, strict z' descent, n -> n' = n/3, space regeneration (NULL BIG2 -> ALT-, GST+ BIG2 stays GST+), and faithful embedding of the physical sheet (y = sheet carry, z = sheet digit, y' = sheet space; HappyCell <-> WitnessAt).
- theorem xPrime_exact (R N p : Nat) : (axes R N p).xPrime = (axes R N (p+1)).x   (rfl)
- theorem forward_edge_exact (R N p : Nat) : ForwardEdge (axes R N p) (axes R N (p+1))   (rfl)
- theorem boundary_strict (R N p : Nat) (hp : p < N) : (axes R N (p+1)).zPrime < (axes R N p).zPrime
- theorem nAxis_forward_exact (R N p : Nat) : (axes R N p).nAxis.2 = (axes R N p).nAxis.1 / 3
- theorem nAxis_glues_exact (R N p : Nat) : (axes R N p).nAxis.2 = (axes R N (p+1)).nAxis.1
- theorem null_big2_regenerates_alt (R N p : Nat) (hnull : (axes R N p).yPrime = .null) (hbig2 : (axes R N p).z = 2) : (axes R N (p+1)).y = 2 ∧ (axes R N (p+1)).yPrime = .altMinus
- theorem gstPlus_big2_propagates (R N p : Nat) (hplus : (axes R N p).yPrime = .gstPlus) (hbig2 : (axes R N p).z = 2) : (axes R N (p+1)).y = 3 ∧ (axes R N (p+1)).yPrime = .gstPlus
- theorem physical_projection_y_exact (E N t p : Nat) : (physicalProjection E N t p).y = (GSTGraphV2InfiniteControl.graph E t p).seven.carry   (rfl)
- theorem physical_projection_z_exact (E N t p : Nat) : (physicalProjection E N t p).z = (GSTGraphV2InfiniteControl.graph E t p).seven.digit   (rfl)
- theorem physical_projection_space_exact (E N t p : Nat) : (physicalProjection E N t p).yPrime = match (graph E t p).seven.space with | .null => .null | .altMinus => .altMinus | .gstPlus => .gstPlus
- theorem physical_happy_iff_ambient_witness (E N t p : Nat) : GSTU2DEventTransport.HappyCell (graph E t p).seven.carry (graph E t p).seven.digit ↔ WitnessAt (physicalProjection E N t p)
- 4 #print axioms (boundary_strict, nAxis_forward_exact, null_big2_regenerates_alt, physical_happy_iff_ambient_witness)
## 04 NonlocalCascade (imports GSTGraphV2InfiniteControl; set_options 1e6/1e7; namespace GSTGraphV2NonlocalCascade; opens GSTCanonicalSevenAxisBridge, GST2DMixedEmergence, GSTU2DEventTransport, GSTGraphV2InfiniteControl)
Purpose: exact ontological output of one horizontal x4 wave: a physical Happy cell either stays Happy in the next column, or its digit-two is retained as an ALT-minus latent packet whose next vertical carry is exactly three (no claim on the next digit).
- theorem graph_happy_lifts_or_latent (E t p : Nat) (hHappy : HappyCell (graph E t p).seven.carry (graph E t p).seven.digit) : HappyCell (graph E (t+1) p).seven.carry (graph E (t+1) p).seven.digit ∨ ((graph E (t+1) p).seven.digit = 2 ∧ ((graph E (t+1) p).seven.carry = 1 ∨ (graph E (t+1) p).seven.carry = 2) ∧ (graph E (t+1) (p+1)).seven.carry = 3)
- theorem four_power_happy_lifts_or_latent (K p : Nat) (hHappy : HappyCell (graph 1 K p).seven.carry (graph 1 K p).seven.digit) : (same disjunction with graph 1 (K+1))   := graph_happy_lifts_or_latent 1 K p  ("the exact induction packet for the transition from 4^K to 4^(K+1)")
- #print axioms on both.
