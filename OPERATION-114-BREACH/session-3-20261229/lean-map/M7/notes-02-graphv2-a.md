# notes 02 — GSTGraphV2NonEuclidean.lean (173 lines, compile) — definitions only, 0 theorems
imports: GSTGraphV2InfiniteControl, GSTGraphV2HandwrittenExponentialCascade. set_option maxRecDepth 1000000, maxHeartbeats 10000000. namespace GSTGraphV2NonEuclidean; opens GSTCanonicalSevenAxisBridge, GSTGraphV2InfiniteControl.
Purpose: declares the ambient object as NOT a Euclidean 2-d lattice: primitive state = the seven non-dimensional axes (x, x', y, y', z, z', n -> n') and exactly three spaces NULL / ALT- / GST+; the x4/base3 sheet is only a realization/projection (horizontal x4 phase and ternary depth are external chart parameters).
- inductive Space | null | altMinus | gstPlus  (deriving Repr, DecidableEq)
- def spaceOfCarry (C : Nat) : Space := if C = 0 then .null else if C = 3 then .gstPlus else .altMinus
- structure SevenAxes where x : Nat; xPrime : Nat; y : Nat; yPrime : Space; z : Nat; zPrime : Nat; nAxis : Nat × Nat  (nAxis = (n,n') one transformation axis)
- structure Overlay where sharedCarrier : Nat; affineQuotient : Nat; highRemainder : Nat; phase : Nat; paradoxEnergy : Nat
- structure Vertex where axes : SevenAxes; overlay : Overlay
- def axes (R N p : Nat) : SevenAxes := { x := p, xPrime := p + 1, y := carry4 R p, yPrime := spaceOfCarry (carry4 R p), z := digit3 R p, zPrime := N - p, nAxis := (R / 3^p, R / 3^(p+1)) }
- structure Graph where energy : Nat; horizon : Nat; overlayAt : Nat → Overlay
- def vertex (G : Graph) (p : Nat) : Vertex := { axes := axes G.energy G.horizon p, overlay := G.overlayAt p }
- def ForwardEdge (u v : SevenAxes) : Prop := v.x = u.xPrime
- def WitnessAt (a : SevenAxes) : Prop := a.z = 2 ∧ (a.yPrime = .null ∨ a.yPrime = .gstPlus)   ("a GST witness is digit two realized in one of the two good spaces")
- def bareGraph (R N : Nat) : Graph := { energy := R, horizon := N, overlayAt := fun _ => { sharedCarrier := 0, affineQuotient := 0, highRemainder := 0, phase := 0, paradoxEnergy := R } }
- def physicalProjection (E N t p : Nat) : SevenAxes := axes (4^t * E) N p   (t = external x4 chart parameter)
- structure PhysicalProjection where sourceEnergy : Nat; x4Phase : Nat; ternaryDepth : Nat; horizon : Nat; ambient : SevenAxes; sheetCell : GSTGraphV2InfiniteControl.InfiniteCell
- def projectPhysicalCell (E N t p : Nat) : PhysicalProjection := { ..., ambient := physicalProjection E N t p, sheetCell := GSTGraphV2InfiniteControl.graph E t p }
- structure ForwardPath where energy : Nat; horizon : Nat; start : Nat; length : Nat; node : Nat → SevenAxes
- def forwardPath (R N start L : Nat) : ForwardPath := { ..., node := fun i => axes R N (start + i) }
- 14 #check commands at the end.
