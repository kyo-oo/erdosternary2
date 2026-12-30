# notes 12 — GSTGraphV2Production.lean (355 lines, compile) — definitions only (0 theorems)
imports: GSTGraphV2HandwrittenAnchoredCocycle, GSTU2DCanonicalPhaseDensity, GSTU2DPureDivergence83. set_options 1e6/1e7. namespace GSTGraphV2Production; opens GSTCanonicalSevenAxisBridge, GST2DMixedEmergence, GSTU2DEventTransport, GSTGraphV2CoupledUFlux, GSTGraphV2CoupledUPhysicalBridge, GSTGraphV2InfiniteControl, GSTGraphV2UnifiedPowerRectangle, GSTGraphV2HandwrittenOmegaUBlock, GSTGraphV2HandwrittenExponentialCascade, GSTGraphV2HandwrittenAnchoredCocycle, GSTGraphV2PerfectPowerBlock, GSTU2DCanonicalPhaseDensity, GSTU2DPureDivergence83.
Purpose: "production object" — the ONE graph object all later production mathematics must use; no closing theorem, no surrogate graph. Assembles all green coordinates of the all-depth arithmetic graph GSTGraphV2InfiniteControl.graph E t p into one explicit production state (seven axes, event/U/mixed/crossing/SURVIVE observables, exact local U jump, Equation-I navigation/nullspace residue, canonical phase density, 8x3 density, horizontal-x4 and vertical-ternary edges, finite rectangle state, natural-origin prefix/suffix/phase coordinates, neutral & re-phased U tail, generalized residual (s,k,m) frame, residual gate row s+k+1+j, canonical production-cut frame p = s+2+q).
- structure Cell where sourceEnergy, horizontal, vertical, absoluteEnergy : Nat; seven : GSTCanonicalSevenAxisBridge.Vertex; eventCode : Nat; uCharge, uJump, mixedCharge, crossingCharge, survive : Int; navigationNullspace : Nat; phaseDensity, density83 : Int
- def cell (E t p : Nat) : Cell  (R := 4^t * E; uJump := gstUJumpExact carry digit; navigationNullspace := GSTGraphV2HandwrittenExponentialCascade.navigationNullspace R p; phaseDensity; density83)
- abbrev Sheet := Nat → Nat → Cell
- def graph (E : Nat) : Sheet := fun t p => cell E t p
- inductive Direction | horizontalX4 | verticalTernary
- structure Edge where direction : Direction; source : Cell; target : Cell
- def horizontalEdge (E t p : Nat) : Edge (cell E t p -> cell E (t+1) p);  def verticalEdge (E t p : Nat) : Edge (cell E t p -> cell E t (p+1))
- structure Lattice where sourceEnergy : Nat; vertex : Nat → Nat → Cell; horizontal : Nat → Nat → Edge; vertical : Nat → Nat → Edge
- def lattice (E : Nat) : Lattice
- structure Neighborhood where center, horizontalNext, verticalNext : Cell;  def neighborhood (E t p : Nat) : Neighborhood
- structure Rectangle where sourceEnergy, width, vertical : Nat; left, right : Cell; carryWord : Nat; physical : GSTGraphV2CoupledUPhysicalBridge.PhysicalState; uPotential : Int
- def rectangle (E N p : Nat) : Rectangle  (carryWord := carryWord E p 0 N; physical := unifiedState E N p; uPotential := graphUPotential E 0 N p)
- structure OriginCoordinates where level, origin, depth, originPrefixValue, originSuffixValue, phaseShift, tailExponent, tailEnergy : Nat;  def originCoordinates (t n K : Nat)
- structure OriginFrame where coordinates : OriginCoordinates; horizontalOffset, vertical, fullEnergy : Nat; full, neutralTail, phasedTail : Cell;  def originFrame (t n K x p : Nat) (fullEnergy := 4^(3^t * n))
- def canonicalEnergy (s n : Nat) : Nat := GSTGraphV2PerfectPowerBlock.canonicalEnergy s n;  def canonicalWidth (s : Nat) : Nat := GSTGraphV2PerfectPowerBlock.canonicalWidth s
- def canonicalGraph (s n : Nat) : Sheet := graph (canonicalEnergy s n);  def canonicalLattice (s n : Nat) : Lattice;  def canonicalRectangle (s n p : Nat) : Rectangle
- def residualEnergy (s k m : Nat) : Nat := GSTGraphV2HandwrittenOmegaUBlock.residualEnergy s k m;  def residualGraph; def residualLattice; def residualRectangle (s k m p : Nat) (width := residualWidth s)
- structure ResidualFrame where s, k, origin, vertical, childExponent, parentExponent, childEnergy, parentWidth, originTrit, originTail, nextTailEnergy : Nat; block : Rectangle;  def residualFrame (s k m p : Nat) (nextTailEnergy := 4^(3^(s+k+1) * originTail m))
- def residualGateRow (s k j : Nat) : Nat := s + k + 1 + j   ("Absolute Graph V2 row corresponding to relative child Navigation depth j in the generalized residual child Q_(s+k)(m)")
- structure ResidualGateFrame where s, k, origin, gateDepth, row : Nat; residual : ResidualFrame; originFrame : OriginFrame;  def residualGateFrame (s k m j : Nat) (originFrame (s+k) m (j+1) 0 p) — "data only; does not assert that a gate exists"
- def canonicalCutRow (s q : Nat) : Nat := s + 2 + q
- structure CanonicalCutFrame where s, origin, gateDepth, row, energy, width : Nat; block : Rectangle; uFrame : OriginFrame;  def canonicalCutFrame (s n q : Nat) (uFrame := originFrame (s+1) n (q+1) 0 p)
- 29 #check lines.
