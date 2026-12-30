-- Operation 114, seat PF (Division F — unified equations and carry geometry): GST-only CARRY-GEOMETRY LAWS.
-- Repository mathematics only: ErdosTernary2.lean (the monolith, which attaches the ker07-snapshot
-- strip laws) and the root files it imports transitively — GSTCanonicalSevenAxisBridge (digit3, carry4,
-- carry4_forward_exact, digit3_mul_four_exact), GST2DMixedEmergence (the ×4 carry automaton
-- outDigit/nextCarry), GSTU2DEventTransport (HappyCell), GSTFourPowerDirectAdditionCarry,
-- GSTFourPowerDirectResidue, GSTFourPowerDirectExistence (CommonTwo) and
-- GSTFourPowerDirectFailedRelocationState.  Every theorem below is a composition of repository
-- theorems (ingredient line numbers in operation-114/reports/PF.md).  Tactics: exact, intro, rw,
-- refine, induction, rcases, simp only (core rewriting lemmas), omega, decide on closed numerals.
-- No sorry / admit / axiom / native_decide / set_option.
-- The composition proofs were checked at 0 errors in core Lean 4.33.0-rc2 with the harness
-- operation-114/wave-13/PF/harness/PFDivisionFCarryGeometryLaw.harness.lean (verbatim definitions +
-- the ingredient statements as stand-ins); this file itself needs the repository's Mathlib build (CI lane).
import ErdosTernary2

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
open GST2DMixedEmergence (outDigit nextCarry)

