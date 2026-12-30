-- Operation 114, seat PF — HARNESS HEADER (Lean core only; NOT a deliverable).
-- The repository modules need Mathlib and cannot be built in this sandbox.  This header copies the
-- repository DEFINITIONS verbatim (under their namespaces) and postulates the ingredient THEOREMS as
-- axioms with their exact statements; the law body (body.lean) is then appended verbatim.  The harness
-- checks the composition proofs, not the ingredients.  Line numbers: operation-114/reports/PF.md.
-- Every ingredient below is reachable from `import ErdosTernary2` alone (transitive imports checked
-- with grep: GSTFinalPurePowerResidueTransplant -> GSTGraphV2InfiniteControl -> GSTCanonicalSevenAxisBridge;
-- GSTPrefixOneOntologicalEscape -> GSTFourPowerDirectFailedRelocationState).

-- ===== verbatim definitions =====
namespace GSTCanonicalSevenAxisBridge
def digit3 (R p : Nat) : Nat := R / 3^p % 3                                     -- GSTCanonicalSevenAxisBridge.lean L22
def carry4 (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p                           -- L25
end GSTCanonicalSevenAxisBridge

namespace GST2DMixedEmergence
def outDigit (C d : Nat) : Nat := (C + 4*d) % 3                                  -- GST2DMixedEmergence.lean L20
def nextCarry (C d : Nat) : Nat := (C + 4*d) / 3                                 -- L23
end GST2DMixedEmergence

namespace GSTU2DEventTransport
def HappyCell (C d : Nat) : Prop := d = 2 ∧ (C = 0 ∨ C = 3)                      -- GSTU2DEventTransport.lean L11
end GSTU2DEventTransport

def gstDigitS (R p : Nat) : Nat := R / 3^p % 3                                   -- ErdosTernary2.lean L8993
def gstCarryS (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p                         -- L8991
def gstStepCarryS (C d : Nat) : Nat := (C + 4*d) / 3                             -- L8995
def gstAffineMulCarryS (A z T p : Nat) : Nat := (z + A * (T % 3^p)) / 3^p        -- L8997
def gstCellMassV2S (C d : Nat) : Nat := C + 4*d                                   -- L13005
def gstCellOutputV2S (C d : Nat) : Nat := (C + 4*d) % 3                           -- L13007
def gstCellNextCarryV2S (C d : Nat) : Nat := (C + 4*d) / 3                        -- L13009
def gstWideCarryS (B R p : Nat) : Nat := (B * (R % 3^p)) / 3^p                    -- L12896
def gstWideDigitS (R p : Nat) : Nat := R / 3^p % 3                                -- L12899

namespace GSTFourPowerDirectResidue
def digit3 (R p : Nat) : Nat := R / 3^p % 3                                       -- GSTFourPowerDirectResidue.lean L9
end GSTFourPowerDirectResidue

namespace GSTFourPowerDirectAdditionCarry
def directCarry4 (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p                       -- GSTFourPowerDirectAdditionCarry.lean L11
def binaryCarry (R p : Nat) : Nat := directCarry4 R p - GSTFourPowerDirectResidue.digit3 R (p-1)           -- L16 (digit3 = GSTFourPowerDirectResidue.digit3)
end GSTFourPowerDirectAdditionCarry

namespace GSTFourPowerDirectExistence
def CommonTwo (K : Nat) : Prop :=
  ∃ p : Nat, 1 ≤ p ∧
    GSTFourPowerDirectResidue.digit3 (4^K) p = 2 ∧
    GSTFourPowerDirectResidue.digit3 (4^(K+1)) p = 2                             -- GSTFourPowerDirectExistence.lean L19
end GSTFourPowerDirectExistence

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
open GST2DMixedEmergence (outDigit nextCarry)

-- ===== ingredient theorems as stand-ins (exact statements) =====
namespace GSTCanonicalSevenAxisBridge
axiom carry4_forward_exact (R p : Nat) :
    carry4 R (p+1) = nextCarry (carry4 R p) (digit3 R p)                          -- L52
axiom digit3_mul_four_exact (R p : Nat) :
    digit3 (4 * R) p = outDigit (carry4 R p) (digit3 R p)                         -- L67
end GSTCanonicalSevenAxisBridge

namespace GSTFourPowerDirectAdditionCarry
theorem digit3_lt_three (R p : Nat) : GSTFourPowerDirectResidue.digit3 R p < 3 := by   -- L20
  unfold GSTFourPowerDirectResidue.digit3
  exact Nat.mod_lt _ (by decide)
theorem directCarry4_lt_four (R p : Nat) : directCarry4 R p < 4 := by                 -- L25
  unfold directCarry4
  have hM : 0 < 3^p := Nat.pow_pos (by decide)
  have hr : R % 3^p < 3^p := Nat.mod_lt _ hM
  exact (Nat.div_lt_iff_lt_mul hM).2 (by omega)
end GSTFourPowerDirectAdditionCarry

axiom gst_cell_mass_conservationV2S (C d : Nat) :
    gstCellMassV2S C d = gstCellOutputV2S C d + 3 * gstCellNextCarryV2S C d     -- L13012
axiom gst_cell_survive_iff_massV2S (C d : Nat) (hC : C < 4) (hd : d < 3) :
    (d = 2 ∧ gstCellOutputV2S C d = 2) ↔ (gstCellMassV2S C d = 8 ∨ gstCellMassV2S C d = 11)   -- L13020
axiom gst_cell_create_iff_massV2S (C d : Nat) (hC : C < 4) (hd : d < 3) :
    (d ≠ 2 ∧ gstCellOutputV2S C d = 2) ↔ (gstCellMassV2S C d = 2 ∨ gstCellMassV2S C d = 5)    -- L13031
axiom gst_cell_destroy_iff_massV2S (C d : Nat) (hC : C < 4) (hd : d < 3) :
    (d = 2 ∧ gstCellOutputV2S C d ≠ 2) ↔ (gstCellMassV2S C d = 9 ∨ gstCellMassV2S C d = 10)   -- L13042
axiom gst_carryS_lt_four_allS (R p : Nat) : gstCarryS R p < 4                      -- L14671
axiom gst_two_two_forces_happy_gateS (D X p : Nat) (hC : gstAffineMulCarryS 4 D X p < 4)
    (hd0 : gstDigitS X p = 2) (hd1 : gstDigitS X (p+1) = 2) :
    (gstDigitS X p = 2 ∧ (gstAffineMulCarryS 4 D X p = 0 ∨ gstAffineMulCarryS 4 D X p = 3)) ∨
    (gstDigitS X (p+1) = 2 ∧ (gstAffineMulCarryS 4 D X (p+1) = 0 ∨ gstAffineMulCarryS 4 D X (p+1) = 3))   -- L9220
axiom gst_seed_zero_affine_carry_eq_physicalS (T p : Nat) :
    gstAffineMulCarryS 4 0 T p = gstCarryS T p                                    -- L15183
axiom gst_power_four_strip_conservationS (N R p : Nat) :
    4^(N+1) * gstWideDigitS R p + gstWideCarryS (4^(N+1)) R p =
      gstWideDigitS (4^(N+1) * R) p + 3 * gstWideCarryS (4^(N+1)) R (p+1)       -- L12978
axiom gst_seeded_shared_information_equationS (A B C C' z T q : Nat)
    (hcommute : B + A*(C + 4*T) = C' + 4*(z + A*T)) :
    gstAffineMulCarryS A B (C + 4*T) q + A * gstAffineMulCarryS 4 C T q =
      gstAffineMulCarryS 4 C' (z + A*T) q + 4 * gstAffineMulCarryS A z T q     -- L13500

namespace GSTFourPowerDirectAdditionCarry
axiom binaryCarry_lt_two (R p : Nat) (hp : 1 ≤ p) : binaryCarry R p < 2               -- L69
end GSTFourPowerDirectAdditionCarry

namespace GSTFourPowerDirectFailedRelocationState
axiom failed_relocation_forces_post_witness_state (K p : Nat) (hp : 1 ≤ p)
    (hSource : GSTFourPowerDirectResidue.digit3 (4^K) p = 2)
    (hTarget : GSTFourPowerDirectResidue.digit3 (4^(K+1)) p = 2)
    (hNoNext : ¬ GSTFourPowerDirectExistence.CommonTwo (K+1)) :
    GSTFourPowerDirectAdditionCarry.binaryCarry (4^(K+1)) (p+1) = 1 ∧
      GSTFourPowerDirectAdditionCarry.directCarry4 (4^(K+1)) (p+1) = 3 ∧
      GSTFourPowerDirectResidue.digit3 (4^(K+1)) (p+1) ≠ 2                         -- L25
axiom failed_relocation_forces_equal_non_two_row (K p : Nat) (hp : 1 ≤ p)
    (hSource : GSTFourPowerDirectResidue.digit3 (4^K) p = 2)
    (hTarget : GSTFourPowerDirectResidue.digit3 (4^(K+1)) p = 2)
    (hNoNext : ¬ GSTFourPowerDirectExistence.CommonTwo (K+1)) :
    GSTFourPowerDirectAdditionCarry.directCarry4 (4^(K+1)) (p+1) = 3 ∧
      GSTFourPowerDirectResidue.digit3 (4^(K+1)) (p+1) = GSTFourPowerDirectResidue.digit3 (4^(K+2)) (p+1) ∧
      GSTFourPowerDirectResidue.digit3 (4^(K+1)) (p+1) < 2                         -- L59
axiom carry_three_non_two_state_next_carry (R q : Nat) (hq : 1 ≤ q)
    (hprev : GSTFourPowerDirectResidue.digit3 R (q-1) = 2)
    (hbit : GSTFourPowerDirectAdditionCarry.binaryCarry R q = 1)
    (hcur : GSTFourPowerDirectResidue.digit3 R q < 2) :
    GSTFourPowerDirectAdditionCarry.directCarry4 R (q+1) = GSTFourPowerDirectResidue.digit3 R q + 1 ∧
      (GSTFourPowerDirectAdditionCarry.directCarry4 R (q+1) = 1 ∨ GSTFourPowerDirectAdditionCarry.directCarry4 R (q+1) = 2)   -- L142
end GSTFourPowerDirectFailedRelocationState
