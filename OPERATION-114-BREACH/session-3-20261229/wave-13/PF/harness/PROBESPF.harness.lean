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
/-! ## 0. Definitional bridges (all `rfl`: the repository's carry/digit vocabularies coincide) -/

/-- `GSTCanonicalSevenAxisBridge.digit3` (L22) and the monolith's `gstDigitS` (L8993) are the same function. -/
theorem op114_pf_digit3_eq_gstDigitS (R p : Nat) : digit3 R p = gstDigitS R p := rfl

/-- `GSTCanonicalSevenAxisBridge.carry4` (L25) and the monolith's `gstCarryS` (L8991) coincide. -/
theorem op114_pf_carry4_eq_gstCarryS (R p : Nat) : carry4 R p = gstCarryS R p := rfl

/-- `carry4` coincides with the direct-arithmetic carry `directCarry4`
(GSTFourPowerDirectAdditionCarry.lean L11). -/
theorem op114_pf_carry4_eq_directCarry4 (R p : Nat) :
    carry4 R p = GSTFourPowerDirectAdditionCarry.directCarry4 R p := rfl

/-- `digit3` coincides with the direct-residue digit (GSTFourPowerDirectResidue.lean L9). -/
theorem op114_pf_digit3_eq_direct (R p : Nat) :
    digit3 R p = GSTFourPowerDirectResidue.digit3 R p := rfl

/-- SNAPSHOT → ROOT.  The snapshot's `gstWideCarryS 4` (ErdosTernary2.lean L12896, attached from
StripConservationScratch.lean) IS `carry4`, and `gstWideDigitS` (L12899) IS `digit3`. -/
theorem op114_pf_carry4_eq_wide (R p : Nat) : carry4 R p = gstWideCarryS 4 R p := rfl
theorem op114_pf_digit3_eq_wide (R p : Nat) : digit3 R p = gstWideDigitS R p := rfl

/-- The ×4 carry automaton (`outDigit`, `nextCarry`; GST2DMixedEmergence.lean L20, L23) IS the
Graph-V2 cell law (`gstCellOutputV2S`, `gstCellNextCarryV2S`; ErdosTernary2.lean L13007, L13009). -/
theorem op114_pf_outDigit_eq (C d : Nat) : outDigit C d = gstCellOutputV2S C d := rfl
theorem op114_pf_nextCarry_eq (C d : Nat) : nextCarry C d = gstCellNextCarryV2S C d := rfl
theorem op114_pf_nextCarry_eq_step (C d : Nat) : nextCarry C d = gstStepCarryS C d := rfl

/-- The carry entering row zero is zero for every number. -/
theorem op114_pf_carry4_zero (R : Nat) : carry4 R 0 = 0 := by
  unfold carry4
  rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.zero_div]

theorem op114_pf_carry4_lt_four (R p : Nat) : carry4 R p < 4 :=
  GSTFourPowerDirectAdditionCarry.directCarry4_lt_four R p

theorem op114_pf_digit3_lt_three (R p : Nat) : digit3 R p < 3 :=
  GSTFourPowerDirectAdditionCarry.digit3_lt_three R p

/-! ## 1. The unified cell equation and the mass law in root names -/

/-- **THE UNIFIED CELL EQUATION, vertical arm** (the ×4 carry automaton, GSTCanonicalSevenAxisBridge
L52): the carry of the next row is the next carry of the current cell. -/
theorem op114_pf_cell_vertical (R p : Nat) :
    carry4 R (p+1) = (carry4 R p + 4 * digit3 R p) / 3 :=
  GSTCanonicalSevenAxisBridge.carry4_forward_exact R p

/-- **THE UNIFIED CELL EQUATION, horizontal arm** (GSTCanonicalSevenAxisBridge L67): the digit of
the next sheet `4 * R` at this row is the output digit of the current cell. -/
theorem op114_pf_cell_horizontal (R p : Nat) :
    digit3 (4 * R) p = (carry4 R p + 4 * digit3 R p) % 3 :=
  GSTCanonicalSevenAxisBridge.digit3_mul_four_exact R p

/-- **THE CELL MASS LAW IN ROOT NAMES** — the charter's vertical balance `C_p + 4^h d_p(Y) =
d_p(4^h Y) + 3 C_{p+1}` at `h = 1`, from the repository's `gst_cell_mass_conservationV2S` (L13012). -/
theorem op114_pf_cell_mass (R p : Nat) :
    carry4 R p + 4 * digit3 R p = digit3 (4 * R) p + 3 * carry4 R (p+1) := by
  rw [op114_pf_cell_horizontal, op114_pf_cell_vertical]
  exact gst_cell_mass_conservationV2S (carry4 R p) (digit3 R p)

/-- **SNAPSHOT LAW RESTATED WITH ROOT NAMES.**  `gst_power_four_strip_conservationS` (ErdosTernary2.lean
L12978, attached from StripConservationScratch.lean) at `N = 0` IS the cell mass law. -/
theorem op114_pf_strip_conservation_root (R p : Nat) :
    4 * digit3 R p + carry4 R p = digit3 (4 * R) p + 3 * carry4 R (p+1) :=
  gst_power_four_strip_conservationS 0 R p

/-- The two readings agree: the strip law and the cell law are the same equation. -/
theorem op114_pf_strip_conservation_eq_cell_mass (R p : Nat) :
    (4 * digit3 R p + carry4 R p = digit3 (4 * R) p + 3 * carry4 R (p+1)) ↔
      (carry4 R p + 4 * digit3 R p = digit3 (4 * R) p + 3 * carry4 R (p+1)) := by
  constructor <;> intro h <;> omega

/-! ## 2. The quiet move table -/

/-- **THE QUIET MOVE TABLE.**  At a row whose digit is not two the cell `(carry4 R p, digit3 R p)` has
digit `0` or `1`, and the carry of the next row is one of `0, 1, 2` — never `3` — according to the
table `(0,0),(1,0),(2,0) ↦ 0;  (3,0),(0,1),(1,1) ↦ 1;  (2,1),(3,1) ↦ 2`. -/
theorem op114_pf_quiet_move_table (R p : Nat) (hq : digit3 R p ≠ 2) :
    (carry4 R (p+1) = 0 ∧ digit3 R p = 0 ∧ carry4 R p ≠ 3) ∨
      (carry4 R (p+1) = 1 ∧
        ((carry4 R p = 3 ∧ digit3 R p = 0) ∨ (digit3 R p = 1 ∧ carry4 R p ≤ 1))) ∨
      (carry4 R (p+1) = 2 ∧ digit3 R p = 1 ∧ 2 ≤ carry4 R p) := by
  have hC := op114_pf_carry4_lt_four R p
  have hd := op114_pf_digit3_lt_three R p
  rw [op114_pf_cell_vertical]
  omega

/-- A quiet row never produces carry three. -/
theorem op114_pf_quiet_next_ne_three (R p : Nat) (hq : digit3 R p ≠ 2) : carry4 R (p+1) ≠ 3 := by
  have hC := op114_pf_carry4_lt_four R p
  have hd := op114_pf_digit3_lt_three R p
  rw [op114_pf_cell_vertical]
  omega

/-- In the quiet band (carry `≤ 1`) the carry of the next row IS the digit of the current row. -/
theorem op114_pf_quiet_next_eq_digit (R p : Nat) (hq : digit3 R p ≠ 2) (hC : carry4 R p ≤ 1) :
    carry4 R (p+1) = digit3 R p := by
  have hd := op114_pf_digit3_lt_three R p
  rw [op114_pf_cell_vertical]
  omega

/-- In the quiet band the carry two never appears at the next row either. -/
theorem op114_pf_band_next_ne_two (R p : Nat) (hq : digit3 R p ≠ 2) (hC : carry4 R p ≤ 1) :
    carry4 R (p+1) ≠ 2 := by
  have hd := op114_pf_digit3_lt_three R p
  rw [op114_pf_quiet_next_eq_digit R p hq hC]
  omega

/-- CREATE in a quiet row: the next sheet `4 * R` has a digit two at this row exactly at the two
cells `(2,0)` and `(1,1)` — masses `2` and `5` (`gst_cell_create_iff_massV2S`, ErdosTernary2.lean L13031). -/
theorem op114_pf_quiet_create_iff (R p : Nat) (hq : digit3 R p ≠ 2) :
    digit3 (4 * R) p = 2 ↔
      ((carry4 R p = 2 ∧ digit3 R p = 0) ∨ (carry4 R p = 1 ∧ digit3 R p = 1)) := by
  have hC := op114_pf_carry4_lt_four R p
  have hd := op114_pf_digit3_lt_three R p
  have h := gst_cell_create_iff_massV2S (carry4 R p) (digit3 R p) hC hd
  rw [op114_pf_cell_horizontal]
  constructor
  · intro ho
    have hm := h.1 ⟨hq, ho⟩
    unfold gstCellMassV2S at hm
    omega
  · intro hcell
    have hm : gstCellMassV2S (carry4 R p) (digit3 R p) = 2 ∨
        gstCellMassV2S (carry4 R p) (digit3 R p) = 5 := by
      rcases hcell with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> unfold gstCellMassV2S <;> omega
    exact (h.2 hm).2

/-- In the quiet band CREATE needs carry one: a cell `(0, d)` with `d ≠ 2` never creates a two. -/
theorem op114_pf_band_create_iff (R p : Nat) (hq : digit3 R p ≠ 2) (hC : carry4 R p ≤ 1) :
    digit3 (4 * R) p = 2 ↔ (carry4 R p = 1 ∧ digit3 R p = 1) := by
  rw [op114_pf_quiet_create_iff R p hq]
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · exact ⟨h1, h2⟩
  · intro h
    exact Or.inr h

/-! ## 3. The carry-three channel -/

/-- **THE CARRY-THREE ENTRY LAW.**  Carry three at row `p+1` enters exactly through a digit-two
row `p` whose carry is nonzero — i.e. through the cells `(1,2)`, `(2,2)`, `(3,2)` (masses 9, 10, 11).
The Happy carry-zero cell `(0,2)` (mass 8) is the only digit-two cell that does NOT enter carry three. -/
theorem op114_pf_carry_three_entry (R p : Nat) :
    carry4 R (p+1) = 3 ↔ (digit3 R p = 2 ∧ carry4 R p ≠ 0) := by
  have hC := op114_pf_carry4_lt_four R p
  have hd := op114_pf_digit3_lt_three R p
  rw [op114_pf_cell_vertical]
  omega

/-- The exit form: carry three is avoided exactly by a non-two digit or by the zero carry. -/
theorem op114_pf_carry_three_exit (R p : Nat) :
    carry4 R (p+1) ≠ 3 ↔ (digit3 R p ≠ 2 ∨ carry4 R p = 0) := by
  constructor
  · intro h
    by_cases hd : digit3 R p = 2
    · refine Or.inr ?_
      by_cases hz : carry4 R p = 0
      · exact hz
      · exact absurd ((op114_pf_carry_three_entry R p).2 ⟨hd, hz⟩) h
    · exact Or.inl hd
  · intro h hentry
    have he := (op114_pf_carry_three_entry R p).1 hentry
    rcases h with h | h
    · exact h he.1
    · exact he.2 h

/-- Carry two at row `p+1` enters through `(2,1)`, `(3,1)` (quiet) or through the Happy cell `(0,2)`. -/
theorem op114_pf_carry_two_entry (R p : Nat) :
    carry4 R (p+1) = 2 ↔
      ((digit3 R p = 1 ∧ 2 ≤ carry4 R p) ∨ (digit3 R p = 2 ∧ carry4 R p = 0)) := by
  have hC := op114_pf_carry4_lt_four R p
  have hd := op114_pf_digit3_lt_three R p
  rw [op114_pf_cell_vertical]
  omega

/-- Carry zero at row `p+1` enters exactly through a digit-zero row whose carry is below three. -/
theorem op114_pf_carry_zero_entry (R p : Nat) :
    carry4 R (p+1) = 0 ↔ (digit3 R p = 0 ∧ carry4 R p ≠ 3) := by
  have hC := op114_pf_carry4_lt_four R p
  have hd := op114_pf_digit3_lt_three R p
  rw [op114_pf_cell_vertical]
  omega

/-- The repository's NULL regeneration (L9018 `gst_null_two_regeneratesS`) and GST+ propagation
(L9025 `gst_plus_two_propagatesS`) as one statement: after a digit-two row the next carry is `2`
when the carry is `0` and `3` otherwise. -/
theorem op114_pf_after_digit_two (R p : Nat) (hd : digit3 R p = 2) :
    (carry4 R p = 0 ∧ carry4 R (p+1) = 2) ∨ (carry4 R p ≠ 0 ∧ carry4 R (p+1) = 3) := by
  rcases Nat.eq_zero_or_pos (carry4 R p) with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [op114_pf_cell_vertical]
    omega
  · exact Or.inr ⟨by omega, (op114_pf_carry_three_entry R p).2 ⟨hd, by omega⟩⟩

/-! ## 4. The four-cell quiet band (the carry geometry of a quiet prefix) -/

/-- **THE FOUR-CELL QUIET BAND.**  If the rows `0..P` of `R` carry no digit two, then every cell
` (carry4 R p, digit3 R p)` with `p ≤ P` has carry `≤ 1` and digit `≤ 1`: the visited cells lie in
`{(0,0), (1,0), (0,1), (1,1)}` (masses `0, 1, 4, 5`).  The carry-two and carry-three cells
`(2,0), (3,0), (2,1), (3,1)` are never visited below the first digit two. -/
theorem op114_pf_quiet_band (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) :
    ∀ p, p ≤ P → carry4 R p ≤ 1 ∧ digit3 R p ≤ 1 := by
  intro p
  induction p with
  | zero =>
      intro _
      have h0 := hQ 0 (Nat.zero_le P)
      have hd := op114_pf_digit3_lt_three R 0
      rw [op114_pf_carry4_zero]
      omega
  | succ p ih =>
      intro hle
      have hp : p ≤ P := by omega
      have hband := ih hp
      have hq : digit3 R p ≠ 2 := hQ p hp
      have hnext := op114_pf_quiet_next_eq_digit R p hq hband.1
      have hQ1 := hQ (p+1) hle
      have hd1 := op114_pf_digit3_lt_three R (p+1)
      omega

/-- **THE QUIET-PREFIX UNIFIED EQUATION.**  Below a digit two the carry of the next row IS the digit
of the current row: `carry4 R (p+1) = digit3 R p` for every `p < P` of a quiet prefix `0..P`. -/
theorem op114_pf_quiet_carry_is_previous_digit (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) :
    ∀ p, p < P → carry4 R (p+1) = digit3 R p := by
  intro p hp
  have hband := op114_pf_quiet_band R P hQ p (by omega)
  exact op114_pf_quiet_next_eq_digit R p (hQ p (by omega)) hband.1

/-- **THE VISITED CELLS AND THE MOVES.**  On a quiet prefix `0..P` every visited cell is one of the
four cells `(0,0), (1,0), (0,1), (1,1)` and the move from row `p` to row `p+1` is one of the four
listed moves `(0,0) ↦ 0, (1,0) ↦ 0, (0,1) ↦ 1, (1,1) ↦ 1`. -/
theorem op114_pf_quiet_cells_and_moves (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) :
    (∀ p, p ≤ P → (carry4 R p = 0 ∨ carry4 R p = 1) ∧ (digit3 R p = 0 ∨ digit3 R p = 1)) ∧
      (∀ p, p < P →
        ((carry4 R p = 0 ∧ digit3 R p = 0 ∧ carry4 R (p+1) = 0) ∨
         (carry4 R p = 1 ∧ digit3 R p = 0 ∧ carry4 R (p+1) = 0) ∨
         (carry4 R p = 0 ∧ digit3 R p = 1 ∧ carry4 R (p+1) = 1) ∨
         (carry4 R p = 1 ∧ digit3 R p = 1 ∧ carry4 R (p+1) = 1))) := by
  have hband := op114_pf_quiet_band R P hQ
  have hmove := op114_pf_quiet_carry_is_previous_digit R P hQ
  refine ⟨fun p hp => ⟨?_, ?_⟩, fun p hp => ?_⟩
  · have h := hband p hp; omega
  · have h := hband p hp; omega
  · have h := hband p (by omega)
    have hm := hmove p hp
    rcases Nat.eq_zero_or_pos (carry4 R p) with h0 | h1
    · rcases Nat.eq_zero_or_pos (digit3 R p) with d0 | d1
      · exact Or.inl ⟨h0, d0, by omega⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h0, by omega, by omega⟩))
    · rcases Nat.eq_zero_or_pos (digit3 R p) with d0 | d1
      · exact Or.inr (Or.inl ⟨by omega, d0, by omega⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))

/-- The power form: the rows of `4^K` below a digit two visit only the four-cell band
`(0,0), (1,0), (0,1), (1,1)`, and the carry of each next row is the digit of the row before. -/
theorem op114_pf_power_quiet_band (K P : Nat) (hQ : ∀ q, q ≤ P → digit3 (4^K) q ≠ 2) :
    (∀ p, p ≤ P → (carry4 (4^K) p = 0 ∨ carry4 (4^K) p = 1) ∧
      (digit3 (4^K) p = 0 ∨ digit3 (4^K) p = 1)) ∧
      (∀ p, p < P → carry4 (4^K) (p+1) = digit3 (4^K) p) :=
  ⟨(op114_pf_quiet_cells_and_moves (4^K) P hQ).1,
    op114_pf_quiet_carry_is_previous_digit (4^K) P hQ⟩

/-! ## 5. The geometry of the first digit two -/

/-- **THE FIRST DIGIT TWO.**  If `p` is the first row of `R` with digit two, the carry entering it is
`0` or `1` — never `2` or `3` — and (for `p ≥ 1`) it equals the digit of the row below: the first
digit-two cell is `(0,2)` or `(1,2)`. -/
theorem op114_pf_first_two_carry (R p : Nat) (hp : digit3 R p = 2) (hbelow : ∀ q, q < p → digit3 R q ≠ 2) :
    carry4 R p ≤ 1 ∧ (0 < p → carry4 R p = digit3 R (p-1)) := by
  rcases Nat.eq_zero_or_pos p with h0 | h1
  · subst h0
    exact ⟨by rw [op114_pf_carry4_zero]; omega, fun h => absurd h (by omega)⟩
  · have hsub : p - 1 + 1 = p := by omega
    have hband := op114_pf_quiet_band R (p-1) (fun q hq => hbelow q (by omega)) (p-1) (Nat.le_refl _)
    have hq : digit3 R (p-1) ≠ 2 := hbelow (p-1) (by omega)
    have hnext := op114_pf_quiet_next_eq_digit R (p-1) hq hband.1
    rw [hsub] at hnext
    exact ⟨by omega, fun _ => hnext⟩

/-- **THE SPECIES OF THE FIRST DIGIT TWO.**  At the first digit-two row `p` of `R`:
carry `0` ⟺ the cell is SURVIVE (mass 8: `4 * R` has a digit two at the same row);
carry `1` ⟺ the cell is DESTROY (mass 9: `4 * R` has digit `0` there and carry three enters row `p+1`).
The cell is Happy exactly when its carry is `0`. -/
theorem op114_pf_first_two_species (R p : Nat) (hp : digit3 R p = 2) (hbelow : ∀ q, q < p → digit3 R q ≠ 2) :
    (carry4 R p = 0 ↔ digit3 (4 * R) p = 2) ∧
      (carry4 R p = 1 ↔ (digit3 (4 * R) p = 0 ∧ carry4 R (p+1) = 3)) ∧
      (HappyCell (carry4 R p) (digit3 R p) ↔ carry4 R p = 0) := by
  have hC := (op114_pf_first_two_carry R p hp hbelow).1
  have hlt := op114_pf_carry4_lt_four R p
  have hd := op114_pf_digit3_lt_three R p
  have hsurv := gst_cell_survive_iff_massV2S (carry4 R p) (digit3 R p) hlt hd
  have hdest := gst_cell_destroy_iff_massV2S (carry4 R p) (digit3 R p) hlt hd
  have hout := op114_pf_cell_horizontal R p
  have hnext := op114_pf_cell_vertical R p
  unfold gstCellOutputV2S gstCellMassV2S at hsurv hdest
  rw [← hout, hp] at hsurv hdest
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    by_cases ho : digit3 (4 * R) p = 2
    · exact ho
    · have hm := hdest.1 ⟨rfl, ho⟩
      omega
  · intro ho
    have hm := hsurv.1 ⟨rfl, ho⟩
    omega
  · intro h1
    have ho : digit3 (4 * R) p = (carry4 R p + 4 * 2) % 3 := by rw [hout, hp]
    have hn : carry4 R (p+1) = (carry4 R p + 4 * 2) / 3 := by rw [hnext, hp]
    exact ⟨by omega, by omega⟩
  · intro hres
    have hm := hdest.1 ⟨rfl, by omega⟩
    omega
  · unfold HappyCell
    constructor
    · intro hcell
      rcases hcell.2 with h | h
      · exact h
      · omega
    · intro h0
      exact ⟨hp, Or.inl h0⟩

/-- For `p ≥ 1` the species of the first digit two is decided by the digit of the row below:
digit `0` below ⟹ SURVIVE (a common two with the next sheet `4 * R` at this row);
digit `1` below ⟹ DESTROY (`4 * R` has digit `0` here and carry three enters the next row). -/
theorem op114_pf_first_two_species_of_row_below (R p : Nat) (hp : 1 ≤ p) (h2 : digit3 R p = 2)
    (hbelow : ∀ q, q < p → digit3 R q ≠ 2) :
    (digit3 R (p-1) = 0 ↔ digit3 (4 * R) p = 2) ∧
      (digit3 R (p-1) = 1 ↔ (digit3 (4 * R) p = 0 ∧ carry4 R (p+1) = 3)) := by
  have hcarry := (op114_pf_first_two_carry R p h2 hbelow).2 hp
  have hs := op114_pf_first_two_species R p h2 hbelow
  constructor
  · constructor
    · intro h0
      exact hs.1.mp (by rw [hcarry, h0])
    · intro ho
      have h0c : carry4 R p = 0 := hs.1.mpr ho
      rw [hcarry] at h0c
      exact h0c
  · constructor
    · intro h1
      exact hs.2.1.mp (by rw [hcarry, h1])
    · intro hres
      have h1c : carry4 R p = 1 := hs.2.1.mpr hres
      rw [hcarry] at h1c
      exact h1c

/-! ## 6. The 22 word: the repository synchronizer through the entry law -/

/-- **THE 22 WORD.**  Two consecutive digit-two rows force a Happy cell: at the first row if its carry
is `0` (mass 8, SURVIVE), otherwise at the second row, which the entry law gives carry `3` (mass 11). -/
theorem op114_pf_two_two_forces_happy (X p : Nat) (h0 : digit3 X p = 2) (h1 : digit3 X (p+1) = 2) :
    HappyCell (carry4 X p) (digit3 X p) ∨ HappyCell (carry4 X (p+1)) (digit3 X (p+1)) := by
  rcases Nat.eq_zero_or_pos (carry4 X p) with h | h
  · exact Or.inl ⟨h0, Or.inl h⟩
  · exact Or.inr ⟨h1, Or.inr ((op114_pf_carry_three_entry X p).2 ⟨h0, by omega⟩)⟩

/-- The same conclusion is the repository's `gst_two_two_forces_happy_gateS` (ErdosTernary2.lean L9220)
at seed `0`: the repository synchronizer is the carry-three entry law read at a 22 word. -/
theorem op114_pf_two_two_repository_form (X p : Nat) (h0 : gstDigitS X p = 2) (h1 : gstDigitS X (p+1) = 2) :
    (gstDigitS X p = 2 ∧ (gstCarryS X p = 0 ∨ gstCarryS X p = 3)) ∨
      (gstDigitS X (p+1) = 2 ∧ (gstCarryS X (p+1) = 0 ∨ gstCarryS X (p+1) = 3)) := by
  have hlt : gstAffineMulCarryS 4 0 X p < 4 := by
    rw [gst_seed_zero_affine_carry_eq_physicalS]
    exact gst_carryS_lt_four_allS X p
  have h := gst_two_two_forces_happy_gateS 0 X p hlt h0 h1
  rcases h with ⟨hd, hc⟩ | ⟨hd, hc⟩
  · rw [gst_seed_zero_affine_carry_eq_physicalS] at hc
    exact Or.inl ⟨hd, hc⟩
  · rw [gst_seed_zero_affine_carry_eq_physicalS] at hc
    exact Or.inr ⟨hd, hc⟩

/-! ## 7. A failed relocation forces a cell of mass 3 or 7 (the fourth species) -/

/-- **A FAILED RELOCATION FORCES A FOURTH-SPECIES CELL (M6 combinable law 11).**  Under the hypotheses
of `failed_relocation_forces_equal_non_two_row` (GSTFourPowerDirectFailedRelocationState.lean L59) the
cell of the sheet `4^(K+1)` at row `p+1` has carry `3` and digit `0` or `1`, hence mass `3` or `7`:
it is neither SURVIVE (masses 8, 11), nor CREATE (2, 5), nor DESTROY (9, 10).  Its output digit on
the sheet `4^(K+2)` equals its own digit — the digit two of row `p` does not survive the ×4 step —
and the carry of row `p+2` is `digit + 1 ∈ {1, 2}`. -/
theorem op114_pf_failed_relocation_fourth_species (K p : Nat) (hp : 1 ≤ p)
    (hSource : digit3 (4^K) p = 2) (hTarget : digit3 (4^(K+1)) p = 2)
    (hNoNext : ¬ GSTFourPowerDirectExistence.CommonTwo (K+1)) :
    (gstCellMassV2S (carry4 (4^(K+1)) (p+1)) (digit3 (4^(K+1)) (p+1)) = 3 ∨
      gstCellMassV2S (carry4 (4^(K+1)) (p+1)) (digit3 (4^(K+1)) (p+1)) = 7) ∧
    ¬ (digit3 (4^(K+1)) (p+1) = 2 ∧ digit3 (4 * 4^(K+1)) (p+1) = 2) ∧
    ¬ (digit3 (4^(K+1)) (p+1) ≠ 2 ∧ digit3 (4 * 4^(K+1)) (p+1) = 2) ∧
    ¬ (digit3 (4^(K+1)) (p+1) = 2 ∧ digit3 (4 * 4^(K+1)) (p+1) ≠ 2) ∧
    digit3 (4 * 4^(K+1)) (p+1) = digit3 (4^(K+1)) (p+1) ∧
    carry4 (4^(K+1)) (p+2) = digit3 (4^(K+1)) (p+1) + 1 := by
  have h := GSTFourPowerDirectFailedRelocationState.failed_relocation_forces_equal_non_two_row K p hp
    hSource hTarget hNoNext
  have hc : carry4 (4^(K+1)) (p+1) = 3 := h.1
  have hdlt : digit3 (4^(K+1)) (p+1) < 2 := h.2.2
  have hClt : carry4 (4^(K+1)) (p+1) < 4 := by omega
  have hd3 : digit3 (4^(K+1)) (p+1) < 3 := op114_pf_digit3_lt_three (4^(K+1)) (p+1)
  have hsurv := gst_cell_survive_iff_massV2S (carry4 (4^(K+1)) (p+1)) (digit3 (4^(K+1)) (p+1)) hClt hd3
  have hcreate := gst_cell_create_iff_massV2S (carry4 (4^(K+1)) (p+1)) (digit3 (4^(K+1)) (p+1)) hClt hd3
  have hdest := gst_cell_destroy_iff_massV2S (carry4 (4^(K+1)) (p+1)) (digit3 (4^(K+1)) (p+1)) hClt hd3
  have hout := op114_pf_cell_horizontal (4^(K+1)) (p+1)
  have hnext := op114_pf_cell_vertical (4^(K+1)) (p+1)
  unfold gstCellOutputV2S at hsurv hcreate hdest
  rw [← hout] at hsurv hcreate hdest
  have hne : digit3 (4^(K+1)) (p+1) ≠ 2 := by omega
  have hmass : gstCellMassV2S (carry4 (4^(K+1)) (p+1)) (digit3 (4^(K+1)) (p+1)) = 3 ∨
      gstCellMassV2S (carry4 (4^(K+1)) (p+1)) (digit3 (4^(K+1)) (p+1)) = 7 := by
    unfold gstCellMassV2S
    omega
  refine ⟨hmass, ?_, ?_, ?_, ?_, ?_⟩
  · intro hcell
    have hm := (hsurv.1 hcell)
    unfold gstCellMassV2S at hm
    omega
  · intro hcell
    have hm := (hcreate.1 hcell)
    unfold gstCellMassV2S at hm
    omega
  · intro hcell
    exact hne hcell.1
  · rw [hout]
    omega
  · rw [hnext]
    omega

/-- The repository's binary carry (GSTFourPowerDirectAdditionCarry.lean L16) is `1` exactly when the
carry of the row is the digit of the row below plus one — the unified cell equation in the
repository's two-coordinate form (`directCarry4_eq_prev_digit_add_binary`, L55). -/
theorem op114_pf_binary_one_iff (R q : Nat) (hq : 1 ≤ q) :
    GSTFourPowerDirectAdditionCarry.binaryCarry R q = 1 ↔ carry4 R q = digit3 R (q-1) + 1 := by
  have hb := GSTFourPowerDirectAdditionCarry.binaryCarry_lt_two R q hq
  rw [op114_pf_carry4_eq_directCarry4, op114_pf_digit3_eq_direct]
  unfold GSTFourPowerDirectAdditionCarry.binaryCarry at hb ⊢
  omega

/-- The post-witness state of a failed relocation (`failed_relocation_forces_post_witness_state`, L25)
in cell coordinates, and the repository's two-step law (`carry_three_non_two_state_next_carry`, L142)
read through the unified cell equation: binary carry `1`, carry `3`, next carry `digit + 1`. -/
theorem op114_pf_failed_relocation_binary_carry (K p : Nat) (hp : 1 ≤ p)
    (hSource : digit3 (4^K) p = 2) (hTarget : digit3 (4^(K+1)) p = 2)
    (hNoNext : ¬ GSTFourPowerDirectExistence.CommonTwo (K+1)) :
    GSTFourPowerDirectAdditionCarry.binaryCarry (4^(K+1)) (p+1) = 1 ∧
      carry4 (4^(K+1)) (p+1) = 3 ∧
      carry4 (4^(K+1)) (p+2) = digit3 (4^(K+1)) (p+1) + 1 := by
  have h := GSTFourPowerDirectFailedRelocationState.failed_relocation_forces_post_witness_state K p hp
    hSource hTarget hNoNext
  have hbit : GSTFourPowerDirectAdditionCarry.binaryCarry (4^(K+1)) (p+1) = 1 := h.1
  have hc : carry4 (4^(K+1)) (p+1) = 3 := h.2.1
  have hprev : GSTFourPowerDirectResidue.digit3 (4^(K+1)) (p+1-1) = 2 := by
    rw [show p + 1 - 1 = p from by omega]
    exact hTarget
  have hd3 : GSTFourPowerDirectResidue.digit3 (4^(K+1)) (p+1) < 3 := op114_pf_digit3_lt_three (4^(K+1)) (p+1)
  have hcur : GSTFourPowerDirectResidue.digit3 (4^(K+1)) (p+1) < 2 := by omega
  have hnext := GSTFourPowerDirectFailedRelocationState.carry_three_non_two_state_next_carry
    (4^(K+1)) (p+1) (by omega) hprev hbit hcur
  exact ⟨hbit, hc, hnext.1⟩

/-! ## 8. The commuting square of wide carries on powers of 4 -/

/-- **THE COMMUTING SQUARE OF WIDE CARRIES (general multiplier).**  For every multiplier `A` and
number `R`: the wide carry of `A` on the child `4 * R`, plus `A` times the carry of `R`, equals the
×4 carry of `A * R` plus `4` times the wide carry of `A` on `R`.  From the repository's seeded shared
information equation (ErdosTernary2.lean L13500) at seeds `0`. -/
theorem op114_pf_wide_carry_square (A R p : Nat) :
    gstWideCarryS A (4 * R) p + A * carry4 R p = carry4 (A * R) p + 4 * gstWideCarryS A R p := by
  have hcommute : 0 + A * (0 + 4 * R) = 0 + 4 * (0 + A * R) := by
    rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add, ← Nat.mul_assoc, Nat.mul_comm A 4,
      Nat.mul_assoc]
  have h := gst_seeded_shared_information_equationS A 0 0 0 0 R p hcommute
  unfold gstAffineMulCarryS at h
  simp only [Nat.zero_add] at h
  exact h

/-- **RESTRICTED TO POWERS OF 4.**  The snapshot's commuting square (`gst_power_wide_carry_commuting_squareS`,
ker07-snapshot GSTPhaseCrossingTransferScratch.lean L36 — not in the monolith) on the strip
`4^K → 4^(K+1) → 4^(K+N+1)`: the wide carry of `4^N` on `4^(K+1)` plus `4^N` times the carry of
`4^K` equals the ×4 carry of `4^(K+N)` plus `4` times the wide carry of `4^N` on `4^K`. -/
theorem op114_pf_power_wide_carry_square (K N p : Nat) :
    gstWideCarryS (4^N) (4^(K+1)) p + 4^N * carry4 (4^K) p = carry4 (4^(K+N)) p + 4 * gstWideCarryS (4^N) (4^K) p := by
  have h := op114_pf_wide_carry_square (4^N) (4^K) p
  rw [Nat.pow_add_one' (m := 4) (n := K), Nat.pow_add 4 K N, Nat.mul_comm (4^K) (4^N)]
  exact h

/-- **STRIP ADDITIVITY.**  The wide carry of `4 * B` on `R` is the wide carry of `B` on the child
`4 * R` plus `B` times the ×4 carry of `R`: multiplying the strip width by four appends one ordinary
carry step at the near end (the strip law behind `gst_wide_carry_is_carry_wordS`, L12990). -/
theorem op114_pf_wide_carry_additive (B R p : Nat) :
    gstWideCarryS (4 * B) R p = gstWideCarryS B (4 * R) p + B * carry4 R p := by
  unfold gstWideCarryS carry4
  have hp : 0 < 3^p := Nat.pow_pos (by decide)
  have hmod : 4 * R % 3^p = 4 * (R % 3^p) % 3^p := by
    rw [Nat.mul_mod, Nat.mod_mul_mod]
  have hdm : 3^p * ((4 * (R % 3^p)) / 3^p) + 4 * (R % 3^p) % 3^p = 4 * (R % 3^p) :=
    Nat.div_add_mod (4 * (R % 3^p)) (3^p)
  have hcomm : 4 * B * (R % 3^p) = B * (4 * (R % 3^p)) := by
    rw [Nat.mul_comm 4 B, Nat.mul_assoc B 4 (R % 3^p)]
  have hB : B * (4 * (R % 3^p))
      = B * (4 * (R % 3^p) % 3^p) + 3^p * (B * ((4 * (R % 3^p)) / 3^p)) := by
    calc B * (4 * (R % 3^p))
        = B * (3^p * ((4 * (R % 3^p)) / 3^p) + 4 * (R % 3^p) % 3^p) := by rw [hdm]
      _ = B * (3^p * ((4 * (R % 3^p)) / 3^p)) + B * (4 * (R % 3^p) % 3^p) :=
          Nat.mul_add B (3^p * ((4 * (R % 3^p)) / 3^p)) (4 * (R % 3^p) % 3^p)
      _ = (B * 3^p) * ((4 * (R % 3^p)) / 3^p) + B * (4 * (R % 3^p) % 3^p) := by rw [Nat.mul_assoc]
      _ = (3^p * B) * ((4 * (R % 3^p)) / 3^p) + B * (4 * (R % 3^p) % 3^p) := by
          rw [Nat.mul_comm B (3^p)]
      _ = 3^p * (B * ((4 * (R % 3^p)) / 3^p)) + B * (4 * (R % 3^p) % 3^p) := by rw [Nat.mul_assoc]
      _ = B * (4 * (R % 3^p) % 3^p) + 3^p * (B * ((4 * (R % 3^p)) / 3^p)) := Nat.add_comm _ _
  have hshape : 4 * B * (R % 3^p)
      = B * (4 * (R % 3^p) % 3^p) + 3^p * (B * ((4 * (R % 3^p)) / 3^p)) := by
    rw [hcomm, hB]
  rw [hmod, hshape, Nat.add_mul_div_left (B * (4 * (R % 3^p) % 3^p)) (B * ((4 * (R % 3^p)) / 3^p)) hp]

/-- **RESTRICTED TO POWERS OF 4.**  The wide carry of `4^(N+1)` on `4^K` is the wide carry of `4^N`
on `4^(K+1)` plus `4^N` times the ordinary carry of `4^K`: one strip of width `N+2` is a strip of
width `N+1` on the next sheet plus one ×4 step. -/
theorem op114_pf_power_wide_carry_additive (K N p : Nat) :
    gstWideCarryS (4^(N+1)) (4^K) p = gstWideCarryS (4^N) (4^(K+1)) p + 4^N * carry4 (4^K) p := by
  rw [Nat.pow_add_one' (m := 4) (n := N), op114_pf_wide_carry_additive (4^N) (4^K) p,
    Nat.pow_add_one' (m := 4) (n := K)]

/-- Both sides of the commuting square on powers of four are the wide carry of `4^(N+1)` on `4^K`. -/
theorem op114_pf_power_wide_carry_square_both_sides (K N p : Nat) :
    gstWideCarryS (4^N) (4^(K+1)) p + 4^N * carry4 (4^K) p = gstWideCarryS (4^(N+1)) (4^K) p ∧
      carry4 (4^(K+N)) p + 4 * gstWideCarryS (4^N) (4^K) p = gstWideCarryS (4^(N+1)) (4^K) p := by
  refine ⟨(op114_pf_power_wide_carry_additive K N p).symm, ?_⟩
  rw [← op114_pf_power_wide_carry_square K N p]
  exact (op114_pf_power_wide_carry_additive K N p).symm

/-! ## 9. Axiom audit -/

#print axioms op114_pf_digit3_eq_gstDigitS
#print axioms op114_pf_carry4_eq_gstCarryS
#print axioms op114_pf_carry4_eq_directCarry4
#print axioms op114_pf_digit3_eq_direct
#print axioms op114_pf_carry4_eq_wide
#print axioms op114_pf_digit3_eq_wide
#print axioms op114_pf_outDigit_eq
#print axioms op114_pf_nextCarry_eq
#print axioms op114_pf_nextCarry_eq_step
#print axioms op114_pf_carry4_zero
#print axioms op114_pf_carry4_lt_four
#print axioms op114_pf_digit3_lt_three

#print axioms op114_pf_cell_vertical
#print axioms op114_pf_cell_horizontal
#print axioms op114_pf_cell_mass
#print axioms op114_pf_strip_conservation_root
#print axioms op114_pf_strip_conservation_eq_cell_mass
#print axioms op114_pf_quiet_move_table
#print axioms op114_pf_quiet_next_ne_three
#print axioms op114_pf_quiet_next_eq_digit
#print axioms op114_pf_band_next_ne_two
#print axioms op114_pf_quiet_create_iff
#print axioms op114_pf_band_create_iff
#print axioms op114_pf_carry_three_entry
#print axioms op114_pf_carry_three_exit
#print axioms op114_pf_carry_two_entry
#print axioms op114_pf_carry_zero_entry
#print axioms op114_pf_after_digit_two
#print axioms op114_pf_quiet_band
#print axioms op114_pf_quiet_carry_is_previous_digit
#print axioms op114_pf_quiet_cells_and_moves
#print axioms op114_pf_power_quiet_band
#print axioms op114_pf_first_two_carry
#print axioms op114_pf_first_two_species
#print axioms op114_pf_first_two_species_of_row_below
#print axioms op114_pf_two_two_forces_happy
#print axioms op114_pf_two_two_repository_form
#print axioms op114_pf_failed_relocation_fourth_species
#print axioms op114_pf_binary_one_iff
#print axioms op114_pf_failed_relocation_binary_carry
#print axioms op114_pf_wide_carry_square
#print axioms op114_pf_power_wide_carry_square
#print axioms op114_pf_wide_carry_additive
#print axioms op114_pf_power_wide_carry_additive
#print axioms op114_pf_power_wide_carry_square_both_sides
-- Operation 114, seat PF (Division F — unified equations and carry geometry): probe file for the compile lane.
-- Compile lane (Mathlib present): returns the exact signatures of every ingredient used by
-- PFDivisionFCarryGeometryLaw.lean, and checks the definitional coincidences the harness relies on.
-- Import convention: lakefile.toml declares lean_lib "ErdosTernary2".  Every ingredient below is reachable
-- from `import ErdosTernary2` alone (transitive imports; see operation-114/reports/PF.md section 4).
-- Ingredient line numbers: operation-114/reports/PF.md (section 2).


-- ===== definitions (verbatim copies in the harness header) =====
#check @GSTCanonicalSevenAxisBridge.digit3                    -- GSTCanonicalSevenAxisBridge.lean L22
#check @GSTCanonicalSevenAxisBridge.carry4                    -- L25
#check @GST2DMixedEmergence.outDigit                          -- GST2DMixedEmergence.lean L20
#check @GST2DMixedEmergence.nextCarry                         -- L23
#check @GSTU2DEventTransport.HappyCell                        -- GSTU2DEventTransport.lean L11
#check @gstDigitS                                             -- ErdosTernary2.lean L8993
#check @gstCarryS                                             -- L8991
#check @gstStepCarryS                                         -- L8995
#check @gstAffineMulCarryS                                    -- L8997
#check @gstCellMassV2S                                        -- L13005
#check @gstCellOutputV2S                                      -- L13007
#check @gstCellNextCarryV2S                                   -- L13009
#check @gstWideCarryS                                         -- L12896 (attached StripConservationScratch.lean)
#check @gstWideDigitS                                         -- L12899
#check @GSTFourPowerDirectResidue.digit3                      -- GSTFourPowerDirectResidue.lean L9
#check @GSTFourPowerDirectAdditionCarry.directCarry4          -- GSTFourPowerDirectAdditionCarry.lean L11
#check @GSTFourPowerDirectAdditionCarry.binaryCarry           -- L16
#check @GSTFourPowerDirectExistence.CommonTwo                 -- GSTFourPowerDirectExistence.lean L19

-- ===== definitional coincidences (must be `rfl`; the snapshot and root vocabularies coincide) =====
example : GSTCanonicalSevenAxisBridge.digit3 = gstDigitS := rfl
example : GSTCanonicalSevenAxisBridge.carry4 = gstCarryS := rfl
example : GSTCanonicalSevenAxisBridge.digit3 = GSTFourPowerDirectResidue.digit3 := rfl
example : GSTCanonicalSevenAxisBridge.carry4 = GSTFourPowerDirectAdditionCarry.directCarry4 := rfl
example : GSTCanonicalSevenAxisBridge.digit3 = gstWideDigitS := rfl
example : GSTCanonicalSevenAxisBridge.carry4 = gstWideCarryS 4 := rfl
example : GST2DMixedEmergence.outDigit = gstCellOutputV2S := rfl
example : GST2DMixedEmergence.nextCarry = gstCellNextCarryV2S := rfl
example : GST2DMixedEmergence.nextCarry = gstStepCarryS := rfl

-- ===== ingredient theorems (exact statements; stand-ins in the harness header) =====
#check @GSTCanonicalSevenAxisBridge.carry4_forward_exact     -- GSTCanonicalSevenAxisBridge.lean L52
#check @GSTCanonicalSevenAxisBridge.digit3_mul_four_exact     -- L67
#check @GSTFourPowerDirectAdditionCarry.digit3_lt_three      -- GSTFourPowerDirectAdditionCarry.lean L20
#check @GSTFourPowerDirectAdditionCarry.directCarry4_lt_four -- L25
#check @GSTFourPowerDirectAdditionCarry.binaryCarry_lt_two   -- L69
#check @gst_cell_mass_conservationV2S                         -- ErdosTernary2.lean L13012
#check @gst_cell_survive_iff_massV2S                          -- L13020
#check @gst_cell_create_iff_massV2S                           -- L13031
#check @gst_cell_destroy_iff_massV2S                          -- L13042
#check @gst_carryS_lt_four_allS                               -- L14671
#check @gst_two_two_forces_happy_gateS                        -- L9220
#check @gst_seed_zero_affine_carry_eq_physicalS               -- L15183
#check @gst_power_four_strip_conservationS                    -- L12978
#check @gst_seeded_shared_information_equationS               -- L13500
#check @GSTFourPowerDirectFailedRelocationState.failed_relocation_forces_post_witness_state      -- GSTFourPowerDirectFailedRelocationState.lean L25
#check @GSTFourPowerDirectFailedRelocationState.failed_relocation_forces_equal_non_two_row       -- L59
#check @GSTFourPowerDirectFailedRelocationState.carry_three_non_two_state_next_carry             -- L142

-- ===== the laws of this seat (PFDivisionFCarryGeometryLaw.lean) =====
#check @op114_pf_digit3_eq_gstDigitS
#check @op114_pf_carry4_eq_gstCarryS
#check @op114_pf_carry4_eq_directCarry4
#check @op114_pf_digit3_eq_direct
#check @op114_pf_carry4_eq_wide
#check @op114_pf_digit3_eq_wide
#check @op114_pf_outDigit_eq
#check @op114_pf_nextCarry_eq
#check @op114_pf_nextCarry_eq_step
#check @op114_pf_carry4_zero
#check @op114_pf_carry4_lt_four
#check @op114_pf_digit3_lt_three
#check @op114_pf_cell_vertical
#check @op114_pf_cell_horizontal
#check @op114_pf_cell_mass
#check @op114_pf_strip_conservation_root
#check @op114_pf_strip_conservation_eq_cell_mass
#check @op114_pf_quiet_move_table
#check @op114_pf_quiet_next_ne_three
#check @op114_pf_quiet_next_eq_digit
#check @op114_pf_band_next_ne_two
#check @op114_pf_quiet_create_iff
#check @op114_pf_band_create_iff
#check @op114_pf_carry_three_entry
#check @op114_pf_carry_three_exit
#check @op114_pf_carry_two_entry
#check @op114_pf_carry_zero_entry
#check @op114_pf_after_digit_two
#check @op114_pf_quiet_band
#check @op114_pf_quiet_carry_is_previous_digit
#check @op114_pf_quiet_cells_and_moves
#check @op114_pf_power_quiet_band
#check @op114_pf_first_two_carry
#check @op114_pf_first_two_species
#check @op114_pf_first_two_species_of_row_below
#check @op114_pf_two_two_forces_happy
#check @op114_pf_two_two_repository_form
#check @op114_pf_failed_relocation_fourth_species
#check @op114_pf_binary_one_iff
#check @op114_pf_failed_relocation_binary_carry
#check @op114_pf_wide_carry_square
#check @op114_pf_power_wide_carry_square
#check @op114_pf_wide_carry_additive
#check @op114_pf_power_wide_carry_additive
#check @op114_pf_power_wide_carry_square_both_sides
