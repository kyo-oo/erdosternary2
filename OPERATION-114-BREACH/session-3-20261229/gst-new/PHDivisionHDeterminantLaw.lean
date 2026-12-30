-- Operation 114, seat PH (Division H — determinant surplus and integrality): GST-only DETERMINANT LAWS
-- on the cell lattice (carry4, digit3, gstCellMassV2S / gstCellOutputV2S / gstCellNextCarryV2S) and the
-- event lattice (GSTOmegaEvent, cardinal mirror GSTOmegaEvent.mirror, signed mirror cell pbMirrorCell).
-- Repository mathematics only: ErdosTernary2.lean (the monolith), GSTCanonicalSevenAxisBridge (digit3,
-- carry4), GSTU2DEventTransport (HappyCell), GSTFourPowerDirectAdditionCarry (pow4_binary_initial_state)
-- and the kernel-checked law modules PFDivisionFCarryGeometryLaw, S2MirrorLaw,
-- PBDivisionBTransformationLaw (ingredient line numbers in operation-114/reports/PH.md).
-- The only new objects are the 2x2 determinant of two cells read as integer vectors (carry, digit),
-- the row determinant of two consecutive cells, its row sum, and the signed mirror cell coordinates.
-- Tactics: exact, intro, rw, rcases, induction, unfold, omega, decide on closed numerals.
-- No sorry / admit / axiom / native_decide / set_option.
-- The composition proofs were checked at 0 errors in core Lean 4.33.0-rc2 with the harness
-- operation-114/wave-14/PH/harness/PHDivisionHDeterminantLaw.harness.lean (byte-exact definitions +
-- the ingredient statements as stand-ins); this file itself needs the repository's Mathlib build (lane).
import PFDivisionFCarryGeometryLaw
import PBDivisionBTransformationLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)

/-! ## 0. The determinant of two cells (new construction) -/

/-- **THE CELL DETERMINANT.**  Two cells `(C, d)`, `(C', d')` read as integer vectors `(carry, digit)`
span the 2x2 matrix whose determinant is `C * d' - d * C'`. -/
def op114_ph_cellDet (C d C' d' : Nat) : Int := ((C : Int) * d' - (d : Int) * C')

/-- **THE ROW DETERMINANT.**  The determinant of two consecutive cells of `R`: rows `p` and `p + 1`. -/
def op114_ph_rowDet (R p : Nat) : Int :=
  op114_ph_cellDet (carry4 R p) (digit3 R p) (carry4 R (p+1)) (digit3 R (p+1))

/-- **THE DETERMINANT SURPLUS OF A ROW BLOCK.**  `op114_ph_detSum R P` is the sum of the row
determinants of the rows `0, ..., P-1` (the consecutive-cell pairs inside the block `0..P`). -/
def op114_ph_detSum (R P : Nat) : Int :=
  match P with
  | 0 => 0
  | P+1 => op114_ph_detSum R P + op114_ph_rowDet R P

/-- **THE SIGNED MIRROR CELL (carry coordinate).**  The parent carry of the repository's signed mirror
state `pbMirrorCell` (PBDivisionBTransformationLaw.lean L90): the signed carry `-C mod 3`. -/
def op114_ph_mirrorCarry (C : Nat) : Nat := (3 - C % 3) % 3

/-- **THE SIGNED MIRROR CELL (digit coordinate).**  The parent digit of `pbMirrorCell`: the energy-step
digit `(C + 4*d) % 3`.  The event of the mirror cell is the cardinal mirror of the event of `(C, d)`
(`pbMirrorCell_event`, L116). -/
def op114_ph_mirrorDigit (C d : Nat) : Nat := gstCellOutputV2S C d

theorem op114_ph_detSum_zero (R : Nat) : op114_ph_detSum R 0 = 0 := rfl

theorem op114_ph_detSum_succ (R P : Nat) :
    op114_ph_detSum R (P+1) = op114_ph_detSum R P + op114_ph_rowDet R P := rfl

/-- The mirror cell coordinates of a state are the parent cell of its signed mirror state. -/
theorem op114_ph_mirror_eq (w : GSTOmegaState) :
    (pbMirrorCell w).parentCarry = op114_ph_mirrorCarry w.parentCarry ∧
      (pbMirrorCell w).parentDigit = op114_ph_mirrorDigit w.parentCarry w.parentDigit := by
  refine ⟨pbMirrorCell_parentCarry w, ?_⟩
  rw [pbMirrorCell_parentDigit, gst_omega_parent_output_digit_eq_cell_outputV2S]
  rfl

/-- The determinant of a cell against its signed mirror image. -/
def op114_ph_mirrorDet (C d : Nat) : Int :=
  op114_ph_cellDet C d (op114_ph_mirrorCarry C) (op114_ph_mirrorDigit C d)

/-! ## 1. Integrality: the row determinant through the repository's cell law -/

/-- **INTEGRALITY (every row, no hypothesis).**  The row determinant is the integer
`C_p * d_{p+1} - d_p * (C_p + 4 d_p) / 3`: the denominator 3 of the next carry is cancelled exactly,
because the next carry IS the repository's Nat-valued `gstCellNextCarryV2S` (ErdosTernary2.lean L13009)
through the vertical arm of the unified cell equation (`op114_pf_cell_vertical`). -/
theorem op114_ph_rowDet_eq (R p : Nat) :
    op114_ph_rowDet R p =
      ((carry4 R p : Int) * digit3 R (p+1) -
        (digit3 R p : Int) * gstCellNextCarryV2S (carry4 R p) (digit3 R p)) := by
  unfold op114_ph_rowDet op114_ph_cellDet
  rw [op114_pf_cell_vertical]
  rfl

/-- Bit lemma: the determinant table for bits `C, d, d' ∈ {0, 1}` of the quiet band. -/
theorem op114_ph_bit_det_table (C d d' : Nat) (hC : C ≤ 1) (hd : d ≤ 1) (hd' : d' ≤ 1) :
    (((C : Int) * d' - (d : Int) = 0) ↔ C * d' = d) ∧
    (((C : Int) * d' - (d : Int) = 1) ↔ C = 1 ∧ d = 0 ∧ d' = 1) ∧
    (((C : Int) * d' - (d : Int) = -1) ↔ d = 1 ∧ ¬ (C = 1 ∧ d' = 1)) ∧
    ((C : Int) * d' - (d : Int) = -1 ∨ (C : Int) * d' - (d : Int) = 0 ∨ (C : Int) * d' - (d : Int) = 1) := by
  rcases (by omega : C = 0 ∨ C = 1) with a | a <;> rcases (by omega : d = 0 ∨ d = 1) with b | b <;>
    rcases (by omega : d' = 0 ∨ d' = 1) with c | c <;>
    rw [a, b, c] <;> omega

/-- Bit lemma for the kernel on a quiet history. -/
theorem op114_ph_bit_kernel (C d d' : Nat) (hC : C ≤ 1) (hd : d ≤ 1) (hd' : d' ≤ 1) :
    C * d' = d ↔
      ((C = 0 ∧ d = 0) ∨ (C = 1 ∧ d = 0 ∧ d' = 0) ∨ (C = 1 ∧ d = 1 ∧ d' = 1)) := by
  rcases (by omega : C = 0 ∨ C = 1) with a | a <;> rcases (by omega : d = 0 ∨ d = 1) with b | b <;>
    rcases (by omega : d' = 0 ∨ d' = 1) with c | c <;>
    rw [a, b, c] <;> omega

/-! ## 2. The quiet-band determinant law -/

/-- **THE QUIET-BAND DETERMINANT.**  Below a digit two the row determinant is `C_p * d_{p+1} - d_p`:
the next carry is the current digit (`op114_pf_quiet_carry_is_previous_digit`) and the digit is a bit,
so `d_p * d_p = d_p`. -/
theorem op114_ph_quiet_rowDet_eq (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) {p : Nat} (hp : p + 1 ≤ P) :
    op114_ph_rowDet R p = ((carry4 R p : Int) * digit3 R (p+1) - (digit3 R p : Int)) := by
  have hb := op114_pf_quiet_band R P hQ p (by omega)
  have hm := op114_pf_quiet_carry_is_previous_digit R P hQ p hp
  unfold op114_ph_rowDet op114_ph_cellDet
  rw [hm]
  rcases (by omega : digit3 R p = 0 ∨ digit3 R p = 1) with e | e <;> rw [e] <;> omega

/-- **LAW 1 (units).**  On the quiet band every row determinant is a unit or zero: `-1`, `0` or `1`. -/
theorem op114_ph_quiet_rowDet_unit (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) {p : Nat} (hp : p + 1 ≤ P) :
    op114_ph_rowDet R p = -1 ∨ op114_ph_rowDet R p = 0 ∨ op114_ph_rowDet R p = 1 := by
  have hb := op114_pf_quiet_band R P hQ p (by omega)
  have hb1 := op114_pf_quiet_band R P hQ (p+1) hp
  rw [op114_ph_quiet_rowDet_eq R P hQ hp]
  exact (op114_ph_bit_det_table (carry4 R p) (digit3 R p) (digit3 R (p+1)) hb.1 hb.2 hb1.2).2.2.2

/-- **LAW 2 (the move table decides the determinant).**  `0` iff `C_p * d_{p+1} = d_p`;
`1` iff the three-row word `(C_p, d_p, d_{p+1})` is `101`; `-1` iff `d_p = 1` and the word is not `111`. -/
theorem op114_ph_quiet_rowDet_table (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) {p : Nat} (hp : p + 1 ≤ P) :
    (op114_ph_rowDet R p = 0 ↔ carry4 R p * digit3 R (p+1) = digit3 R p) ∧
    (op114_ph_rowDet R p = 1 ↔ carry4 R p = 1 ∧ digit3 R p = 0 ∧ digit3 R (p+1) = 1) ∧
    (op114_ph_rowDet R p = -1 ↔ digit3 R p = 1 ∧ ¬ (carry4 R p = 1 ∧ digit3 R (p+1) = 1)) := by
  have hb := op114_pf_quiet_band R P hQ p (by omega)
  have hb1 := op114_pf_quiet_band R P hQ (p+1) hp
  rw [op114_ph_quiet_rowDet_eq R P hQ hp]
  have h := op114_ph_bit_det_table (carry4 R p) (digit3 R p) (digit3 R (p+1)) hb.1 hb.2 hb1.2
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-! ## 3. The kernel of the determinant on the four-cell band -/

/-- **LAW 3 (KERNEL).**  For cells of the four-cell quiet band `(0,0), (1,0), (0,1), (1,1)` the
determinant vanishes exactly for equal cells and for pairs through the origin `(0,0)`.  Any two
distinct band cells neither of which is the origin form a unimodular pair (determinant `-1` or `1`). -/
theorem op114_ph_quiet_cell_kernel (C d C' d' : Nat) (hC : C ≤ 1) (hd : d ≤ 1) (hC' : C' ≤ 1) (hd' : d' ≤ 1) :
    op114_ph_cellDet C d C' d' = 0 ↔
      ((C = C' ∧ d = d') ∨ (C = 0 ∧ d = 0) ∨ (C' = 0 ∧ d' = 0)) := by
  rcases (by omega : C = 0 ∨ C = 1) with a | a <;> rcases (by omega : d = 0 ∨ d = 1) with b | b <;>
    rcases (by omega : C' = 0 ∨ C' = 1) with c | c <;> rcases (by omega : d' = 0 ∨ d' = 1) with e | e <;>
    rw [a, b, c, e] <;> unfold op114_ph_cellDet <;> omega

/-- **LAW 3' (kernel on a quiet history).**  On the quiet band the row determinant vanishes exactly at
the three-row words `000`, `100` and `111`: the cell is the origin, or the cell is `(1, 0)` and the
next digit is `0`, or the word is constant `1`. -/
theorem op114_ph_quiet_rowDet_kernel (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) {p : Nat} (hp : p + 1 ≤ P) :
    op114_ph_rowDet R p = 0 ↔
      ((carry4 R p = 0 ∧ digit3 R p = 0) ∨
       (carry4 R p = 1 ∧ digit3 R p = 0 ∧ digit3 R (p+1) = 0) ∨
       (carry4 R p = 1 ∧ digit3 R p = 1 ∧ digit3 R (p+1) = 1)) := by
  have hb := op114_pf_quiet_band R P hQ p (by omega)
  have hb1 := op114_pf_quiet_band R P hQ (p+1) hp
  rw [op114_ph_quiet_rowDet_eq R P hQ hp]
  exact Iff.trans (op114_ph_bit_det_table (carry4 R p) (digit3 R p) (digit3 R (p+1)) hb.1 hb.2 hb1.2).1
    (op114_ph_bit_kernel (carry4 R p) (digit3 R p) (digit3 R (p+1)) hb.1 hb.2 hb1.2)

/-! ## 4. Surplus laws -/

/-- **LAW 4 (SURPLUS UPPER BOUND).**  On a quiet prefix `0..P` (`P ≥ 1`) the determinant surplus
plus the two lowest digits is at most the top digit `d_P ≤ 1`.  (Proof: the `p = 0` term is `-d_0`
and the term at `p ≥ 1` is `d_{p-1} d_{p+1} - d_p ≤ d_{p+1} - d_p`; the sums telescope.) -/
theorem op114_ph_surplus_upper (R : Nat) {P : Nat} (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) (hP : 1 ≤ P) :
    op114_ph_detSum R P + digit3 R 0 + digit3 R 1 ≤ digit3 R P := by
  have base : (∀ q, q ≤ 1 → digit3 R q ≠ 2) →
      op114_ph_detSum R 1 + digit3 R 0 + digit3 R 1 ≤ digit3 R 1 := by
    intro hQ1
    have hb0 := op114_pf_quiet_band R 1 hQ1 0 (Nat.zero_le _)
    have hm := op114_pf_quiet_carry_is_previous_digit R 1 hQ1 0 (by omega)
    rw [op114_ph_detSum_succ, op114_ph_detSum_zero, op114_ph_rowDet, op114_ph_cellDet,
      op114_pf_carry4_zero, hm]
    rcases (by omega : digit3 R 0 = 0 ∨ digit3 R 0 = 1) with e | e <;> rw [e] <;> omega
  have main : ∀ N, 1 ≤ N → (∀ q, q ≤ N → digit3 R q ≠ 2) →
      op114_ph_detSum R N + digit3 R 0 + digit3 R 1 ≤ digit3 R N := by
    intro N
    induction N with
    | zero => intro h; omega
    | succ N ihN =>
      intro hN hQN
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · subst h0
        rw [Nat.zero_add]
        rw [Nat.zero_add] at hQN
        exact base hQN
      · have hqN : ∀ q, q ≤ N → digit3 R q ≠ 2 := fun q hq => hQN q (by omega)
        have ih := ihN (by omega) hqN
        have hbm : carry4 R (N+1) = digit3 R N :=
          op114_pf_quiet_carry_is_previous_digit R (N+1) hQN N (Nat.lt_succ_self _)
        have hbm1 : carry4 R N = digit3 R (N-1) := by
          have h := op114_pf_quiet_carry_is_previous_digit R (N+1) hQN (N-1) (by omega)
          rw [Nat.sub_add_cancel hpos] at h
          exact h
        have hbp := op114_pf_quiet_band R (N+1) hQN (N-1) (by omega)
        have hbN := op114_pf_quiet_band R (N+1) hQN N (by omega)
        have hbN1 := op114_pf_quiet_band R (N+1) hQN (N+1) (Nat.le_refl _)
        rw [op114_ph_detSum_succ, op114_ph_rowDet, op114_ph_cellDet, hbm1, hbm]
        rcases (by omega : digit3 R (N-1) = 0 ∨ digit3 R (N-1) = 1) with x | x <;>
          rcases (by omega : digit3 R N = 0 ∨ digit3 R N = 1) with y | y <;>
          rcases (by omega : digit3 R (N+1) = 0 ∨ digit3 R (N+1) = 1) with z | z <;>
          rw [x, y, z] <;> omega
  exact main P hP hQ

/-- **LAW 4' (ABSOLUTE BOUND BY THE NUMBER OF ROWS).**  The surplus of the block `0..P` lies between
`-P` and `P`: every row determinant is a unit or zero (Law 1). -/
theorem op114_ph_surplus_abs (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) :
    -(P : Int) ≤ op114_ph_detSum R P ∧ op114_ph_detSum R P ≤ (P : Int) := by
  revert hQ
  induction P with
  | zero => intro _; rw [op114_ph_detSum_zero]; omega
  | succ P ih =>
    intro hQ
    have hq : ∀ q, q ≤ P → digit3 R q ≠ 2 := fun q hq => hQ q (by omega)
    have h := ih hq
    have hu := op114_ph_quiet_rowDet_unit R (P+1) hQ (Nat.le_refl _)
    rw [op114_ph_detSum_succ]
    omega

/-- **LAW 4'' (POWER FORM: NO SURPLUS).**  For a power of four (digit 0 is `1`,
`pow4_binary_initial_state`) the determinant surplus of every quiet block `0..P` is at most `0`:
`detSum + d_1 ≤ d_P ≤ 1`. -/
theorem op114_ph_power_surplus (K P : Nat) (hQ : ∀ q, q ≤ P → digit3 (4^K) q ≠ 2) (hP : 1 ≤ P) :
    op114_ph_detSum (4^K) P + digit3 (4^K) 1 ≤ digit3 (4^K) P ∧ op114_ph_detSum (4^K) P ≤ 0 := by
  have h0 : digit3 (4^K) 0 = 1 := by
    rw [op114_pf_digit3_eq_direct]
    exact (GSTFourPowerDirectAdditionCarry.pow4_binary_initial_state K).1
  have hu := op114_ph_surplus_upper (4^K) hQ hP
  have hb := op114_pf_quiet_band (4^K) P hQ P (Nat.le_refl _)
  omega

/-! ## 5. The exit row: the first forbidden determinant -/

/-- Exit table for bits. -/
theorem op114_ph_exit_table (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    ((2 : Int) * a - b = -1 ∨ (2 : Int) * a - b = 0 ∨ (2 : Int) * a - b = 1 ∨ (2 : Int) * a - b = 2) ∧
    ((2 : Int) * a - b = 2 ↔ a = 1 ∧ b = 0) ∧
    (b = 0 ↔ (2 : Int) * a - b = 0 ∨ (2 : Int) * a - b = 2) ∧
    (b = 1 ↔ (2 : Int) * a - b = -1 ∨ (2 : Int) * a - b = 1) := by
  rcases (by omega : a = 0 ∨ a = 1) with x | x <;> rcases (by omega : b = 0 ∨ b = 1) with y | y <;>
    rw [x, y] <;> omega

/-- **LAW 5 (EXIT ROW; PARITY OF THE FIRST DIGIT TWO).**  Let the first row of `R` with digit two be
`p + 2` (so `p + 1` is the last quiet row).  The determinant of the last quiet pair
`(v_{p+1}, v_{p+2})` is `2 d_p - d_{p+1}`, one of `-1, 0, 1, 2`: the value `2` — the first determinant
that is not a unit or zero — occurs exactly when the exit cell `(1, 0)` sits at row `p + 1`; the first
digit-two cell is SURVIVE (`HappyCell`) exactly when this determinant is even (`0` or `2`) and DESTROY
(carry one) exactly when it is odd (`-1` or `1`). -/
theorem op114_ph_exit_det (R p : Nat) (hf : digit3 R (p+2) = 2) (hbelow : ∀ q, q < p+2 → digit3 R q ≠ 2) :
    op114_ph_rowDet R (p+1) = 2 * (digit3 R p : Int) - (digit3 R (p+1) : Int) ∧
    (op114_ph_rowDet R (p+1) = -1 ∨ op114_ph_rowDet R (p+1) = 0 ∨
      op114_ph_rowDet R (p+1) = 1 ∨ op114_ph_rowDet R (p+1) = 2) ∧
    (op114_ph_rowDet R (p+1) = 2 ↔ carry4 R (p+1) = 1 ∧ digit3 R (p+1) = 0) ∧
    (HappyCell (carry4 R (p+2)) (digit3 R (p+2)) ↔
      (op114_ph_rowDet R (p+1) = 0 ∨ op114_ph_rowDet R (p+1) = 2)) ∧
    (carry4 R (p+2) = 1 ↔ (op114_ph_rowDet R (p+1) = -1 ∨ op114_ph_rowDet R (p+1) = 1)) := by
  have hQ : ∀ q, q ≤ p + 1 → digit3 R q ≠ 2 := fun q hq => hbelow q (by omega)
  have hcf : carry4 R (p+2) = digit3 R (p+1) := by
    have h := (op114_pf_first_two_carry R (p+2) hf hbelow).2 (by omega)
    rw [show p + 2 - 1 = p + 1 from by omega] at h
    exact h
  have hcfb : carry4 R (p+2) ≤ 1 := (op114_pf_first_two_carry R (p+2) hf hbelow).1
  have hbm : carry4 R (p+1) = digit3 R p := op114_pf_quiet_carry_is_previous_digit R (p+1) hQ p (by omega)
  have hbp := op114_pf_quiet_band R (p+1) hQ p (by omega)
  have hb1 := op114_pf_quiet_band R (p+1) hQ (p+1) (Nat.le_refl _)
  have heq : op114_ph_rowDet R (p+1) = 2 * (digit3 R p : Int) - (digit3 R (p+1) : Int) := by
    unfold op114_ph_rowDet op114_ph_cellDet
    rw [hf, hcf, hbm]
    rcases (by omega : digit3 R (p+1) = 0 ∨ digit3 R (p+1) = 1) with e | e <;> rw [e] <;> omega
  have ht := op114_ph_exit_table (digit3 R p) (digit3 R (p+1)) hbp.2 hb1.2
  rw [← heq] at ht
  refine ⟨heq, ht.1, ?_, ?_, ?_⟩
  · constructor
    · intro h2
      have hk := (ht.2.1).1 h2
      rw [hbm]
      exact ⟨by omega, hk.2⟩
    · intro ⟨c1, e0⟩
      rw [hbm] at c1
      exact (ht.2.1).2 ⟨by omega, by omega⟩
  · unfold HappyCell
    constructor
    · intro hc
      have hz : carry4 R (p+2) = 0 := by
        rcases hc.2 with h | h
        · exact h
        · omega
      rw [hcf] at hz
      exact (ht.2.2.1).1 hz
    · intro he
      have hz : digit3 R (p+1) = 0 := (ht.2.2.1).2 he
      rw [hcf]
      exact ⟨hf, Or.inl hz⟩
  · rw [hcf]
    exact ht.2.2.2

/-! ## 6. The cardinal mirror: exact determinant facts (and the failure of the ±1 / SURVIVE law) -/

/-- **LAW 6 (THE CREATE CELL OF MASS 2).**  For every digit-two cell `(x, 2)` the CREATE cell
`(2, 0)` has determinant `4`.  Hence no lift of the cardinal mirror to cells can give determinant
`-1` or `1` at the CREATE cell `(2, 0)`: its mirror image must be a DESTROY cell, `(1, 2)` or `(2, 2)`
(`gst_cell_destroy_iff_massV2S`), and both give `4`. -/
theorem op114_ph_create_two_det_four (x : Nat) : op114_ph_cellDet 2 0 x 2 = 4 := by
  unfold op114_ph_cellDet
  omega

/-- **The signed mirror image of the CREATE cell of mass 2 is a DESTROY cell and the determinant is 4.** -/
theorem op114_ph_mirror_create_mass_two (w : GSTOmegaState) (hC : w.parentCarry = 2) (hD : w.parentDigit = 0) :
    gstOmegaEventOfState w = GSTOmegaEvent.create ∧
      gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.destroy ∧
      op114_ph_cellDet w.parentCarry w.parentDigit (pbMirrorCell w).parentCarry (pbMirrorCell w).parentDigit = 4 := by
  have hout : gstOmegaParentOutputDigit w = 2 := by
    rw [gst_omega_parent_output_digit_eq_cell_outputV2S, hC, hD]
    decide
  have hcreate : gstOmegaEventOfState w = GSTOmegaEvent.create :=
    (gst_omega_event_create_iff_raw w).2 ⟨by omega, hout⟩
  have hm := pbMirrorCell_event w (by omega)
  rw [hcreate] at hm
  refine ⟨hcreate, hm, ?_⟩
  rw [pbMirrorCell_parentCarry, pbMirrorCell_parentDigit, gst_omega_parent_output_digit_eq_cell_outputV2S, hC, hD]
  unfold op114_ph_cellDet gstCellOutputV2S
  omega

/-- **The signed mirror image of the SURVIVE cell of mass 11 is the SURVIVE cell of mass 8 and the
determinant is 6 (not 0).** -/
theorem op114_ph_mirror_survive_mass_eleven (w : GSTOmegaState) (hC : w.parentCarry = 3) (hD : w.parentDigit = 2) :
    gstOmegaEventOfState w = GSTOmegaEvent.survive ∧
      gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.survive ∧
      op114_ph_cellDet w.parentCarry w.parentDigit (pbMirrorCell w).parentCarry (pbMirrorCell w).parentDigit = 6 ∧
      gstCellMassV2S (pbMirrorCell w).parentCarry (pbMirrorCell w).parentDigit = 8 := by
  have hout : gstOmegaParentOutputDigit w = 2 := by
    rw [gst_omega_parent_output_digit_eq_cell_outputV2S, hC, hD]
    decide
  have hsurv : gstOmegaEventOfState w = GSTOmegaEvent.survive :=
    (gst_omega_event_survive_iff_raw w).2 ⟨by omega, hout⟩
  have hm := pbMirrorCell_event w (by omega)
  rw [hsurv] at hm
  refine ⟨hsurv, hm, ?_, ?_⟩
  · rw [pbMirrorCell_parentCarry, pbMirrorCell_parentDigit, gst_omega_parent_output_digit_eq_cell_outputV2S, hC, hD]
    unfold op114_ph_cellDet gstCellOutputV2S
    omega
  · rw [pbMirrorCell_parentCarry, pbMirrorCell_parentDigit, gst_omega_parent_output_digit_eq_cell_outputV2S, hC, hD]
    unfold gstCellOutputV2S gstCellMassV2S
    omega

/-- **The signed mirror image of the inactive cell `(0, 1)` (mass 4) is itself and the determinant is 0.** -/
theorem op114_ph_mirror_neither_mass_four (w : GSTOmegaState) (hC : w.parentCarry = 0) (hD : w.parentDigit = 1) :
    op114_ph_mirrorCarry w.parentCarry = 0 ∧ op114_ph_mirrorDigit w.parentCarry w.parentDigit = 1 ∧
      op114_ph_mirrorDet w.parentCarry w.parentDigit = 0 := by
  rw [hC, hD]
  unfold op114_ph_mirrorDet op114_ph_cellDet op114_ph_mirrorCarry op114_ph_mirrorDigit gstCellOutputV2S
  decide

/-- **LAW 7 (THE SIGNED MIRROR IS LINEAR ON THE BAND).**  On the four-cell quiet band the signed mirror
cell is `(C, d) ↦ (2 * C, C + d)`, a linear map of determinant `2`: it doubles every determinant of
band cells. -/
theorem op114_ph_quiet_mirror_linear (C d : Nat) (hC : C ≤ 1) (hd : d ≤ 1) :
    op114_ph_mirrorCarry C = 2 * C ∧ op114_ph_mirrorDigit C d = C + d ∧
      ∀ C' d' : Nat, C' ≤ 1 → d' ≤ 1 →
        op114_ph_cellDet (op114_ph_mirrorCarry C) (op114_ph_mirrorDigit C d)
          (op114_ph_mirrorCarry C') (op114_ph_mirrorDigit C' d') = 2 * op114_ph_cellDet C d C' d' := by
  have h1 : op114_ph_mirrorCarry C = 2 * C := by
    unfold op114_ph_mirrorCarry
    rcases (by omega : C = 0 ∨ C = 1) with a | a <;> rw [a] <;> omega
  have h2 : op114_ph_mirrorDigit C d = C + d := by
    unfold op114_ph_mirrorDigit gstCellOutputV2S
    rcases (by omega : C = 0 ∨ C = 1) with a | a <;> rcases (by omega : d = 0 ∨ d = 1) with b | b <;>
      rw [a, b] <;> omega
  refine ⟨h1, h2, ?_⟩
  intro C' d' hC' hd'
  have h1' : op114_ph_mirrorCarry C' = 2 * C' := by
    unfold op114_ph_mirrorCarry
    rcases (by omega : C' = 0 ∨ C' = 1) with a | a <;> rw [a] <;> omega
  have h2' : op114_ph_mirrorDigit C' d' = C' + d' := by
    unfold op114_ph_mirrorDigit gstCellOutputV2S
    rcases (by omega : C' = 0 ∨ C' = 1) with a | a <;> rcases (by omega : d' = 0 ∨ d' = 1) with b | b <;>
      rw [a, b] <;> omega
  rw [h1, h2, h1', h2']
  unfold op114_ph_cellDet
  rcases (by omega : C = 0 ∨ C = 1) with a | a <;> rcases (by omega : d = 0 ∨ d = 1) with b | b <;>
    rcases (by omega : C' = 0 ∨ C' = 1) with c | c <;> rcases (by omega : d' = 0 ∨ d' = 1) with e | e <;>
    rw [a, b, c, e] <;> omega

/-- **LAW 7' (kernel against the mirror on the band).**  For a band cell `(C, d)` the determinant of the
cell and its signed mirror image is `C * (C - d)`: it vanishes exactly at the origin, at `(0, 1)` and
at the CREATE cell `(1, 1)` (whose mirror image is the DESTROY cell `(2, 2)`), and it is `1` at `(1, 0)`. -/
theorem op114_ph_quiet_mirror_kernel (C d : Nat) (hC : C ≤ 1) (hd : d ≤ 1) :
    op114_ph_mirrorDet C d = ((C * (C - d) : Nat) : Int) ∧
    (op114_ph_mirrorDet C d = 0 ↔ (C = 0 ∨ (C = 1 ∧ d = 1))) ∧
    (op114_ph_mirrorDet C d = 1 ↔ C = 1 ∧ d = 0) := by
  unfold op114_ph_mirrorDet op114_ph_cellDet op114_ph_mirrorCarry op114_ph_mirrorDigit gstCellOutputV2S
  rcases (by omega : C = 0 ∨ C = 1) with a | a <;> rcases (by omega : d = 0 ∨ d = 1) with b | b <;>
    rw [a, b] <;> omega

/-- The CREATE cell `(1, 1)` of the band: its signed mirror image is the DESTROY cell `(2, 2)`
(mass 10) and the determinant is `0`; the cell `(1, 0)` (inactive) has mirror image `(2, 1)` and
determinant `1`.  So on the band "determinant 0 against the mirror image" is NOT the mirror-fixed set:
the fixed band cells are exactly the carry-zero cells. -/
theorem op114_ph_quiet_mirror_cells :
    (op114_ph_mirrorCarry 1 = 2 ∧ op114_ph_mirrorDigit 1 1 = 2 ∧ op114_ph_mirrorDet 1 1 = 0 ∧
        gstCellMassV2S 2 2 = 10) ∧
      (op114_ph_mirrorCarry 1 = 2 ∧ op114_ph_mirrorDigit 1 0 = 1 ∧ op114_ph_mirrorDet 1 0 = 1) := by
  unfold op114_ph_mirrorDet op114_ph_cellDet op114_ph_mirrorCarry op114_ph_mirrorDigit gstCellOutputV2S gstCellMassV2S
  decide

#print axioms op114_ph_detSum_zero
#print axioms op114_ph_detSum_succ
#print axioms op114_ph_mirror_eq
#print axioms op114_ph_rowDet_eq
#print axioms op114_ph_bit_det_table
#print axioms op114_ph_bit_kernel
#print axioms op114_ph_quiet_rowDet_eq
#print axioms op114_ph_quiet_rowDet_unit
#print axioms op114_ph_quiet_rowDet_table
#print axioms op114_ph_quiet_cell_kernel
#print axioms op114_ph_quiet_rowDet_kernel
#print axioms op114_ph_surplus_upper
#print axioms op114_ph_surplus_abs
#print axioms op114_ph_power_surplus
#print axioms op114_ph_exit_table
#print axioms op114_ph_exit_det
#print axioms op114_ph_create_two_det_four
#print axioms op114_ph_mirror_create_mass_two
#print axioms op114_ph_mirror_survive_mass_eleven
#print axioms op114_ph_mirror_neither_mass_four
#print axioms op114_ph_quiet_mirror_linear
#print axioms op114_ph_quiet_mirror_kernel
#print axioms op114_ph_quiet_mirror_cells
