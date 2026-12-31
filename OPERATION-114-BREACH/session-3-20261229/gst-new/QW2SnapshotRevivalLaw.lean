-- Operation 114, seat QW2 (GST-only law builder: reviving the snapshot-only laws as root modules).
-- Repository mathematics only: ErdosTernary2.lean (the monolith) and the root files it imports transitively
-- (GSTCanonicalSevenAxisBridge: digit3, carry4; GST2DMixedEmergence: outDigit, nextCarry).  This module
-- revives a first batch of the 99 ker07-snapshot laws that exist nowhere in the root of the branch under their
-- own name (inventory: operation-114/lean-map/M8/only99.tsv) by restating each with root names and proving it
-- from ROOT theorems only (ErdosTernary2.lean L-numbers given at each law).  The snapshot vocabulary involved
-- (gstWideCarryS, gstWideDigitS, gstStripQuotientS, gstStripCarryS, gstAffineMulCarryS, GSTDoubleJumpS,
-- GSTSeededHappyS, GSTSeededBadTraceS, gstLocalRotateS, GSTCanonicalOriginEnergyS) is itself part of the root
-- monolith; section 0 records, by `rfl`, that it coincides with the root's digit3 / carry4 / ×4-cell vocabulary.
-- The only two snapshot definitions that have NO root counterpart (the V2 space charge and the five-orbit
-- charge of HandwrittenUSpaceChargeScratch.lean) are re-declared verbatim in section 5 on the root's
-- gstLocalRotateS.
-- Tactics: exact, apply, refine, intro, rw, induction, rcases, constructor, omega, decide on closed numerals.
-- No sorry / admit / axiom / native_decide / set_option.
import ErdosTernary2

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
open GST2DMixedEmergence (outDigit nextCarry)

/-! ## 0. Definitional bridges (all `rfl`: the snapshot and root vocabularies coincide) -/

/-- `digit3` (GSTCanonicalSevenAxisBridge.lean L22) IS the monolith's `gstDigitS` (ErdosTernary2.lean L8993). -/
theorem op114_qw2_digit3_eq_gstDigitS (R p : Nat) : digit3 R p = gstDigitS R p := rfl

/-- `carry4` (GSTCanonicalSevenAxisBridge.lean L25) IS the monolith's `gstCarryS` (ErdosTernary2.lean L8991). -/
theorem op114_qw2_carry4_eq_gstCarryS (R p : Nat) : carry4 R p = gstCarryS R p := rfl

/-- `digit3` IS the snapshot's wide digit `gstWideDigitS` (ErdosTernary2.lean L12899). -/
theorem op114_qw2_digit3_eq_gstWideDigitS (R p : Nat) : digit3 R p = gstWideDigitS R p := rfl

/-- `carry4` IS the wide carry of the multiplier four `gstWideCarryS 4` (ErdosTernary2.lean L12896). -/
theorem op114_qw2_carry4_eq_gstWideCarryS_four (R p : Nat) : carry4 R p = gstWideCarryS 4 R p := rfl

/-- The seed-zero affine carry `gstAffineMulCarryS 4 0` (ErdosTernary2.lean L8997) IS `carry4`
(not `rfl`: `0 + x` is propositional for `Nat.add`). -/
theorem op114_qw2_affine_carry_zero_eq_carry4 (T p : Nat) : gstAffineMulCarryS 4 0 T p = carry4 T p := by
  unfold gstAffineMulCarryS carry4
  rw [Nat.zero_add]

/-- The snapshot's strip quotient `gstStripQuotientS (R % 3^p) (3^p) i` (ErdosTernary2.lean L12464) IS the
wide carry of the physical multiplier `4^i` (ErdosTernary2.lean L12896). -/
theorem op114_qw2_strip_quotient_eq_wide_carry (R p i : Nat) :
    gstStripQuotientS (R % 3^p) (3^p) i = gstWideCarryS (4^i) R p := rfl

/-- The local five-rotation `gstLocalRotateS` (ErdosTernary2.lean L12216) IS the root's ×4 carry cell
`(nextCarry, outDigit)` (GST2DMixedEmergence.lean L23, L20) read as a pair. -/
theorem op114_qw2_local_rotate_eq_cell (C d : Nat) :
    gstLocalRotateS (C, d) = (nextCarry C d, outDigit C d) := rfl

/-- The seeded Happy Gate `GSTSeededHappyS` (ErdosTernary2.lean L14068) IS the snapshot's
"digit two at a carry 0 or 3" gate. -/
theorem op114_qw2_seeded_happy_iff_raw (D X j : Nat) :
    GSTSeededHappyS D X j ↔
      (gstDigitS X j = 2 ∧ (gstAffineMulCarryS 4 D X j = 0 ∨ gstAffineMulCarryS 4 D X j = 3)) := Iff.rfl

/-! ## 1. The strip quotient laws (snapshot GSTPhaseCrossingCarrierScratch.lean L39–L185, eight laws) -/

/-- **STRIP QUOTIENT = WIDE CARRY.**  Revives `gst_power_wide_carry_is_strip_quotientS`: the wide carry of the
physical multiplier `4^i` is definitionally the quotient produced by multiplying the lower `p`-digit residue of
`R` by `4^i`. -/
theorem op114_qw2_power_wide_carry_is_strip_quotient (R p i : Nat) :
    gstWideCarryS (4^i) R p = gstStripQuotientS (R % 3^p) (3^p) i := rfl

/-- **POWERS OF FOUR ARE ONE MODULO THREE.**  Revives `gst_four_pow_mod_threeS` (snapshot L46) with the
snapshot's own induction, which needs no tactic beyond `rw` (the root already has it as
`gst_pow4_mod3_oneS`, ErdosTernary2.lean L12387). -/
theorem op114_qw2_four_pow_mod_three (i : Nat) : 4^i % 3 = 1 := by
  induction i with
  | zero => rw [Nat.pow_zero]
  | succ i ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- The revived law and the root law `gst_pow4_mod3_oneS` are the same statement. -/
theorem op114_qw2_four_pow_mod_three_eq_root (i : Nat) :
    op114_qw2_four_pow_mod_three i = gst_pow4_mod3_oneS i := rfl

/-- **ONE HORIZONTAL STEP OF THE STRIP QUOTIENT.**  Revives `gst_power_strip_quotient_stepS`: one more
physical power-of-four column appends the next horizontal carry as a base-4 digit.  Root source:
`gst_strip_quotient_succS` (ErdosTernary2.lean L12471). -/
theorem op114_qw2_power_strip_quotient_step (R p i : Nat) :
    gstStripQuotientS (R % 3^p) (3^p) (i+1) =
      4 * gstStripQuotientS (R % 3^p) (3^p) i + gstStripCarryS (R % 3^p) (3^p) i :=
  gst_strip_quotient_succS (R % 3^p) (3^p) i (Nat.pow_pos (by decide))

/-- **ROW TRANSPORT ACROSS i POWER-OF-FOUR COLUMNS.**  Revives `gst_power_strip_digit_transportS`: the
`p`-th ternary digit of `4^i * R` is the initial digit of `R` plus the accumulated strip quotient, modulo
three.  Root source: `gst_wide_output_digit_exactS` (ErdosTernary2.lean L12939) and the powers-of-four law. -/
theorem op114_qw2_power_strip_digit_transport (R p i : Nat) :
    gstWideDigitS (4^i * R) p =
      (gstStripQuotientS (R % 3^p) (3^p) i + gstWideDigitS R p) % 3 := by
  have hout := gst_wide_output_digit_exactS (4^i) R p
  rw [op114_qw2_power_wide_carry_is_strip_quotient] at hout
  have hd : gstWideDigitS R p < 3 := Nat.mod_lt _ (by decide)
  have h4 : 4^i % 3 = 1 := op114_qw2_four_pow_mod_three i
  have hmul : (4^i * gstWideDigitS R p) % 3 = gstWideDigitS R p := by
    rw [Nat.mul_mod, h4, Nat.one_mul, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hd
  have hnorm :
      (gstStripQuotientS (R % 3^p) (3^p) i + 4^i * gstWideDigitS R p) % 3 =
        (gstStripQuotientS (R % 3^p) (3^p) i + gstWideDigitS R p) % 3 := by
    rw [Nat.add_mod (gstStripQuotientS (R % 3^p) (3^p) i) (4^i * gstWideDigitS R p) 3, hmul,
      Nat.add_mod (gstStripQuotientS (R % 3^p) (3^p) i) (gstWideDigitS R p) 3, Nat.mod_eq_of_lt hd]
  exact hout.trans hnorm

/-- The same law in pure root names (`digit3`, wide carry of `4^i`). -/
theorem op114_qw2_power_strip_digit_transport_root (R p i : Nat) :
    digit3 (4^i * R) p = (gstWideCarryS (4^i) R p + digit3 R p) % 3 :=
  op114_qw2_power_strip_digit_transport R p i

/-- **A ROW THAT STARTS WITH DIGIT TWO.**  Revives `gst_power_strip_digit_from_twoS`: every later physical
power column carries digit `(Q_i + 2) % 3` at that row, controlled by the strip quotient alone. -/
theorem op114_qw2_power_strip_digit_from_two (R p i : Nat) (h2 : gstWideDigitS R p = 2) :
    gstWideDigitS (4^i * R) p = (gstStripQuotientS (R % 3^p) (3^p) i + 2) % 3 := by
  rw [op114_qw2_power_strip_digit_transport, h2]

/-- **ZERO QUOTIENT EXPOSES THE TWO.**  Revives `gst_power_strip_digit_two_of_quotient_mod_three_zeroS`. -/
theorem op114_qw2_power_strip_digit_two_of_quotient_mod_three_zero (R p i : Nat)
    (h2 : gstWideDigitS R p = 2) (hQ : gstStripQuotientS (R % 3^p) (3^p) i % 3 = 0) :
    gstWideDigitS (4^i * R) p = 2 := by
  rw [op114_qw2_power_strip_digit_from_two R p i h2, Nat.add_mod, hQ]

/-- Arithmetic core of the next law: `(Q + 2) % 3 = 2` forces `Q % 3 = 0`. -/
theorem op114_qw2_add_two_mod_three (Q : Nat) (h : (Q + 2) % 3 = 2) : Q % 3 = 0 := by
  have hlt : Q % 3 < 3 := Nat.mod_lt _ (by decide)
  have h2 : 2 % 3 = 2 := rfl
  rw [Nat.add_mod, h2] at h
  omega

/-- **THE 22-WORD CRITERION OF A STRIP ROW.**  Revives `gst_power_strip_digit_two_iff_quotient_mod_three_zeroS`:
at a row whose digit is two, a later physical power column `4^i` has digit two at the same row exactly when the
accumulated strip quotient vanishes modulo three. -/
theorem op114_qw2_power_strip_digit_two_iff_quotient_mod_three_zero (R p i : Nat)
    (h2 : gstWideDigitS R p = 2) :
    gstWideDigitS (4^i * R) p = 2 ↔ gstStripQuotientS (R % 3^p) (3^p) i % 3 = 0 := by
  constructor
  · intro hdigit
    rw [op114_qw2_power_strip_digit_from_two R p i h2] at hdigit
    exact op114_qw2_add_two_mod_three _ hdigit
  · intro hQ
    exact op114_qw2_power_strip_digit_two_of_quotient_mod_three_zero R p i h2 hQ

/-- Arithmetic core of the pair law: `(4 * Q + C) % 3 = 0` with `Q % 3 = 0` forces `C ∈ {0, 3}`. -/
theorem op114_qw2_quot_carry_mod_three (Q C : Nat) (hC : C < 4) (hQ : Q % 3 = 0)
    (h : (4 * Q + C) % 3 = 0) : C = 0 ∨ C = 3 := by
  have hlt : C % 3 < 3 := Nat.mod_lt _ (by decide)
  have h4 : (4 * Q) % 3 = 0 := by
    rw [Nat.mul_mod, hQ]
  rw [Nat.add_mod, h4] at h
  omega

/-- Arithmetic core of the pair law, converse: `Q % 3 = 0` and `C ∈ {0, 3}` give `(4 * Q + C) % 3 = 0`. -/
theorem op114_qw2_quot_carry_mod_three_converse (Q C : Nat) (hQ : Q % 3 = 0)
    (hC : C = 0 ∨ C = 3) : (4 * Q + C) % 3 = 0 := by
  have h4 : (4 * Q) % 3 = 0 := by
    rw [Nat.mul_mod, hQ]
  rw [Nat.add_mod, h4]
  rcases hC with h0 | h3
  · rw [h0]
  · rw [h3]

/-- **PHYSICAL SURVIVE PAIR.**  Revives `gst_power_strip_survive_pair_iffS`: the digit two of a row starting
with two survives across the two consecutive power columns `i` and `i+1` exactly when the accumulated strip
quotient is zero modulo three and the next horizontal carry is `0` or `3`. -/
theorem op114_qw2_power_strip_survive_pair_iff (R p i : Nat) (h2 : gstWideDigitS R p = 2) :
    (gstWideDigitS (4^i * R) p = 2 ∧ gstWideDigitS (4^(i+1) * R) p = 2) ↔
      (gstStripQuotientS (R % 3^p) (3^p) i % 3 = 0 ∧
        (gstStripCarryS (R % 3^p) (3^p) i = 0 ∨ gstStripCarryS (R % 3^p) (3^p) i = 3)) := by
  have hstep := op114_qw2_power_strip_quotient_step R p i
  have hClt := gst_strip_carry_lt_fourS (R % 3^p) (3^p) i (Nat.pow_pos (by decide))
  rw [op114_qw2_power_strip_digit_two_iff_quotient_mod_three_zero R p i h2,
    op114_qw2_power_strip_digit_two_iff_quotient_mod_three_zero R p (i+1) h2]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    rw [hstep] at h2
    exact ⟨h1, op114_qw2_quot_carry_mod_three _ _ hClt h1 h2⟩
  · intro h
    refine ⟨h.1, ?_⟩
    rw [hstep]
    exact op114_qw2_quot_carry_mod_three_converse _ _ h.1 h.2

/-! ## 2. Rectangle conservation and the vertical correction handoff
(snapshot GSTPhaseCrossingTransferScratch.lean L36–L109) -/

/-- **THE COMMUTING SQUARE OF WIDE CARRIES (the rectangle `R → 4R → 4^N·4R`, `R → 4^N·R → 4·4^N·R`).**
Revives `gst_power_wide_carry_commuting_squareS`: the wide carry of `4^N` on the child `4 * R` plus `4^N` times
the ×4 carry of `R` equals the ×4 carry of `4^N * R` plus four times the wide carry of `4^N` on `R`.
Root source: `gst_seeded_shared_information_equationS` (ErdosTernary2.lean L13500) at seeds zero. -/
theorem op114_qw2_power_wide_carry_commuting_square (N R p : Nat) :
    gstWideCarryS (4^N) (4*R) p + 4^N * gstWideCarryS 4 R p =
      gstWideCarryS 4 (4^N*R) p + 4 * gstWideCarryS (4^N) R p := by
  have hcommute : 0 + 4^N * (0 + 4*R) = 0 + 4 * (0 + 4^N*R) := by
    rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add, ← Nat.mul_assoc, Nat.mul_comm (4^N) 4,
      Nat.mul_assoc]
  have h := gst_seeded_shared_information_equationS (4^N) 0 0 0 0 R p hcommute
  unfold gstAffineMulCarryS at h
  simp only [Nat.zero_add] at h
  exact h

/-- The commuting square in mixed root names: `carry4` for the multiplier four. -/
theorem op114_qw2_power_wide_carry_commuting_square_root (N R p : Nat) :
    gstWideCarryS (4^N) (4*R) p + 4^N * carry4 R p =
      carry4 (4^N*R) p + 4 * gstWideCarryS (4^N) R p :=
  op114_qw2_power_wide_carry_commuting_square N R p

/-- **THE CORRECTION COORDINATE OBEYS THE VERTICAL CARRY LAW.**  Revives `gst_power_wide_correction_forwardS`.
Root source: `gst_wide_carry_forward_exactS` (ErdosTernary2.lean L12903). -/
theorem op114_qw2_power_wide_correction_forward (N R p : Nat) :
    gstWideCarryS (4^N) R (p+1) = (gstWideCarryS (4^N) R p + 4^N * gstWideDigitS R p) / 3 :=
  gst_wide_carry_forward_exactS (4^N) R p

/-- **COMMON TWO CROSSES THE SAME ROW IFF BOTH CORRECTIONS VANISH.**  Revives
`gst_power_common_two_crosses_same_row_iffS`: if the child pair `R, 4R` shares digit two at row `p`, the phase
pair `4^N R, 4^N (4R)` shares digit two at that row exactly when both correction carries are zero mod three. -/
theorem op114_qw2_power_common_two_crosses_same_row_iff (N R p : Nat)
    (hchild : gstWideDigitS R p = 2 ∧ gstWideDigitS (4*R) p = 2) :
    (gstWideDigitS (4^N*R) p = 2 ∧ gstWideDigitS (4^N*(4*R)) p = 2) ↔
      (gstWideCarryS (4^N) R p % 3 = 0 ∧ gstWideCarryS (4^N) (4*R) p % 3 = 0) := by
  rw [op114_qw2_power_strip_digit_two_iff_quotient_mod_three_zero R p N hchild.1,
    op114_qw2_power_strip_digit_two_iff_quotient_mod_three_zero (4*R) p N hchild.2,
    ← op114_qw2_power_wide_carry_is_strip_quotient R p N,
    ← op114_qw2_power_wide_carry_is_strip_quotient (4*R) p N]

/-- **BOTH CORRECTIONS RECEIVE THE SAME +2·4^N PACKET.**  Revives `gst_power_common_two_corrections_forwardS`:
at a child common-two row both correction coordinates get the explicit packet `2 * 4^N` before the next cut. -/
theorem op114_qw2_power_common_two_corrections_forward (N R p : Nat)
    (hchild : gstWideDigitS R p = 2 ∧ gstWideDigitS (4*R) p = 2) :
    gstWideCarryS (4^N) R (p+1) = (gstWideCarryS (4^N) R p + 2*4^N) / 3 ∧
      gstWideCarryS (4^N) (4*R) (p+1) = (gstWideCarryS (4^N) (4*R) p + 2*4^N) / 3 := by
  refine ⟨?_, ?_⟩
  · rw [op114_qw2_power_wide_correction_forward, hchild.1, Nat.mul_comm (4^N) 2]
  · rw [op114_qw2_power_wide_correction_forward, hchild.2, Nat.mul_comm (4^N) 2]

/-- **A FAILED SAME-ROW CROSSING LEAVES A LIVE CORRECTION.**  Revives
`gst_power_common_two_failed_same_row_has_live_correctionS`. -/
theorem op114_qw2_power_common_two_failed_same_row_has_live_correction (N R p : Nat)
    (hchild : gstWideDigitS R p = 2 ∧ gstWideDigitS (4*R) p = 2)
    (hfail : ¬ (gstWideDigitS (4^N*R) p = 2 ∧ gstWideDigitS (4^N*(4*R)) p = 2)) :
    gstWideCarryS (4^N) R p % 3 ≠ 0 ∨ gstWideCarryS (4^N) (4*R) p % 3 ≠ 0 := by
  rcases Nat.eq_zero_or_pos (gstWideCarryS (4^N) R p % 3) with hA0 | hApos
  · rcases Nat.eq_zero_or_pos (gstWideCarryS (4^N) (4*R) p % 3) with hB0 | hBpos
    · exact absurd ((op114_qw2_power_common_two_crosses_same_row_iff N R p hchild).mpr ⟨hA0, hB0⟩) hfail
    · exact Or.inr (Nat.ne_of_gt hBpos)
  · exact Or.inl (Nat.ne_of_gt hApos)

/-- **RECTANGLE CONSERVATION AT ONE ROW (root law, restated).**  `gst_power_four_strip_conservationS`
(ErdosTernary2.lean L12978, attached StripConservationScratch.lean) in root names: for the strip of
`N+1` ordinary ×4 steps, `4^(N+1)·d + C = d' + 3·C'`.  Recorded here so that the rectangle law sits beside
the revived transfer laws (PF already restated the case `N = 0`). -/
theorem op114_qw2_power_four_strip_conservation_root (N R p : Nat) :
    4^(N+1) * digit3 R p + gstWideCarryS (4^(N+1)) R p =
      digit3 (4^(N+1) * R) p + 3 * gstWideCarryS (4^(N+1)) R (p+1) :=
  gst_power_four_strip_conservationS N R p

/-! ## 3. The 22-word Happy Gate laws (snapshot GSTPhaseCrossingScratch.lean L36–L102) -/

/-- **SEED-ZERO CHILD HAPPY GATE = PHYSICAL PHASE-ZERO DOUBLE JUMP.**  Revives
`gst_phase0_seeded_happy_iff_double_jumpS`.  Root sources: `gst_seeded_happy_iff_common_twoS`
(ErdosTernary2.lean L12176) and `gst_phase0_common_two_iff_double_jumpS` (L12344). -/
theorem op114_qw2_phase0_seeded_happy_iff_double_jump (D T E q : Nat) (hD : 3 ≤ D)
    (hE : E = 1 + 3*D*T) :
    (gstDigitS T q = 2 ∧
      (gstAffineMulCarryS 4 0 T q = 0 ∨ gstAffineMulCarryS 4 0 T q = 3)) ↔
      GSTDoubleJumpS (3*D) E q := by
  rw [gst_seeded_happy_iff_common_twoS 0 T q (by decide), Nat.zero_add]
  exact gst_phase0_common_two_iff_double_jumpS D T E q hD hE

/-- The same law through the root's `GSTSeededHappyS` (ErdosTernary2.lean L14068). -/
theorem op114_qw2_phase0_seeded_happy_gate_iff_double_jump (D T E q : Nat) (hD : 3 ≤ D)
    (hE : E = 1 + 3*D*T) :
    GSTSeededHappyS 0 T q ↔ GSTDoubleJumpS (3*D) E q :=
  op114_qw2_phase0_seeded_happy_iff_double_jump D T E q hD hE

/-- **SEED-ONE PARENT HAPPY GATE = PHYSICAL PHASE-ONE DOUBLE JUMP.**  Revives
`gst_phase1_seeded_happy_iff_double_jumpS`.  Root sources: `gst_seeded_happy_iff_common_twoS` (L12176) and
`gst_phase1_common_two_iff_double_jumpS` (ErdosTernary2.lean L12359). -/
theorem op114_qw2_phase1_seeded_happy_iff_double_jump (D H E q : Nat) (hD : 3 ≤ D)
    (hE : E = 1 + D + 3*D*H) :
    (gstDigitS H q = 2 ∧
      (gstAffineMulCarryS 4 1 H q = 0 ∨ gstAffineMulCarryS 4 1 H q = 3)) ↔
      GSTDoubleJumpS (3*D) E q := by
  rw [gst_seeded_happy_iff_common_twoS 1 H q (by decide)]
  exact gst_phase1_common_two_iff_double_jumpS D H E q hD hE

/-- The same law through the root's `GSTSeededHappyS`. -/
theorem op114_qw2_phase1_seeded_happy_gate_iff_double_jump (D H E q : Nat) (hD : 3 ≤ D)
    (hE : E = 1 + D + 3*D*H) :
    GSTSeededHappyS 1 H q ↔ GSTDoubleJumpS (3*D) E q :=
  op114_qw2_phase1_seeded_happy_iff_double_jump D H E q hD hE

/-- **COMPLETE SEED-ONE PARENT BADNESS = NO PHYSICAL PHASE-ONE DOUBLE JUMP.**  Revives
`gst_phase1_seeded_bad_iff_no_double_jumpS`.  Root source: `gst_seeded_bad_iff_no_common_twoS` (L12199). -/
theorem op114_qw2_phase1_seeded_bad_iff_no_double_jump (D H E : Nat) (hD : 3 ≤ D)
    (hE : E = 1 + D + 3*D*H) :
    GSTSeededBadTraceS 1 H ↔ ∀ q, ¬ GSTDoubleJumpS (3*D) E q := by
  constructor
  · intro hbad q hjump
    have hcommon := (gst_phase1_common_two_iff_double_jumpS D H E q hD hE).mpr hjump
    exact (gst_seeded_bad_iff_no_common_twoS 1 H (by decide)).1 hbad q hcommon
  · intro hno
    apply (gst_seeded_bad_iff_no_common_twoS 1 H (by decide)).2
    intro q hcommon
    have hjump := (gst_phase1_common_two_iff_double_jumpS D H E q hD hE).mp hcommon
    exact hno q hjump

/-- **A CERTIFIED CHILD GATE PLUS THE CROSSING PROPERTY CONTRADICTS A BAD PARENT.**  Revives
`gst_physical_crossing_contradicts_parent_badS` with the snapshot's `GSTPhysicalPhaseCrossingS D T H E0 E1`
(E0 has a double jump → E1 has a double jump) inlined as the hypothesis `hcross`. -/
theorem op114_qw2_physical_crossing_contradicts_parent_bad (D T H E0 E1 q0 : Nat)
    (hD : 3 ≤ D) (hE0 : E0 = 1 + 3*D*T) (hE1 : E1 = 1 + D + 3*D*H)
    (hcross : (∃ q, GSTDoubleJumpS (3*D) E0 q) → ∃ q, GSTDoubleJumpS (3*D) E1 q)
    (hchild : gstDigitS T q0 = 2 ∧
      (gstAffineMulCarryS 4 0 T q0 = 0 ∨ gstAffineMulCarryS 4 0 T q0 = 3))
    (hparentBad : GSTSeededBadTraceS 1 H) : False := by
  have h0 : GSTDoubleJumpS (3*D) E0 q0 :=
    (op114_qw2_phase0_seeded_happy_iff_double_jump D T E0 q0 hD hE0).1 hchild
  obtain ⟨q1, h1⟩ := hcross ⟨q0, h0⟩
  exact (op114_qw2_phase1_seeded_bad_iff_no_double_jump D H E1 hD hE1).1 hparentBad q1 h1

/-! ## 3b. The synchronizer word 12102 (snapshot SynchronizerScratch.lean L24–L100) -/

/-- The snapshot's synchronizer step `gstSyncStepS` (SynchronizerScratch.lean L24) IS the root's ×4 step
`gstStepCarryS` (ErdosTernary2.lean L8995) and the ×4 cell's next carry (GST2DMixedEmergence.lean L23). -/
theorem op114_qw2_step_carry_eq_nextCarry (C d : Nat) : gstStepCarryS C d = nextCarry C d := rfl

/-- The snapshot's `gstSyncHappyS` (SynchronizerScratch.lean L26) IS the root's `HappyCell`
(GSTU2DEventTransport.lean L11). -/
theorem op114_qw2_happy_cell_iff_raw (C d : Nat) : HappyCell C d ↔ (d = 2 ∧ (C = 0 ∨ C = 3)) := Iff.rfl

/-- **THE PREFIX 1210 RESETS EVERY LEGAL CARRY TO NULL.**  Revives `gst_word_1210_resetsS`. -/
theorem op114_qw2_word_1210_resets (C : Nat) (hC : C < 4) :
    nextCarry (nextCarry (nextCarry (nextCarry C 1) 2) 1) 0 = 0 := by
  have hcases : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · subst C; decide
  · subst C; decide
  · subst C; decide
  · subst C; decide

/-- The word 12102 is a universal Happy synchronizer: its final digit 2 is read in the NULL carry. -/
theorem op114_qw2_word_12102_synchronizes (C : Nat) (hC : C < 4) :
    HappyCell (nextCarry (nextCarry (nextCarry (nextCarry C 1) 2) 1) 0) 2 :=
  ⟨rfl, Or.inl (op114_qw2_word_1210_resets C hC)⟩

/-- **A BAD TRACE CANNOT CONTAIN THE WORD 12102.**  Revives `gst_bad_trace_forbids_12102S`: along any trace
whose carry follows the ×4 step law, four consecutive digits 1,2,1,0 followed by 2 force a Happy cell. -/
theorem op114_qw2_bad_trace_forbids_12102 (carryAt digitAt : Nat → Nat) (p : Nat)
    (hC : carryAt p < 4) (hstep : ∀ j, carryAt (j+1) = nextCarry (carryAt j) (digitAt j))
    (hbad : ∀ j, ¬ HappyCell (carryAt j) (digitAt j))
    (h0 : digitAt p = 1) (h1 : digitAt (p+1) = 2) (h2 : digitAt (p+2) = 1)
    (h3 : digitAt (p+3) = 0) (h4 : digitAt (p+4) = 2) : False := by
  have s0 := hstep p
  have s1 := hstep (p+1)
  have s2 := hstep (p+2)
  have s3 := hstep (p+3)
  rw [h0] at s0
  rw [h1] at s1
  rw [h2] at s2
  rw [h3] at s3
  rw [s0] at s1
  rw [s1] at s2
  rw [s2] at s3
  rw [op114_qw2_word_1210_resets (carryAt p) hC] at s3
  have hb : ¬ (digitAt (p+4) = 2 ∧ (carryAt (p+4) = 0 ∨ carryAt (p+4) = 3)) := hbad (p+4)
  exact hb ⟨h4, Or.inl s3⟩

/-! ## 4. The level-one constant 455 = 121212₃ (snapshot HandwrittenKernelCanonicalLevelOneScratch.lean) -/

/-- **THE LEVEL-ONE NAVIGATION QUOTIENT IS 455.**  Revives `gst_level_one_Q2_eq_455S` from the root
definition `GSTCanonicalOriginEnergyS` (ErdosTernary2.lean L8861) by exact integer arithmetic (the root
already has the same theorem as `gst_canonical_Q_one_two_eq_455S`, L9699). -/
theorem op114_qw2_level_one_Q2_eq_455 (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) :
    Q 1 2 = 455 := by
  have h := hQ 1 2 (by decide)
  have h1 : (4:Nat)^(3^1*2) = 4096 := by decide
  have h2 : (3:Nat)^(1+1) = 9 := by decide
  rw [h1, h2] at h
  omega

/-- **455 IS THE ALTERNATING TERNARY WORD 121212.**  Revives `gst_level_one_Q2_ternary_121212S` (LSB-first
digit expansion 2,1,2,1,2,1). -/
theorem op114_qw2_level_one_Q2_ternary_121212 (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) :
    Q 1 2 = 2*3^0 + 1*3^1 + 2*3^2 + 1*3^3 + 2*3^4 + 1*3^5 :=
  (op114_qw2_level_one_Q2_eq_455 Q hQ).trans (by decide)

/-- **THE LEVEL-ONE UNIT IS SEVEN.**  Revives `gst_level_one_Q1_eq_7S`. -/
theorem op114_qw2_level_one_Q1_eq_7 (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) :
    Q 1 1 = 7 := by
  have h := hQ 1 1 (by decide)
  have h1 : (4:Nat)^(3^1*1) = 64 := by decide
  have h2 : (3:Nat)^(1+1) = 9 := by decide
  rw [h1, h2] at h
  omega

/-- **THE FORCED PREFIX-ONE TAIL COORDINATE IS 2** (`gst_level_one_z_eq_2S`). -/
theorem op114_qw2_level_one_z_eq_2 (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) (z1 : Nat)
    (hz : Q 1 1 = 1 + 3*z1) : z1 = 2 := by
  rw [op114_qw2_level_one_Q1_eq_7 Q hQ] at hz
  omega

/-- **THE CANONICAL FACTOR OF 455 IN THE UNIT 7** (`gst_level_one_455_canonical_factorS`). -/
theorem op114_qw2_level_one_455_canonical_factor (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) :
    Q 1 2 = Q 1 1 * (Q 1 1 - 2) * (2*Q 1 1 - 1) := by
  rw [op114_qw2_level_one_Q2_eq_455 Q hQ, op114_qw2_level_one_Q1_eq_7 Q hQ]

/-- **THE SIX-WORLD FACTOR OF 455** (`gst_level_one_455_six_world_factorS`). -/
theorem op114_qw2_level_one_455_six_world_factor (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) :
    Q 1 2 = (6^2 - 1) * (2*6 + 1) :=
  -- REPAIR (wave-18/RX): the closed-numeral step is supplied by `decide` (under Mathlib `rw` alone left it open).
  (op114_qw2_level_one_Q2_eq_455 Q hQ).trans (by decide)

/-- **THE LEVEL-ONE BLOCK IS 64 AND THE PREFIX DISPLACEMENT IS 6** (`gst_level_one_block_eq_64S`,
`gst_handwritten_six_is_level_one_prefix_displacementS`, `gst_level_one_event_factor_thirteenS`). -/
theorem op114_qw2_level_one_block_and_displacement (Q : Nat → Nat → Nat) (hQ : GSTCanonicalOriginEnergyS Q) :
    (4:Nat)^(3^1) = 64 ∧ Q 1 1 - 1 = 6 ∧ (13 = 2*6 + 1 ∧ 13 = 2*Q 1 1 - 1) := by
  have h7 := op114_qw2_level_one_Q1_eq_7 Q hQ
  have hsub : Q 1 1 - 1 = 7 - 1 := by rw [h7]
  have hsub' : (7:Nat) - 1 = 6 := by decide
  have hsub2 : 2*Q 1 1 - 1 = 2*7 - 1 := by rw [h7]
  have hsub2' : (13:Nat) = 2*7 - 1 := by decide
  exact ⟨by decide, hsub.trans hsub', ⟨by decide, hsub2'.trans hsub2.symm⟩⟩

/-- **THE EXPONENT-LIFT DIGIT LAWS IN ROOT NAMES.**  The three lift laws are ROOT theorems already
(`gst_pow4_exponent_lift_one_digitS` L12393, `_two_digitS` L12415, `gst_pow4_exponent_trit_lift_digitS`
L12432); they are restated here in the `digit3` vocabulary so that compositions need no `gstDigitS`. -/
theorem op114_qw2_exponent_lift_one_digit (p m c : Nat) (hA : 4^(3^p) = 1 + 3^(p+1)*c) (hc : c % 3 = 1) :
    digit3 (4^(m + 3^p)) (p+1) = (digit3 (4^m) (p+1) + 1) % 3 :=
  gst_pow4_exponent_lift_one_digitS p m c hA hc

theorem op114_qw2_exponent_lift_two_digit (p m c : Nat) (hA : 4^(3^p) = 1 + 3^(p+1)*c) (hc : c % 3 = 1) :
    digit3 (4^(m + 2*3^p)) (p+1) = (digit3 (4^m) (p+1) + 2) % 3 :=
  gst_pow4_exponent_lift_two_digitS p m c hA hc

theorem op114_qw2_exponent_trit_lift_digit (p m c a : Nat) (ha : a < 3)
    (hA : 4^(3^p) = 1 + 3^(p+1)*c) (hc : c % 3 = 1) :
    digit3 (4^(m + a*3^p)) (p+1) = (digit3 (4^m) (p+1) + a) % 3 :=
  gst_pow4_exponent_trit_lift_digitS p m c a ha hA hc

/-! ## 5. The nonfixed five-orbit charge (snapshot HandwrittenUSpaceChargeScratch.lean) -/

/-- Snapshot `gstV2SpaceChargeS` (HandwrittenUSpaceChargeScratch.lean L38): the space charge of a carry
coordinate — `+4` at the GST+ carry `3`, `-1` at NULL and both ALT- carries.  No root counterpart. -/
def op114_qw2_spaceCharge (C : Nat) : Int := if C = 3 then 4 else -1

/-- Snapshot `gstFiveOrbitChargeS` (HandwrittenUSpaceChargeScratch.lean L51), verbatim, on the root's
local five-rotation `gstLocalRotateS` (ErdosTernary2.lean L12216): the charge summed over the five
re-coordinatizations of one legal cell. -/
def op114_qw2_fiveOrbitCharge (C d : Nat) : Int :=
  let x0 := (C,d)
  let x1 := gstLocalRotateS x0
  let x2 := gstLocalRotateS x1
  let x3 := gstLocalRotateS x2
  let x4 := gstLocalRotateS x3
  op114_qw2_spaceCharge x0.1 + op114_qw2_spaceCharge x1.1 +
    op114_qw2_spaceCharge x2.1 + op114_qw2_spaceCharge x3.1 +
    op114_qw2_spaceCharge x4.1

/-- **THE CHARGE TABLE** (revives `gst_v2_space_charge_tableS`). -/
theorem op114_qw2_space_charge_table :
    op114_qw2_spaceCharge 0 = -1 ∧ op114_qw2_spaceCharge 1 = -1 ∧
      op114_qw2_spaceCharge 2 = -1 ∧ op114_qw2_spaceCharge 3 = 4 := by
  decide

/-- **EVERY LEGAL NONFIXED FIVE-CYCLE IS U-NEUTRAL.**  Revives `gst_nonfixed_five_orbit_charge_zeroS`: each
of the ten nonfixed legal cells has one GST+ reading and four NULL/ALT- readings, so the charge sums to zero.
The computation runs on the root's `gstLocalRotateS`. -/
theorem op114_qw2_nonfixed_five_orbit_charge_zero (C d : Nat) (hC : C < 4) (hd : d < 3)
    (hnot0 : (C,d) ≠ (0,0)) (hnotPlus : (C,d) ≠ (3,2)) :
    op114_qw2_fiveOrbitCharge C d = 0 := by
  have hCc : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  have hdc : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hCc with h0 | h1 | h2 | h3 <;>
    rcases hdc with d0 | d1 | d2 <;>
    subst C <;> subst d <;>
    first
      | exact absurd rfl hnot0
      | exact absurd rfl hnotPlus
      | decide

/-- **THE FIXED CELLS**: the NULL child gate `(0,2)` lies on a nonfixed orbit (revives
`gst_null_big2_five_orbit_charge_zeroS`), the GST+ SURVIVE cell `(3,2)` has charge `20`
(`gst_plus_survive_five_orbit_chargeS`), the all-zero NULL cell `(0,0)` has charge `-5`
(`gst_null_zero_five_orbit_chargeS`). -/
theorem op114_qw2_fixed_cell_charges :
    op114_qw2_fiveOrbitCharge 0 2 = 0 ∧ op114_qw2_fiveOrbitCharge 3 2 = 20 ∧
      op114_qw2_fiveOrbitCharge 0 0 = -5 := by
  decide

/-- **ONE EXPLICIT NONFIXED ORBIT**: `(0,2) → (2,2) → (3,1) → (2,1) → (2,0) → (0,2)` (revives
`gst_null_big2_orbit_explicitS`). -/
theorem op114_qw2_null_big2_orbit_explicit :
    let x0 : Nat × Nat := (0,2)
    let x1 := gstLocalRotateS x0
    let x2 := gstLocalRotateS x1
    let x3 := gstLocalRotateS x2
    let x4 := gstLocalRotateS x3
    x1 = (2,2) ∧ x2 = (3,1) ∧ x3 = (2,1) ∧ x4 = (2,0) ∧ gstLocalRotateS x4 = x0 := by
  decide

/-! ## 6. Axiom audit -/

#print axioms op114_qw2_digit3_eq_gstDigitS
#print axioms op114_qw2_carry4_eq_gstCarryS
#print axioms op114_qw2_digit3_eq_gstWideDigitS
#print axioms op114_qw2_carry4_eq_gstWideCarryS_four
#print axioms op114_qw2_affine_carry_zero_eq_carry4
#print axioms op114_qw2_strip_quotient_eq_wide_carry
#print axioms op114_qw2_local_rotate_eq_cell
#print axioms op114_qw2_seeded_happy_iff_raw
#print axioms op114_qw2_power_wide_carry_is_strip_quotient
#print axioms op114_qw2_four_pow_mod_three
#print axioms op114_qw2_four_pow_mod_three_eq_root
#print axioms op114_qw2_power_strip_quotient_step
#print axioms op114_qw2_power_strip_digit_transport
#print axioms op114_qw2_power_strip_digit_transport_root
#print axioms op114_qw2_power_strip_digit_from_two
#print axioms op114_qw2_power_strip_digit_two_of_quotient_mod_three_zero
#print axioms op114_qw2_add_two_mod_three
#print axioms op114_qw2_power_strip_digit_two_iff_quotient_mod_three_zero
#print axioms op114_qw2_quot_carry_mod_three
#print axioms op114_qw2_quot_carry_mod_three_converse
#print axioms op114_qw2_power_strip_survive_pair_iff
#print axioms op114_qw2_power_wide_carry_commuting_square
#print axioms op114_qw2_power_wide_carry_commuting_square_root
#print axioms op114_qw2_power_wide_correction_forward
#print axioms op114_qw2_power_common_two_crosses_same_row_iff
#print axioms op114_qw2_power_common_two_corrections_forward
#print axioms op114_qw2_power_common_two_failed_same_row_has_live_correction
#print axioms op114_qw2_power_four_strip_conservation_root
#print axioms op114_qw2_phase0_seeded_happy_iff_double_jump
#print axioms op114_qw2_phase0_seeded_happy_gate_iff_double_jump
#print axioms op114_qw2_phase1_seeded_happy_iff_double_jump
#print axioms op114_qw2_phase1_seeded_happy_gate_iff_double_jump
#print axioms op114_qw2_phase1_seeded_bad_iff_no_double_jump
#print axioms op114_qw2_physical_crossing_contradicts_parent_bad
#print axioms op114_qw2_step_carry_eq_nextCarry
#print axioms op114_qw2_happy_cell_iff_raw
#print axioms op114_qw2_word_1210_resets
#print axioms op114_qw2_word_12102_synchronizes
#print axioms op114_qw2_bad_trace_forbids_12102
#print axioms op114_qw2_level_one_Q2_eq_455
#print axioms op114_qw2_level_one_Q2_ternary_121212
#print axioms op114_qw2_level_one_Q1_eq_7
#print axioms op114_qw2_level_one_z_eq_2
#print axioms op114_qw2_level_one_455_canonical_factor
#print axioms op114_qw2_level_one_455_six_world_factor
#print axioms op114_qw2_level_one_block_and_displacement
#print axioms op114_qw2_exponent_lift_one_digit
#print axioms op114_qw2_exponent_lift_two_digit
#print axioms op114_qw2_exponent_trit_lift_digit
#print axioms op114_qw2_space_charge_table
#print axioms op114_qw2_nonfixed_five_orbit_charge_zero
#print axioms op114_qw2_fixed_cell_charges
#print axioms op114_qw2_null_big2_orbit_explicit
