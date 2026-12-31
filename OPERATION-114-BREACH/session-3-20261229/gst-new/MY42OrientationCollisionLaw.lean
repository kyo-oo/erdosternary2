-- Operation 114, seat MY42 (wave 19): THE ORIENTATION TRAP, THE COUPLED COLLISION INVARIANT AND THE SKIP RESTRICTION.
-- Boss's unexecuted moves 41, 42, 43 (BOSS-PALETTE §5): the orientation-trap law (HH:32: "the canonical parentWord is
-- already the original suffix; applying the ×4 output again gives the next world"), the coupled collision invariant
-- `D + 4Z = R + A·c` with represented input `(Z + A·r) mod 3` (HH:33), and the skip restriction (AS:31: for a skip
-- `i = 3^v·u`, `0 ≤ v < s`, "every such skip with `u ≡ 1 mod 3` immediately fails").
-- Repository mathematics only; every ingredient is a repository declaration:
--   ErdosTernary2.lean and the root modules it imports transitively: GSTGraphV2InfiniteControllerBridge.graphCoupledState
--   (L17), GSTGraphV2UnifiedPowerRectangle.carryWord (L26), GSTInfiniteCollision (GSTV2.CoupledState L48, parentWord L55,
--   CoupledInvariant L58, coupledStep L63), GSTGraphV2PerfectPowerBlockProbe.canonicalEnergy/canonicalWidth (L20-21),
--   GSTPerfectPowerTailNavigation.canonicalTail (L13), GSTPrefixOneSeedCore.prefixOffset (L21), GSTCanonicalTailLTE
--   (lte_identity L371, c_mod3 L435), GSTGraphV2CanonicalDescentOntology.canonical_right_energy_cut_decomposition (L37);
--   gst-new (kernel-checked): QW2SnapshotRevivalLaw (the commuting square), S6GhostRayLockLaw (the graph cell),
--   PFDivisionFCarryGeometryLaw (the unified cell equation), S4OdometerCutLaw (the odometer), S1NavigationParadox,
--   S2MirrorLaw (the raw event classifications), PBDivisionBTransformationLaw (pbRowEvent), MY34BackwardQuietLaw.
-- Sections: 1 the physical rectangle in arithmetic coordinates (`my42State`, = `graphCoupledState` by `rfl`);
-- 2 the exact commutation of ×4 with the suffix (arithmetic); 3 the carry word IS the wide carry (QW2 × S6);
-- 4 THE COUPLED COLLISION INVARIANT IS THE COMMUTING SQUARE (NEW), the invariant of the physical rectangle;
-- 5 the parent word is the original suffix, THE SECOND ×4 GIVES THE NEXT WORLD (NEW), the vertical step;
-- 6 the production cut (seed one, canonical word, the second ×4 at the cut); 7 the orientation of a cell
-- (where it is determined; the head of a re-read word has none); 8 the invariant on a quiet unit sheet;
-- 9 THE SKIP RESTRICTION (NEW): the residue of a skip, the period law, the digit of the skip world, the failure,
-- the survivors, the guard.  LABELS: every theorem is preceded by a `-- LABEL:` line (NEW / RESTATEMENT / AUX).
-- Tactics: rw, exact, refine, intro, induction, obtain, rcases, by_cases, omega, decide on closed numerals only
-- (largest evaluated power 4^5), rfl.  No sorry / admit / axiom / native_decide / set_option.
import ErdosTernary2
import S1NavigationParadox
import S2MirrorLaw
import S4OdometerCutLaw
import PFDivisionFCarryGeometryLaw
import QW2SnapshotRevivalLaw
import S6GhostRayLockLaw
import PBDivisionBTransformationLaw
import MY34BackwardQuietLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTGraphV2InfiniteControl (graph)
open GSTGraphV2UnifiedPowerRectangle (carryWord carryWord_tail_split carryWord_lt_pow_four)
open GSTGraphV2PerfectPowerBlock (canonicalEnergy canonicalWidth)
open GSTPrefixOneSeedCore (prefixOffset)
open GSTPerfectPowerTailNavigation (canonicalTail canonical_tail_decomposition)
open GSTGraphV2CanonicalDescentOntology (canonical_right_energy_cut_decomposition)

/-! ## 1. The physical rectangle in arithmetic coordinates -/

/-- The controller state of one width-`N` rectangle of the sheet `E` at cut `p`: the five fields of
`graphCoupledState` (GSTGraphV2InfiniteControllerBridge.lean L17) read through `op114_s6_graph_carry_digit` (S6):
parent seed `D = carry4 (4^N·E) p`, parent offset `Z = carryWord E p 0 N`, child residue `R = carryWord E p 1 N`,
child carry `c = carry4 E p`, child tail `Y = E / 3^p`. -/
def my42State (E N p : Nat) : GSTV2.CoupledState :=
  ⟨carry4 (4^N * E) p, carryWord E p 0 N, carryWord E p 1 N, carry4 E p, E / 3^p⟩

-- LABEL: RESTATEMENT of `graphCoupledState` (GSTGraphV2InfiniteControllerBridge.lean L17), by `rfl`
/-- `my42State` IS the repository's transplanted controller state. -/
theorem my42_state_eq_graphCoupledState (E N p : Nat) :
    my42State E N p = GSTGraphV2InfiniteControllerBridge.graphCoupledState E N p := by
  unfold GSTGraphV2InfiniteControllerBridge.graphCoupledState my42State
  rw [(op114_s6_graph_carry_digit E N p).1, (op114_s6_graph_carry_digit E 0 p).1, Nat.pow_zero, Nat.one_mul]

/-! ## 2. The exact commutation of ×4 with the suffix -/

-- LABEL: AUX (core arithmetic)
theorem my42_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← Nat.mul_assoc, Nat.mul_comm a b, Nat.mul_assoc]

-- LABEL: AUX (core arithmetic)
theorem my42_pow_pos (p : Nat) : 0 < 3^p := Nat.pow_pos (by decide)

-- LABEL: AUX (core arithmetic): `9 ≤ 3^n` for `2 ≤ n`
theorem my42_nine_pow_ge (n : Nat) (hn : 2 ≤ n) : 9 ≤ 3^n := by
  have h := Nat.pow_le_pow_of_le (by decide : 1 < (3:Nat)) (show 2 ≤ n by omega)
  have h2 : (3:Nat)^2 = 9 := by decide
  rw [h2] at h
  exact h

-- LABEL: AUX (core arithmetic): `3 ≤ 3^n` for `1 ≤ n`
theorem my42_three_pow_ge (n : Nat) (hn : 1 ≤ n) : 3 ≤ 3^n := by
  have h := Nat.pow_le_pow_of_le (by decide : 1 < (3:Nat)) (show 1 ≤ n by omega)
  rw [Nat.pow_one] at h
  exact h

-- LABEL: AUX (core arithmetic) — THE COMMUTATION OF ×4 WITH THE SUFFIX: `4 · (X / 3^p) + carry4 X p = (4·X) / 3^p`
theorem my42_suffix_step (X p : Nat) : 4 * (X / 3^p) + carry4 X p = (4 * X) / 3^p := by
  unfold carry4
  have hp : 0 < 3^p := my42_pow_pos p
  have h1 : 4 * X = 4 * (X % 3^p) + 4 * (3^p * (X / 3^p)) := by
    rw [← Nat.mul_add, Nat.mod_add_div X (3^p)]
  rw [h1, my42_mul_left_comm 4 (3^p) (X / 3^p), Nat.add_mul_div_left _ _ hp]
  omega

-- LABEL: AUX (core arithmetic) — the block form: `(B·X) / 3^p = B · (X / 3^p) + (B · (X % 3^p)) / 3^p`
theorem my42_block_suffix (B X p : Nat) : B * (X / 3^p) + (B * (X % 3^p)) / 3^p = (B * X) / 3^p := by
  have hp : 0 < 3^p := my42_pow_pos p
  have h1 : B * X = B * (X % 3^p) + 3^p * (B * (X / 3^p)) := by
    rw [← my42_mul_left_comm B (3^p) (X / 3^p), ← Nat.mul_add, Nat.mod_add_div X (3^p)]
  rw [h1, Nat.add_mul_div_left _ _ hp]
  omega

/-! ## 3. The horizontal carry word IS the wide carry of `4^N` (QW2 × S6) -/

-- LABEL: RESTATEMENT of `carryWord_tail_split` (GSTGraphV2UnifiedPowerRectangle.lean L60) with the S6 cell reading
theorem my42_carryWord_succ (E p N : Nat) :
    carryWord E p 0 (N+1) = carry4 (4^N * E) p + 4 * carryWord E p 0 N := by
  rw [carryWord_tail_split E p N, (op114_s6_graph_carry_digit E N p).1]

-- LABEL: NEW (bridge QW2 × S6): the reverse-base-4 carry word of the rectangle is the wide carry `gstWideCarryS (4^N)`
theorem my42_carryWord_eq_wide (E p : Nat) : ∀ N, carryWord E p 0 N = gstWideCarryS (4^N) E p
  | 0 => by
      show (0 : Nat) = (4^0 * (E % 3^p)) / 3^p
      rw [Nat.pow_zero, Nat.one_mul, Nat.div_eq_of_lt (Nat.mod_lt _ (my42_pow_pos p))]
  | N+1 => by
      rw [my42_carryWord_succ, my42_carryWord_eq_wide E p N, ← op114_qw2_strip_quotient_eq_wide_carry E p N,
        ← op114_qw2_strip_quotient_eq_wide_carry E p (N+1), op114_qw2_power_strip_quotient_step E p N,
        Nat.add_comm (carry4 (4^N * E) p)]
      congr 1
      unfold gstStripCarryS carry4
      have h : (4^N * (E % 3^p)) % 3^p = (4^N * E) % 3^p := by
        rw [Nat.mul_mod (4^N) (E % 3^p) (3^p), Nat.mul_mod (4^N) E (3^p), Nat.mod_mod E (3^p)]
      rw [h]

-- LABEL: AUX (S6): the carry word of the shifted rectangle is the carry word of the ×4 image `4·E`
theorem my42_carryWord_shift (E p : Nat) : ∀ N, carryWord E p 1 N = carryWord (4 * E) p 0 N
  | 0 => rfl
  | N+1 => by
      simp only [carryWord, Nat.zero_add]
      rw [(op114_s6_graph_carry_digit E (1 + N) p).1, (op114_s6_graph_carry_digit (4 * E) N p).1,
        my42_carryWord_shift E p N, Nat.add_comm 1 N, Nat.pow_succ, ← Nat.mul_assoc]

-- LABEL: AUX (bridge)
theorem my42_carryWord_one_eq_wide (E p N : Nat) : carryWord E p 1 N = gstWideCarryS (4^N) (4 * E) p :=
  (my42_carryWord_shift E p N).trans (my42_carryWord_eq_wide (4 * E) p N)

-- LABEL: AUX (bridge): the five fields of `my42State` as carries
theorem my42_state_fields (E N p : Nat) :
    (my42State E N p).parentSeed = carry4 (4^N * E) p ∧
    (my42State E N p).parentOffset = gstWideCarryS (4^N) E p ∧
    (my42State E N p).childResidue = gstWideCarryS (4^N) (4 * E) p ∧
    (my42State E N p).childCarry = carry4 E p ∧
    (my42State E N p).childTail = E / 3^p :=
  ⟨rfl, my42_carryWord_eq_wide E p N, my42_carryWord_one_eq_wide E p N, rfl, rfl⟩

/-! ## 4. The coupled collision invariant IS the commuting square -/

-- LABEL: NEW (QW2 commuting square × the S6/QW2 identification of §3)
/-- **THE COUPLED COLLISION INVARIANT IS THE COMMUTING SQUARE.**  The equality `D + 4·Z = R + A·c` of the
controller state of the physical rectangle (`GSTV2.CoupledInvariant`, GSTInfiniteCollision.lean L58) is, coordinate
by coordinate, the rectangle `R → 4R → 4^N·4R`, `R → 4^N·R → 4·4^N·R` of `op114_qw2_power_wide_carry_commuting_square`:
`D` is the ×4 carry of the parent energy, `Z` the block carry of the child, `R` the block carry of the child's ×4 image,
`c` the ×4 carry of the child. -/
theorem my42_invariant_eq_square (E N p : Nat) :
    ((my42State E N p).parentSeed + 4 * (my42State E N p).parentOffset =
        (my42State E N p).childResidue + 4^N * (my42State E N p).childCarry) ↔
      (gstWideCarryS 4 (4^N * E) p + 4 * gstWideCarryS (4^N) E p =
        gstWideCarryS (4^N) (4 * E) p + 4^N * gstWideCarryS 4 E p) := by
  obtain ⟨h1, h2, h3, h4, _⟩ := my42_state_fields E N p
  rw [h1, h2, h3, h4, op114_qw2_carry4_eq_gstWideCarryS_four (4^N * E) p,
    op114_qw2_carry4_eq_gstWideCarryS_four E p]

-- LABEL: NEW (derived from the QW2 square; the repository's own proof is `graphCoupledState_invariant`)
/-- **THE PHYSICAL RECTANGLE SATISFIES THE COUPLED COLLISION INVARIANT** `D + 4·Z = R + 4^N·c` with `R < 4^N`, at
every sheet, width and cut. -/
theorem my42_invariant (E N p : Nat) : GSTV2.CoupledInvariant (4^N) (my42State E N p) := by
  unfold GSTV2.CoupledInvariant
  refine ⟨(my42_invariant_eq_square E N p).mpr (op114_qw2_power_wide_carry_commuting_square N E p).symm, ?_⟩
  rw [(my42_state_fields E N p).2.2.1, ← my42_carryWord_one_eq_wide E p N, my42_carryWord_shift E p N]
  exact carryWord_lt_pow_four (4 * E) p 0 N

/-! ## 5. The parent word is the original suffix; the second ×4 gives the next world -/

-- LABEL: RESTATEMENT of `graphCoupledState_parentWord_eq_right_descent` (GSTGraphV2DescentOntology.lean L167), independent proof
/-- **THE PARENT WORD IS THE ORIGINAL SUFFIX.**  The controller's represented parent word `Z + 4^N·Y` is the
suffix `(4^N·E) / 3^p` of the original right-edge energy: nothing but the original world with its low `p` rows removed. -/
theorem my42_parentWord_is_suffix (E N p : Nat) :
    (my42State E N p).parentWord (4^N) = (4^N * E) / 3^p := by
  show (my42State E N p).parentOffset + 4^N * (my42State E N p).childTail = (4^N * E) / 3^p
  rw [(my42_state_fields E N p).2.1]
  unfold gstWideCarryS
  rw [Nat.add_comm]
  exact my42_block_suffix (4^N) E p

-- LABEL: AUX (core arithmetic): one affine step of a block carry `((B·(X % 3^p))/3^p + B·(X/3^p % 3))/3`
theorem my42_affine_step (B X p : Nat) :
    ((B * (X % 3^p)) / 3^p + B * (X / 3^p % 3)) / 3 = (B * (X % 3^(p+1))) / 3^(p+1) := by
  have hp : 0 < 3^p := my42_pow_pos p
  have hmul : X % 3^(p+1) = X % 3^p + 3^p * (X / 3^p % 3) := by
    rw [Nat.pow_succ, Nat.mod_mul]
  rw [hmul, Nat.pow_succ, Nat.mul_add, my42_mul_left_comm B (3^p) (X / 3^p % 3), ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ hp]

-- LABEL: RESTATEMENT of `graphCoupledState_step_exact` (GSTGraphV2InfiniteControllerBridge.lean L76), independent proof (PF × QW2)
/-- **ONE CONTROLLER STEP IS ONE VERTICAL STEP OF THE ORIGINAL COLUMN**: `coupledStep` on the state of the rectangle
at cut `p` is the state at cut `p+1`.  The represented input `(Z + A·r) mod 3` is the parent's digit (QW2 transport),
the parent seed regenerates by the vertical cell law (PF), the child carry is the child's vertical carry (PF). -/
theorem my42_step (E N p : Nat) : GSTV2.coupledStep (4^N) (my42State E N p) = my42State E N (p+1) := by
  have hr : (E / 3^p) % 3 = digit3 E p := rfl
  have h4 : 4^N % 3 = 1 := op114_qw2_four_pow_mod_three N
  have he : (gstWideCarryS (4^N) E p + 4^N * digit3 E p) % 3 = digit3 (4^N * E) p := by
    rw [Nat.add_mod, Nat.mul_mod, h4, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod]
    exact (op114_qw2_power_strip_digit_transport_root E p N).symm
  have hu : GSTV2.cellOutput (carry4 E p) (digit3 E p) = digit3 (4 * E) p := (op114_pf_cell_horizontal E p).symm
  have hseed : GSTV2.cellNextCarry (carry4 (4^N * E) p) (digit3 (4^N * E) p) = carry4 (4^N * E) (p+1) :=
    (op114_pf_cell_vertical (4^N * E) p).symm
  have hcar : GSTV2.cellNextCarry (carry4 E p) (digit3 E p) = carry4 E (p+1) := (op114_pf_cell_vertical E p).symm
  have htail : (E / 3^p) / 3 = E / 3^(p+1) := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  dsimp only [GSTV2.coupledStep, my42State]
  rw [hr, my42_carryWord_eq_wide E p N, my42_carryWord_one_eq_wide E p N, he, hu, hseed, hcar, htail,
    my42_carryWord_eq_wide E (p+1) N, my42_carryWord_one_eq_wide E (p+1) N]
  congr 1
  · exact my42_affine_step (4^N) E p
  · exact my42_affine_step (4^N) (4 * E) p

-- LABEL: NEW (THE ORIENTATION TRAP, HH:32, second half)
/-- **APPLYING THE ×4 OUTPUT AGAIN GIVES THE NEXT WORLD.**  The parent word of the rectangle one column wider is
four times the parent word plus the parent seed: `W' = 4·W + D`.  The seed `D` (the carry of the original cut) is
the only new coordinate; the word itself is re-used verbatim. -/
theorem my42_next_world (E N p : Nat) :
    (my42State E (N+1) p).parentWord (4^(N+1)) =
      4 * (my42State E N p).parentWord (4^N) + (my42State E N p).parentSeed := by
  rw [my42_parentWord_is_suffix, my42_parentWord_is_suffix, (my42_state_fields E N p).1, Nat.pow_succ,
    Nat.mul_comm (4^N) 4, Nat.mul_assoc]
  exact (my42_suffix_step (4^N * E) p).symm

/-! ## 6. The production cut -/

-- LABEL: AUX (core arithmetic)
theorem my42_pow_succ_mul (v : Nat) : 3^(v+2) = 3 * 3^(v+1) := by
  rw [show v + 2 = (v + 1) + 1 from rfl, Nat.pow_succ, Nat.mul_comm]

-- LABEL: RESTATEMENT of `canonical_graph_parentSeed_cut_one` (GSTGraphV2CanonicalDescentOntology.lean L126), independent proof
/-- At the production cut `(s+2)` of the canonical rectangle the parent seed is exactly one (`s ≥ 1`). -/
theorem my42_canonical_seed (s n : Nat) (hs : 1 ≤ s) :
    (my42State (canonicalEnergy s n) (canonicalWidth s) (s+2)).parentSeed = 1 := by
  have h9 : 9 ≤ 3^(s+1) := by
    have h := Nat.pow_le_pow_of_le (by decide : 1 < (3:Nat)) (show 2 ≤ s+1 by omega)
    have h2 : (3:Nat)^2 = 9 := by decide
    rw [h2] at h
    exact h
  show carry4 (4 ^ canonicalWidth s * canonicalEnergy s n) (s+2) = 1
  unfold carry4
  rw [canonical_right_energy_cut_decomposition s n, my42_pow_succ_mul s, Nat.add_mul_mod_self_left]
  have hP : 1 + 3^(s+1) < 3 * 3^(s+1) := by omega
  rw [Nat.mod_eq_of_lt hP]
  have hshape : 4 * (1 + 3^(s+1)) = (4 + 3^(s+1)) + (3 * 3^(s+1)) * 1 := by omega
  rw [hshape, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)] <;> omega

-- LABEL: RESTATEMENT of `canonical_graph_parentWord_cut_exact` (GSTGraphV2CanonicalDescentOntology.lean L207), independent proof
/-- The canonical parent word at the production cut is the canonical affine tail `z_s + 4^(3^s)·T_(s+1)(n)`. -/
theorem my42_canonical_word (s n : Nat) :
    (my42State (canonicalEnergy s n) (canonicalWidth s) (s+2)).parentWord (4^(canonicalWidth s)) =
      prefixOffset s + 4^(3^s) * canonicalTail (s+1) n := by
  have hP : 1 + 3^(s+1) < 3^(s+2) := by
    have hpos : 0 < 3^(s+1) := my42_pow_pos (s+1)
    rw [my42_pow_succ_mul s]
    omega
  rw [my42_parentWord_is_suffix, canonical_right_energy_cut_decomposition s n, show s + 2 = s + 2 + 0 by omega]
  have h := GSTGraphV2InfiniteControl.prefix_slice_quotient_exact (s+2) (1 + 3^(s+1))
    (prefixOffset s + 4^(3^s) * canonicalTail (s+1) n) 0 hP
  rw [Nat.pow_zero, Nat.div_one] at h
  exact h

-- LABEL: NEW (THE ORIENTATION TRAP at the production cut)
/-- **THE SECOND ×4 AT THE PRODUCTION CUT.**  The world one column after the canonical block has, at the cut `s+2`,
the word `4·(z_s + 4^(3^s)·T) + 1`: the canonical word times four plus the seed one. -/
theorem my42_canonical_next (s n : Nat) (hs : 1 ≤ s) :
    (my42State (canonicalEnergy s n) (canonicalWidth s + 1) (s+2)).parentWord (4^(canonicalWidth s + 1)) =
      4 * (prefixOffset s + 4^(3^s) * canonicalTail (s+1) n) + 1 := by
  rw [my42_next_world (canonicalEnergy s n) (canonicalWidth s) (s+2), my42_canonical_word s n,
    my42_canonical_seed s n hs]

/-! ## 7. Where the orientation of a cell is determined -/

-- LABEL: NEW (PF horizontal arm)
/-- **THE HEAD ROW OF A WORD IS FIXED BY ×4**: `digit_0(4·W) = digit_0(W)`.  A word read without the carry of its
cut has no CREATE/DESTROY at its head: the orientation of a cell lives in the carry coming from the row above. -/
theorem my42_head_row (W : Nat) : digit3 (4 * W) 0 = digit3 W 0 := by
  have h := op114_pf_cell_horizontal W 0
  rw [op114_pf_carry4_zero] at h
  have hlt := op114_pf_digit3_lt_three W 0
  omega

-- LABEL: NEW (PF vertical arm × horizontal arm)
/-- **THE p-TH DIGIT OF THE NEXT WORLD IS DETERMINED BY THE (p−1)-TH CELL OF THIS WORLD**: the digit of `4·X` at
row `q+1` is the digit of `X` at row `q+1` plus the carry produced by the cell `(carry4 X q, digit3 X q)`. -/
theorem my42_orientation_of_next (X q : Nat) :
    digit3 (4 * X) (q+1) = ((carry4 X q + 4 * digit3 X q) / 3 + 4 * digit3 X (q+1)) % 3 := by
  rw [op114_pf_cell_horizontal X (q+1), op114_pf_cell_vertical X q]

-- LABEL: NEW (S2 × PF × PB): the CREATE orientation of the next world's cell read on this world
theorem my42_next_create_iff (X q : Nat) :
    pbRowEvent (4 * X) (q+1) = GSTOmegaEvent.create ↔
      (((carry4 X q + 4 * digit3 X q) / 3 + 4 * digit3 X (q+1)) % 3 ≠ 2 ∧ digit3 (4 * (4 * X)) (q+1) = 2) := by
  have hout : gstOmegaParentOutputDigit (pbCell (4 * X) (4 * X) (q+1)) = digit3 (4 * (4 * X)) (q+1) :=
    (op114_pf_cell_horizontal (4 * X) (q+1)).symm
  rw [pbRowEvent_eq, gst_omega_event_create_iff_raw, pbCell_parentDigit, ← op114_pf_digit3_eq_gstDigitS, hout,
    my42_orientation_of_next X q]

-- LABEL: NEW (THE ORIENTATION TRAP, HH:32, first half — the consequence for orientation)
/-- **A RE-READ ×4 OUTPUT HAS NO ORIENTATION AT ITS HEAD.**  Reading the ×4 output `4·W` as a fresh child word, its
head cell compares `digit_0(4·W) = digit_0(W)` with its own output `digit_0(16·W) = digit_0(4·W)`: the event is
NEITHER (or SURVIVE), never CREATE or DESTROY.  The orientation of the next world's head needs the seed `D` of the
original cut (`my42_next_world`), which is not in the word. -/
theorem my42_head_event (W : Nat) :
    pbRowEvent (4 * W) 0 = GSTOmegaEvent.neither ∨ pbRowEvent (4 * W) 0 = GSTOmegaEvent.survive := by
  have h1 : (pbCell (4 * W) (4 * W) 0).parentDigit = digit3 W 0 := by
    rw [pbCell_parentDigit, ← op114_pf_digit3_eq_gstDigitS]
    exact my42_head_row W
  have h2 : gstOmegaParentOutputDigit (pbCell (4 * W) (4 * W) 0) = digit3 (4 * (4 * W)) 0 :=
    (op114_pf_cell_horizontal (4 * W) 0).symm
  rw [pbRowEvent_eq, gst_omega_event_of_state_eq_if, h1, h2, my42_head_row (4 * W), my42_head_row W]
  by_cases h : digit3 W 0 = 2
  · rw [if_pos h, if_pos h]
    exact Or.inr rfl
  · rw [if_neg h, if_neg h]
    exact Or.inl rfl

/-! ## 8. The invariant on a quiet unit sheet -/

-- LABEL: NEW (MY34 quiet carry law × `my42_invariant`)
/-- **THE INVARIANT ON A QUIET WORLD (unit sheet).**  For a quiet `4^K` the collision invariant at row `q+2` loses its
child carry (the sheet `1` has zero carry from row two on) and its parent seed is the digit of row `q+1`:
`R = 4·Z + d_q(4^K)`: the next world's suffix at row `q+2` is four times the quiet suffix plus the quiet digit. -/
theorem my42_quiet_invariant (K q : Nat) (hQ : op114_my34_quiet (4^K)) :
    (my42State 1 K (q+2)).parentSeed = gstDigit (4^K) (q+1) ∧
    (my42State 1 K (q+2)).childResidue = 4 * (my42State 1 K (q+2)).parentOffset + gstDigit (4^K) (q+1) := by
  have hseed : (my42State 1 K (q+2)).parentSeed = gstDigit (4^K) (q+1) := by
    show carry4 (4^K * 1) (q+2) = gstDigit (4^K) (q+1)
    rw [Nat.mul_one]
    exact op114_my34_carry4_quiet_succ (4^K) hQ (q+1)
  refine ⟨hseed, ?_⟩
  have hinv := (my42_invariant 1 K (q+2)).1
  have hc : carry4 1 (q+2) = 0 := by
    unfold carry4
    have h9 := my42_nine_pow_ge (q+2) (by omega)
    rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  rw [show (my42State 1 K (q+2)).childCarry = carry4 1 (q+2) from rfl, hc, Nat.mul_zero, Nat.add_zero, hseed] at hinv
  omega

-- LABEL: NEW (S2 × MY34 × PB): the CREATE events of a quiet world's ×4 pass are exactly its factors `11`
theorem my42_quiet_create_iff (K q : Nat) (hQ : op114_my34_quiet (4^K)) :
    pbRowEvent (4^K) (q+1) = GSTOmegaEvent.create ↔ gstDigit (4^K) q = 1 ∧ gstDigit (4^K) (q+1) = 1 := by
  have hout : gstOmegaParentOutputDigit (pbCell (4^K) (4^K) (q+1)) = gstDigit (4 * 4^K) (q+1) :=
    (op114_pf_cell_horizontal (4^K) (q+1)).symm
  rw [pbRowEvent_eq, gst_omega_event_create_iff_raw, pbCell_parentDigit, hout,
    op114_my34_digit_four_mul_eq_two (4^K) hQ (q+1) (Nat.le_add_left 1 q), Nat.add_sub_cancel]
  constructor
  · intro h
    exact ⟨h.2.2, h.2.1⟩
  · intro h
    exact ⟨hQ (q+1), h.2, h.1⟩

-- LABEL: VERIFIED in Lean (decide on closed numerals): the quiet law applies to `4^1` and `4^4`
theorem my42_quiet_four_pow_one : op114_my34_quiet (4^1) := by
  apply op114_my34_quiet_of_digits (4^1) 2
  · decide
  · intro q hq
    rcases show q = 0 ∨ q = 1 by omega with rfl | rfl <;> decide

-- LABEL: VERIFIED in Lean (decide on closed numerals)
theorem my42_quiet_four_pow_four : op114_my34_quiet (4^4) := by
  apply op114_my34_quiet_of_digits (4^4) 6
  · decide
  · intro q hq
    rcases show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- LABEL: VERIFIED in Lean (decide on closed numerals): at `K = 5` the quiet hypothesis fails (row 1 is a 2)
theorem my42_four_pow_five_not_quiet : gstDigit (4^5) 1 = 2 := by decide

/-! ## 9. The skip restriction (AS:31) -/

-- LABEL: AUX (LTE: `lte_identity`, `c_mod3`): the unit block `4^(3^v)` has digit one at its cut `v+1`
theorem my42_unit_digit (v : Nat) : gstDigitS (4^(3^v)) (v+1) = 1 := by
  by_cases hv : v = 0
  · subst hv
    rw [Nat.pow_zero, Nat.pow_one]
    decide
  · have hlt := lte_identity v (by omega)
    have hc := c_mod3 v (by omega)
    have h1 : 1 < 3^(v+1) := by
      have := my42_three_pow_ge (v+1) (by omega)
      omega
    have hd : (1 + 3^(v+1) * c v) / 3^(v+1) = c v := by
      rw [Nat.add_mul_div_left _ _ (my42_pow_pos (v+1)), Nat.div_eq_of_lt h1, Nat.zero_add]
    show 4^(3^v) / 3^(v+1) % 3 = 1
    rw [hlt, hd, hc]

-- LABEL: NEW (S4 same law × LTE): digit `0` of the Navigation constant at level `v` is `u mod 3`
theorem my42_nav_mod_three (v u : Nat) (hu : 1 ≤ u) : gstNavigationConstant v u % 3 = u % 3 := by
  have h := op114_s4_odometer_cut_same_shiftS v 1 0 (u - 1)
  have hexp : 3^v * 1 + 3^(v + 0 + 1) * ((u - 1) / 3) + (u - 1) % 3 * 3^(v + 0) = 3^v * u := by
    rw [op114_s4_lifted_exponentS v 1 0 (u - 1), Nat.pow_zero, Nat.one_mul]
    congr 1
    omega
  rw [hexp, Nat.add_zero] at h
  show gstDigitS (4^(3^v * u)) (v + 1) = u % 3
  rw [h, op114_s4_navigation_digit_is_power_digit v 1 0, Nat.mul_one, Nat.add_zero, my42_unit_digit v]
  omega

-- LABEL: AUX (core arithmetic): `(1 + P·T) mod (3P) = 1 + P·(T mod 3)` for `1 < P`
theorem my42_residue_split (P T : Nat) (hP : 1 < P) : (1 + P * T) % (P * 3) = 1 + P * (T % 3) := by
  rw [Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hP, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hP, Nat.zero_add]

-- LABEL: NEW (S4 same law × LTE × the canonical tail decomposition): the residue of a skip below its cut
/-- **THE RESIDUE OF A SKIP.**  For `i = 3^v·u`: `4^i ≡ 1 + (u mod 3)·3^(v+1) (mod 3^(v+2))`. -/
theorem my42_skip_residue (v u : Nat) : 4^(3^v * u) % 3^(v+2) = 1 + (u % 3) * 3^(v+1) := by
  have h1 : 1 < 3^(v+1) := by
    have := my42_three_pow_ge (v+1) (by omega)
    omega
  by_cases hu : u = 0
  · subst hu
    have h2 := my42_three_pow_ge (v+2) (by omega)
    rw [Nat.mul_zero, Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < 3^(v+2))]
    omega
  · rw [canonical_tail_decomposition v u, show 3^(v+2) = 3^(v+1) * 3 from by
      rw [show v + 2 = (v + 1) + 1 from rfl, Nat.pow_succ], my42_residue_split (3^(v+1)) _ h1,
      show canonicalTail v u % 3 = gstNavigationConstant v u % 3 from rfl, my42_nav_mod_three v u (by omega),
      Nat.mul_comm (u % 3) (3^(v+1))]

-- LABEL: NEW (S1 prefix stability × S1 power residue × S4 same law): the Paradox Past of a skip at depth one
/-- **THE PAST OF A SKIP.**  For `1 ≤ v`: `Past_v(Nav(v,u), 1) = 3^(v+1)·(u mod 3)`.  S1's prefix stability makes the
Past depend only on `u mod 3`, S1's power-residue law identifies it with the residue of `4^(3^v·(u mod 3))` below
`3^(v+2)`, and `my42_skip_residue` (S4 same law × LTE) evaluates that residue. -/
theorem my42_skip_past (v u : Nat) (hv : 1 ≤ v) :
    gstParadoxPast v (gstNavigationConstant v u) 1 = (u % 3) * 3^(v+1) := by
  have hstab := op114_s1_paradox_past_prefix_stableS gstNavigationConstant
    gst_navigation_constant_origin_energyS v u 1 hv
  rw [hstab, Nat.pow_one]
  have hres := op114_s1_paradox_past_navigation_power_residueS v (u % 3) 1 hv
  have hsk := my42_skip_residue v (u % 3)
  rw [Nat.mod_mod] at hsk
  rw [Nat.pow_one, Nat.mod_mod, show v + 1 + 1 = v + 2 from rfl, hsk] at hres
  omega

-- LABEL: NEW (S4 odometer): digit `v+1` of `4^N` has period `3^(v+1)` in the exponent, for EVERY `N`
theorem my42_three_steps (v N : Nat) : gstDigitS (4^(N + 3^(v+1))) (v+1) = gstDigitS (4^N) (v+1) := by
  have hpow : 3^(v+1) = 3 * 3^v := by rw [Nat.pow_succ, Nat.mul_comm]
  have hlt : gstDigitS (4^N) (v+1) < 3 := Nat.mod_lt _ (by decide)
  have h1 : N + 3^(v+1) = (N + 3^v) + 3^v + 3^v := by
    rw [hpow]
    omega
  rw [h1, ← Nat.one_mul (3^v), op114_s4_odometer_law v _ 1 (by decide), op114_s4_odometer_law v _ 1 (by decide),
    op114_s4_odometer_law v _ 1 (by decide)]
  omega

-- LABEL: NEW (S4 odometer, by induction): the period law
theorem my42_digit_periodic (v : Nat) : ∀ (t N : Nat), gstDigitS (4^(N + 3^(v+1) * t)) (v+1) = gstDigitS (4^N) (v+1)
  | 0, N => by rw [Nat.mul_zero, Nat.add_zero]
  | t+1, N => by
      have h : N + 3^(v+1) * (t+1) = (N + 3^(v+1) * t) + 3^(v+1) := by
        rw [Nat.mul_succ, Nat.add_assoc]
      rw [h, my42_three_steps v (N + 3^(v+1) * t), my42_digit_periodic v t N]

-- LABEL: NEW (THE SKIP RESTRICTION, AS:31 — the digit of the skip world)
/-- **THE DIGIT OF THE SKIP WORLD.**  If `4^m ≡ 1 (mod 3^(v+2))` (the exact guard at any scale `≥ v+1`) and
`i = 3^v·u ≤ m`, then the genuine world `4^(m−i)` has at row `v+1` the digit `(−u) mod 3`. -/
theorem my42_skip_digit (v u m : Nat) (hm : 4^m % 3^(v+2) = 1) (hle : 3^v * u ≤ m) :
    gstDigitS (4^(m - 3^v * u)) (v+1) = (3 - u % 3) % 3 := by
  have hu3 : u % 3 < 3 := Nat.mod_lt _ (by decide)
  have h1 : 1 < 3^(v+1) := by
    have := my42_three_pow_ge (v+1) (by omega)
    omega
  have hd0 : gstDigitS (4^m) (v+1) = 0 := by
    have hsplit : 4^m = 1 + 3^(v+2) * (4^m / 3^(v+2)) := by
      have h := Nat.mod_add_div (4^m) (3^(v+2))
      rw [hm] at h
      omega
    show 4^m / 3^(v+1) % 3 = 0
    rw [hsplit, show 3^(v+2) = 3^(v+1) * 3 from by
      rw [show v + 2 = (v + 1) + 1 from rfl, Nat.pow_succ], Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (my42_pow_pos (v+1)), Nat.div_eq_of_lt h1]
    omega
  have hsplit : 3^v * u = 3^v * (u % 3) + 3^(v+1) * (u / 3) := by
    have h := op114_s4_trit_splitS v 0 u
    rw [Nat.add_zero, Nat.mul_comm (u % 3) (3^v)] at h
    omega
  have hle' : 3^v * (u % 3) ≤ m := by
    have := Nat.mul_le_mul_left (3^v) (Nat.mod_le u 3)
    omega
  have hM : m - 3^v * (u % 3) + (u % 3) * 3^v = m := by
    rw [Nat.mul_comm (u % 3) (3^v)]
    omega
  have hexp : m - 3^v * u + 3^(v+1) * (u / 3) = m - 3^v * (u % 3) := by omega
  have hodo := op114_s4_odometer_law v (m - 3^v * (u % 3)) (u % 3) hu3
  rw [hM, hd0] at hodo
  have hper := my42_digit_periodic v (u / 3) (m - 3^v * u)
  rw [hexp] at hper
  have hlt : gstDigitS (4^(m - 3^v * u)) (v+1) < 3 := Nat.mod_lt _ (by decide)
  omega

-- LABEL: NEW (THE SKIP RESTRICTION, AS:31): "every such skip with `u ≡ 1 mod 3` immediately fails"
/-- **THE FAILURE.**  What fails is the quietness of the smaller world (the hypothesis of the whole-roof descent):
`4^(m − 3^v·u)` carries a digit `2` at row `v+1`, so `noTernaryTwo (4^(m − 3^v·u)) = false`. -/
theorem my42_skip_fails (v u m : Nat) (h1 : u % 3 = 1) (hm : 4^m % 3^(v+2) = 1) (hle : 3^v * u ≤ m) :
    gstDigitS (4^(m - 3^v * u)) (v+1) = 2 ∧ noTernaryTwo (4^(m - 3^v * u)) = false := by
  have h := my42_skip_digit v u m hm hle
  rw [h1] at h
  refine ⟨by omega, ?_⟩
  have hq : ¬ op114_my34_quiet (4^(m - 3^v * u)) := by
    intro hq
    exact absurd h (hq (v+1))
  rw [op114_my34_quiet_iff_noTernaryTwo] at hq
  cases hb : noTernaryTwo (4^(m - 3^v * u)) with
  | true => exact absurd hb hq
  | false => rfl

-- LABEL: NEW (the survivors of the test): `u ≡ 2 mod 3` leaves digit one, `u ≡ 0 mod 3` leaves digit zero
/-- **THE SURVIVORS.**  A skip with `u ≡ 2 (mod 3)` leaves digit `1` at row `v+1`; a skip with `u ≡ 0 (mod 3)`
leaves digit `0`.  Neither is certified quiet beyond that row (AS:31: "the other sign is not certified quiet"). -/
theorem my42_skip_survives (v u m : Nat) (h2 : u % 3 = 2) (hm : 4^m % 3^(v+2) = 1) (hle : 3^v * u ≤ m) :
    gstDigitS (4^(m - 3^v * u)) (v+1) = 1 := by
  have h := my42_skip_digit v u m hm hle
  omega

-- LABEL: NEW (the survivors of the test)
theorem my42_skip_zero (v u m : Nat) (h0 : u % 3 = 0) (hm : 4^m % 3^(v+2) = 1) (hle : 3^v * u ≤ m) :
    gstDigitS (4^(m - 3^v * u)) (v+1) = 0 := by
  have h := my42_skip_digit v u m hm hle
  omega

-- LABEL: NEW (the guard): the exact guard with isolated lowest one at scale `s` gives the hypothesis at every `v ≤ s`
/-- **THE GUARD SUPPLIES THE HYPOTHESIS.**  If `4^m ≡ 1 + 3^(s+1) (mod 3^(s+2))` (AS:29, the exact guard with
isolated lowest one) then `4^m ≡ 1 (mod 3^(v+2))` for every `v ≤ s`. -/
theorem my42_guard_lt (s v m : Nat) (hv : v + 2 ≤ s + 1) (hg : 4^m % 3^(s+2) = 1 + 3^(s+1)) :
    4^m % 3^(v+2) = 1 := by
  have hd : 3^(v+2) ∣ 3^(s+2) := Nat.pow_dvd_pow 3 (by omega)
  have h1 := Nat.mod_mod_of_dvd (4^m) hd
  rw [hg] at h1
  have hd2 : 3^(v+2) ∣ 3^(s+1) := Nat.pow_dvd_pow 3 (by omega)
  obtain ⟨n, hn⟩ := hd2
  have h2 : 1 < 3^(v+2) := by
    have := my42_three_pow_ge (v+2) (by omega)
    omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2] at h1
  exact h1.symm

#print axioms my42_state_eq_graphCoupledState
#print axioms my42_mul_left_comm
#print axioms my42_pow_pos
#print axioms my42_nine_pow_ge
#print axioms my42_three_pow_ge
#print axioms my42_suffix_step
#print axioms my42_block_suffix
#print axioms my42_carryWord_succ
#print axioms my42_carryWord_eq_wide
#print axioms my42_carryWord_shift
#print axioms my42_carryWord_one_eq_wide
#print axioms my42_state_fields
#print axioms my42_invariant_eq_square
#print axioms my42_invariant
#print axioms my42_parentWord_is_suffix
#print axioms my42_affine_step
#print axioms my42_step
#print axioms my42_next_world
#print axioms my42_pow_succ_mul
#print axioms my42_canonical_seed
#print axioms my42_canonical_word
#print axioms my42_canonical_next
#print axioms my42_head_row
#print axioms my42_orientation_of_next
#print axioms my42_next_create_iff
#print axioms my42_head_event
#print axioms my42_quiet_invariant
#print axioms my42_quiet_create_iff
#print axioms my42_quiet_four_pow_one
#print axioms my42_quiet_four_pow_four
#print axioms my42_four_pow_five_not_quiet
#print axioms my42_unit_digit
#print axioms my42_nav_mod_three
#print axioms my42_residue_split
#print axioms my42_skip_residue
#print axioms my42_skip_past
#print axioms my42_three_steps
#print axioms my42_digit_periodic
#print axioms my42_skip_digit
#print axioms my42_skip_fails
#print axioms my42_skip_survives
#print axioms my42_skip_zero
#print axioms my42_guard_lt
