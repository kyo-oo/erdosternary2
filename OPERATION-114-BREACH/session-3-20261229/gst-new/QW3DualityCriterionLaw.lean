-- Operation 114, seat QW3 (GST-only law builder: the exact creation criterion of Duality, and the coupling of
-- the 2^j, 3^j, 6^j worlds).  Repository mathematics only: ErdosTernary2.lean (the monolith) and the root files
-- it imports transitively — GSTCanonicalSevenAxisBridge (digit3, carry4), GSTU2DEventTransport (HappyCell),
-- GSTHandwrittenBigNThreeWorldFactors (the three worlds), GSTGraphV2SixAdicOntologicalGeometry and
-- GSTGraphV2SixAdicSynchronizedShadows (the synchronized shadows) — plus the kernel-checked modules
-- PFDivisionFCarryGeometryLaw (the unified cell equation, the quiet move table, the carry-three entry law) and
-- S2MirrorLaw (the raw event classifications).  Every theorem below is a composition of repository theorems
-- with Lean core arithmetic; ingredient line numbers are in operation-114/reports/QW3.md.
-- Tactics: exact, apply, refine, intro, rw, rcases, obtain, induction, decide on closed numerals, omega.
-- No sorry / admit / axiom / native_decide / set_option.
-- The composition proofs were checked at 0 errors in core Lean 4.33.0-rc2 with the harness
-- operation-114/wave-16/QW3/QW3DualityCriterionLaw.harness.lean (verbatim definitions + the ingredient
-- statements as stand-ins); this file itself needs the repository's Mathlib build (CI lane).
import PFDivisionFCarryGeometryLaw
import S2MirrorLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)

/-! ## 1. The cells of the ×4 chart through which a digit two appears

A cell is the pair `(carry4 R p, digit3 R p)` of the sheet `R` at row `p`.  By the unified cell equation
(PF: `op114_pf_cell_horizontal`) the digit of the next sheet `4 * R` at row `p` is the output of that cell. -/

/-- The CREATE cells of the ×4 chart: the two cells of non-two digit whose output digit is two (masses 2 and 5;
the repository's CREATE law `gst_cell_create_iff_massV2S`, ErdosTernary2.lean L13031). -/
def op114_qw3_creationCell (C d : Nat) : Prop := (C = 2 ∧ d = 0) ∨ (C = 1 ∧ d = 1)

/-- The two-cells: the two Happy cells `(0,2)`, `(3,2)` (a digit two that SURVIVES the ×4 step) and the two
CREATE cells `(2,0)`, `(1,1)`.  A digit two appears on the next sheet exactly at these four cells. -/
def op114_qw3_twoCell (C d : Nat) : Prop := HappyCell C d ∨ op114_qw3_creationCell C d

/-- **THE CELL CRITERION.**  For a legal cell (`C < 4`, `d < 3`) the output digit is two exactly at the four
two-cells.  This is the repository's SURVIVE law (L13020: masses 8, 11 = cells `(0,2)`, `(3,2)`) together with
its CREATE law (L13031: masses 2, 5 = cells `(2,0)`, `(1,1)`). -/
theorem op114_qw3_cell_criterion (C d : Nat) (hC : C < 4) (hd : d < 3) :
    gstCellOutputV2S C d = 2 ↔ op114_qw3_twoCell C d := by
  have hs := gst_cell_survive_iff_massV2S C d hC hd
  have hc := gst_cell_create_iff_massV2S C d hC hd
  have hout : gstCellOutputV2S C d = (C + 4 * d) % 3 := rfl
  unfold gstCellMassV2S at hs hc
  rw [hout] at hs hc ⊢
  unfold op114_qw3_twoCell op114_qw3_creationCell HappyCell
  omega
#print axioms op114_qw3_cell_criterion

/-- **THE SURVIVAL HALF through the carry-three entry law.**  At a digit-two row the two survives the ×4 step
exactly when the entering carry is `0` or `3`.  Derivation: by the cell mass law the output is
`carry + 8 - 3 * next`, and by PF's carry-three entry law (`op114_pf_carry_three_entry`) the next carry is `3`
exactly when the entering carry is nonzero; so carry `0` gives output `8 - 3 * next` with `next ≤ 2`, i.e. `2`,
and a nonzero carry gives output `carry - 1`, which is two exactly for carry `3`. -/
theorem op114_qw3_survive_iff_carry (R p : Nat) (hd : digit3 R p = 2) :
    digit3 (4 * R) p = 2 ↔ (carry4 R p = 0 ∨ carry4 R p = 3) := by
  have hC := op114_pf_carry4_lt_four R p
  have hmass := op114_pf_cell_mass R p
  rw [hd] at hmass
  have hentry := op114_pf_carry_three_entry R p
  rw [hd, eq_self_iff_true, true_and] at hentry
  have hout := op114_pf_digit3_lt_three (4 * R) p
  omega
#print axioms op114_qw3_survive_iff_carry

/-- **THE ROW CRITERION (necessary and sufficient).**  For every `R` and every row `p`: the next sheet `4 * R`
has a digit two at row `p` if and only if the cell of `R` at row `p` is one of the four two-cells
`(0,2), (3,2), (1,1), (2,0)`.  The digit-two rows are the survival half (previous theorem); the quiet rows are
PF's CREATE read `op114_pf_quiet_create_iff` (the quiet move table, `op114_pf_quiet_move_table`). -/
theorem op114_qw3_row_criterion (R p : Nat) :
    digit3 (4 * R) p = 2 ↔ op114_qw3_twoCell (carry4 R p) (digit3 R p) := by
  by_cases hd : digit3 R p = 2
  · rw [op114_qw3_survive_iff_carry R p hd]
    constructor
    · intro h
      exact Or.inl ⟨hd, h⟩
    · intro h
      rcases h with ⟨hd2, hc⟩
      exact hc
  · rw [op114_pf_quiet_create_iff R p hd]
    constructor
    · intro h
      rcases h with ⟨h2, h0⟩ | ⟨h1, h1d⟩
      · exact Or.inr (Or.inl ⟨h2, h0⟩)
      · exact Or.inr (Or.inr ⟨h1, h1d⟩)
    · intro h
      rcases h with (⟨hd2, hc⟩ | hcell)
      · exact absurd hd2 hd
      · rcases hcell with ⟨h2, h0⟩ | ⟨h1, h1d⟩
        · exact Or.inl ⟨h2, h0⟩
        · exact Or.inr ⟨h1, h1d⟩
#print axioms op114_qw3_row_criterion

/-- The repository's event classification: the two-cells are exactly the SURVIVE and CREATE cells of the Ω
event lattice (`gstOmegaEventOfState`, L8033), read through the raw classifications L8044 and S2. -/
theorem op114_qw3_two_cell_iff_event (C d : Nat) (hC : C < 4) (hd : d < 3) :
    op114_qw3_twoCell C d ↔
      (gstOmegaEventOfState ⟨paradoxEnergy := 0, descent := 0, childCarry := 0, childDigit := 0,
          affineCarry := 0, parentCarry := C, parentDigit := d, bridgeResidue := 0, cascadeDepth := 0⟩ =
          GSTOmegaEvent.survive ∨
       gstOmegaEventOfState ⟨paradoxEnergy := 0, descent := 0, childCarry := 0, childDigit := 0,
          affineCarry := 0, parentCarry := C, parentDigit := d, bridgeResidue := 0, cascadeDepth := 0⟩ =
          GSTOmegaEvent.create) := by
  obtain ⟨w, hwC, hwD⟩ : ∃ w : GSTOmegaState, w.parentCarry = C ∧ w.parentDigit = d :=
    ⟨GSTOmegaState.mk 0 0 0 0 0 C d 0 0, rfl, rfl⟩
  have hout : gstOmegaParentOutputDigit w = gstCellOutputV2S C d := by
    rw [gst_omega_parent_output_digit_eq_cell_outputV2S w, hwC, hwD]
  have hsurv := gst_omega_event_survive_iff_raw w
  have hcrea := gst_omega_event_create_iff_raw w
  rw [hwD, hout] at hsurv hcrea
  constructor
  · intro h
    have ho := (op114_qw3_cell_criterion C d hC hd).1 h
    by_cases hd2 : d = 2
    · exact Or.inl (hsurv.2 ⟨hd2, ho⟩)
    · exact Or.inr (hcrea.2 ⟨hd2, ho⟩)
  · intro h
    rcases h with h | h
    · exact (op114_qw3_cell_criterion C d hC hd).2 (hsurv.1 h).2
    · exact (op114_qw3_cell_criterion C d hC hd).2 (hcrea.1 h).2
#print axioms op114_qw3_two_cell_iff_event

/-! ## 2. Duality: the monolith's creation hypothesis is exactly the survival half -/

/-- The monolith's `gst_duality` hypothesis `h_creation` (ErdosTernary2.lean L3881), verbatim, as a predicate. -/
def op114_qw3_hCreation (R : Nat) : Prop :=
  ∃ p : Nat, 1 ≤ p ∧ R / 3^p % 3 = 2 ∧
    ((4 * (R % 3^p)) / 3^p % 3 = 0 ∨
     ((4 * (R % 3^p)) / 3^p % 3 = 1 ∧ R / 3^(p+1) % 3 = 2))

/-- The survival half of the criterion: a row `p ≥ 1` whose cell is Happy (a digit two that survives). -/
def op114_qw3_survivalRow (R : Nat) : Prop := ∃ p : Nat, 1 ≤ p ∧ HappyCell (carry4 R p) (digit3 R p)

/-- The creation half of the criterion: a row whose cell is a CREATE cell. -/
def op114_qw3_creationRow (R : Nat) : Prop := ∃ p : Nat, op114_qw3_creationCell (carry4 R p) (digit3 R p)

/-- **`h_creation` IS THE SURVIVAL HALF.**  The monolith's hypothesis is equivalent to: some row `p ≥ 1` of `R`
carries a Happy cell.  Its second disjunct (carry `1` at a digit two whose next digit is also two) is, by PF's
carry-three entry law, the Happy cell `(3,2)` of the NEXT row — so it adds nothing to the first disjunct. -/
theorem op114_qw3_h_creation_iff_survival_row (R : Nat) :
    op114_qw3_hCreation R ↔ op114_qw3_survivalRow R := by
  constructor
  · rintro ⟨p, hp1, hd2, (h0 | ⟨h1, hnext⟩)⟩
    · have h0' : carry4 R p % 3 = 0 := h0
      have hc := op114_pf_carry4_lt_four R p
      exact ⟨p, hp1, hd2, ⟨hd2, by omega⟩⟩
    · have h1' : carry4 R p % 3 = 1 := h1
      have hc := op114_pf_carry4_lt_four R p
      have hd2' : digit3 R p = 2 := hd2
      have hne : carry4 R p ≠ 0 := by omega
      have hentry : carry4 R (p + 1) = 3 := (op114_pf_carry_three_entry R p).2 ⟨hd2', hne⟩
      have hnext' : digit3 R (p + 1) = 2 := hnext
      exact ⟨p + 1, by omega, hnext', Or.inr hentry⟩
  · rintro ⟨p, hp1, hd2, (h0 | h3)⟩
    · refine ⟨p, hp1, hd2, Or.inl ?_⟩
      show carry4 R p % 3 = 0
      rw [h0]
    · refine ⟨p, hp1, hd2, Or.inl ?_⟩
      show carry4 R p % 3 = 0
      rw [h3]
#print axioms op114_qw3_h_creation_iff_survival_row

/-- The monolith's `gst_duality` (L3880) applies whenever `h_creation` holds: its other hypothesis
`hasTernaryTwo R = true` is a consequence of `h_creation` itself. -/
theorem op114_qw3_gst_duality_of_h_creation (R : Nat) (hR : R % 3 = 1) (h : op114_qw3_hCreation R) :
    hasTernaryTwo (4 * R) = true := by
  obtain ⟨p, hp1, hd2, hc⟩ := h
  exact gst_duality R hR (hasTernaryTwo_of_digit R p hd2) ⟨p, hp1, hd2, hc⟩
#print axioms op114_qw3_gst_duality_of_h_creation

/-- **THE EXACT EXISTENCE FORM (under the monolith's own hypothesis `R % 3 = 1`).**  The next sheet `4 * R` has
a digit two if and only if `h_creation` holds OR some row of `R` is a CREATE cell.  So `h_creation` is
sufficient (the monolith's `gst_duality`) and necessary only up to the creation half; the row-0 survival case
is excluded by `R % 3 = 1`. -/
theorem op114_qw3_has_two_iff (R : Nat) (hR : R % 3 = 1) :
    hasTernaryTwo (4 * R) = true ↔ (op114_qw3_hCreation R ∨ op114_qw3_creationRow R) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hasTernaryTwo_pos (4 * R) h
    have hp' : digit3 (4 * R) p = 2 := hp
    rcases (op114_qw3_row_criterion R p).1 hp' with ⟨hd2, hc⟩ | hcell
    · by_cases hp0 : p = 0
      · subst hp0
        have hd0 : R / 3^0 % 3 = 2 := hd2
        rw [Nat.pow_zero, Nat.div_one] at hd0
        omega
      · exact Or.inl ((op114_qw3_h_creation_iff_survival_row R).2 ⟨p, by omega, hd2, hc⟩)
    · exact Or.inr ⟨p, hcell⟩
  · rintro (h | ⟨p, hcell⟩)
    · exact op114_qw3_gst_duality_of_h_creation R hR h
    · exact hasTernaryTwo_of_digit (4 * R) p ((op114_qw3_row_criterion R p).2 (Or.inr hcell))
#print axioms op114_qw3_has_two_iff

/-- Decided non-existence of an `h_creation` witness: no row `1 ≤ p < n` works (decided) and `R < 3^n`
kills every row `p ≥ n` (there `R / 3^p = 0`). -/
theorem op114_qw3_h_creation_none_of_decided (R n : Nat) (hlt : R < 3^n)
    (hrows : ∀ p, 1 ≤ p → p < n →
      ¬ (R / 3^p % 3 = 2 ∧ ((4 * (R % 3^p)) / 3^p % 3 = 0 ∨
         ((4 * (R % 3^p)) / 3^p % 3 = 1 ∧ R / 3^(p+1) % 3 = 2)))) :
    ¬ op114_qw3_hCreation R := by
  rintro ⟨p, hp1, hd2, hc⟩
  rcases Nat.lt_or_ge p n with hlt' | hge
  · exact hrows p hp1 hlt' ⟨hd2, hc⟩
  · have hpow : 3^n ≤ 3^p := Nat.pow_le_pow_of_le (by decide : 1 < 3) hge
    have hd0 : R / 3^p = 0 := Nat.div_eq_of_lt (by omega)
    rw [hd0] at hd2
    exact absurd hd2 (by decide)
#print axioms op114_qw3_h_creation_none_of_decided

/-- **INSTANCE k = 2.**  `R = 4^2 = 16 = 121_3`: `h_creation` FAILS, yet `4 * R = 64 = 2101_3` has a digit two —
it is CREATED at row 3 through the cell `(2,0)` of `16` (a creation cell, not a Happy cell). -/
theorem op114_qw3_instance_k2 :
    ¬ op114_qw3_hCreation 16 ∧ hasTernaryTwo (4 * 16) = true ∧
      op114_qw3_creationCell (carry4 16 3) (digit3 16 3) ∧ digit3 (4 * 16) 3 = 2 ∧
      ¬ HappyCell (carry4 16 3) (digit3 16 3) ∧
      (4 : Nat) ^ 2 = 16 ∧ (4 : Nat) ^ 3 = 4 * 16 := by
  refine ⟨op114_qw3_h_creation_none_of_decided 16 3 (by decide) ?_, hasTernaryTwo_of_digit (4 * 16) 3 (by decide),
    Or.inl ⟨by decide, by decide⟩, by decide, fun h => by
      have h1 := h.1
      have h2 := h.2
      exact absurd h1 (by decide), by decide, by decide⟩
  intro p hp1 hp3
  have hp : p = 1 ∨ p = 2 := by omega
  rcases hp with rfl | rfl <;> decide
#print axioms op114_qw3_instance_k2

/-- **INSTANCE k = 7.**  `R = 4^7 = 16384 = 211110211_3`: `h_creation` FAILS (its two digits two are destroyed),
yet `4 * R = 4^8 = 10022220021_3` has five digits two — CREATED through the cell `(1,1)` (rows 1, 4, 5, 6, 7). -/
theorem op114_qw3_instance_k7 :
    ¬ op114_qw3_hCreation 16384 ∧ hasTernaryTwo (4 * 16384) = true ∧
      op114_qw3_creationCell (carry4 16384 4) (digit3 16384 4) ∧ digit3 (4 * 16384) 4 = 2 ∧
      ¬ HappyCell (carry4 16384 4) (digit3 16384 4) ∧
      (4 : Nat) ^ 7 = 16384 ∧ (4 : Nat) ^ 8 = 4 * 16384 := by
  refine ⟨op114_qw3_h_creation_none_of_decided 16384 9 (by decide) ?_,
    hasTernaryTwo_of_digit (4 * 16384) 4 (by decide), Or.inr ⟨by decide, by decide⟩, by decide, fun h => by
      have h1 := h.1
      exact absurd h1 (by decide), by decide, by decide⟩
  intro p hp1 hp9
  have hp : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
#print axioms op114_qw3_instance_k7

/-- **INSTANCE k = 9 (correcting G02 item 7).**  `R = 4^9 = 262144 = 111022121001_3`: here `h_creation` HOLDS —
the digit two at row 7 sits in the Happy cell `(3,2)` and SURVIVES to row 7 of `4 * R = 4^10 = 1222021101011_3`
(the other digits two of `4^10`, at rows 9, 10, 11, are CREATED through the cell `(1,1)`).  So `k = 9` is NOT an
instance of "h_creation fails although `4R` has a digit two"; G02's script tested `carry = 0` where the monolith
tests `carry % 3 = 0`. -/
theorem op114_qw3_instance_k9 :
    op114_qw3_hCreation 262144 ∧ hasTernaryTwo (4 * 262144) = true ∧
      HappyCell (carry4 262144 7) (digit3 262144 7) ∧ carry4 262144 7 = 3 ∧ digit3 (4 * 262144) 7 = 2 ∧
      op114_qw3_creationCell (carry4 262144 9) (digit3 262144 9) ∧ digit3 (4 * 262144) 9 = 2 ∧
      op114_qw3_creationCell (carry4 262144 10) (digit3 262144 10) ∧ digit3 (4 * 262144) 10 = 2 ∧
      op114_qw3_creationCell (carry4 262144 11) (digit3 262144 11) ∧ digit3 (4 * 262144) 11 = 2 ∧
      (4 : Nat) ^ 9 = 262144 ∧ (4 : Nat) ^ 10 = 4 * 262144 := by
  exact ⟨⟨7, by decide, by decide, Or.inl (by decide)⟩, hasTernaryTwo_of_digit (4 * 262144) 7 (by decide),
    ⟨by decide, Or.inr (by decide)⟩, by decide, by decide, Or.inr ⟨by decide, by decide⟩, by decide,
    Or.inr ⟨by decide, by decide⟩, by decide, Or.inr ⟨by decide, by decide⟩, by decide, by decide, by decide⟩
#print axioms op114_qw3_instance_k9
