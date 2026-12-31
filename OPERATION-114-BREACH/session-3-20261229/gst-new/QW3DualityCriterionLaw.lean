-- Operation 114, seat QW3 (GST-only law builder: the exact creation criterion of Duality, and the coupling of
-- the 2^j, 3^j, 6^j worlds).  Repository mathematics only: ErdosTernary2.lean (the monolith) and the root files
-- it imports transitively — GSTCanonicalSevenAxisBridge (digit3, carry4), GSTU2DEventTransport (HappyCell),
-- GSTGraphV2SixAdicOntologicalGeometry and GSTGraphV2SixAdicSynchronizedShadows (the synchronized shadows) — plus
-- the kernel-checked modules PFDivisionFCarryGeometryLaw (the unified cell equation, the quiet move table, the
-- carry-three entry law) and S2MirrorLaw (the raw event classifications), and the four three-world definitions of
-- the root file GSTHandwrittenBigNThreeWorldFactors (section 0: verbatim copies, same names).  Every theorem below
-- is a composition of repository theorems with Lean core arithmetic; ingredient line numbers are in
-- operation-114/reports/QW3.md.
-- Tactics: exact, apply, refine, intro, rw, rcases, obtain, induction, decide on closed numerals, omega; simp only
-- at the base case of the Finset.range induction (as the monolith does, ErdosTernary2.lean L11513).
-- No sorry / admit / axiom / native_decide / set_option.
-- The composition proofs were checked at 0 errors in core Lean 4.33.0-rc2 with the harness
-- operation-114/wave-18/RQ/QW3/ (verbatim definitions + the ingredient statements as stand-ins); this file
-- itself needs the repository's Mathlib build (CI lane).
-- REPAIR (wave-18/RX): the three-world declarations live in the root module GSTHandwrittenBigNThreeWorldFactors,
-- which ErdosTernary2 does not import transitively (the lane reported them unknown); that module was imported here.
-- REPAIR (wave-18/RQ): that root module does not build on the kernel lane (it imports
-- GSTHandwrittenPrefixOneLivePackage), so the import is REMOVED and the file is self-contained: section 0 repeats the
-- four three-world definitions of GSTHandwrittenBigNThreeWorldFactors.lean verbatim (L24, L27, L30, L112) under the same
-- names and re-proves its three laws (L51, L57, L118) under the same names, from Lean core Nat lemmas and the repository's
-- own Finset.range step.  No theorem statement of this file changed; nothing was deleted.
import PFDivisionFCarryGeometryLaw
import S2MirrorLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)

/-! ## 0. The three worlds, self-contained (wave-18/RQ)

The root module `GSTHandwrittenBigNThreeWorldFactors` is NOT imported (it does not build on the kernel lane).
Its four definitions are repeated VERBATIM — same names, same bodies, source line numbers given — and its three
laws are re-proved under the same names, from Lean core `Nat` lemmas and the repository's own `Finset.range` step
(`Finset.sum_range_succ`, ErdosTernary2.lean L11516).  The statements of sections 3-4 below are therefore unchanged. -/

/-- Binary-world exponential factor (GSTHandwrittenBigNThreeWorldFactors.lean L24, verbatim). -/
def gstBinaryWorldFactorS (j : Nat) : Nat := 2^j

/-- Ternary-world exponential factor (GSTHandwrittenBigNThreeWorldFactors.lean L27, verbatim). -/
def gstTernaryWorldFactorS (j : Nat) : Nat := 3^j

/-- Mixed six-state-world exponential factor (GSTHandwrittenBigNThreeWorldFactors.lean L30, verbatim). -/
def gstMixedWorldFactorS (j : Nat) : Nat := 6^j

/-- The mixed world is not an independent scale: at every natural depth it is exactly the product of the binary and
ternary exponential factors (GSTHandwrittenBigNThreeWorldFactors.lean L51, statement verbatim).  Induction on `j`
with `Nat.pow_succ`, `Nat.mul_comm`, `Nat.mul_assoc`. -/
theorem gst_three_world_factor_rawS (j : Nat) :
    6^j = 2^j * 3^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    have h6 : (6 : Nat) = 2 * 3 := rfl
    rw [h6, Nat.mul_assoc (2 ^ j) (3 ^ j) (2 * 3), ← Nat.mul_assoc (3 ^ j) 2 3,
      Nat.mul_comm (3 ^ j) 2, Nat.mul_assoc 2 (3 ^ j) 3,
      ← Nat.mul_assoc (2 ^ j) 2 (3 ^ j * 3)]
#print axioms gst_three_world_factor_rawS

/-- Named-factor form of the same exact three-world identity (L57, statement verbatim). -/
theorem gst_three_world_mixed_factor_exactS (j : Nat) :
    gstMixedWorldFactorS j =
      gstBinaryWorldFactorS j * gstTernaryWorldFactorS j := by
  unfold gstMixedWorldFactorS gstBinaryWorldFactorS gstTernaryWorldFactorS
  exact gst_three_world_factor_rawS j
#print axioms gst_three_world_mixed_factor_exactS

/-- Literal joined prefix from the handwritten equation (L112, verbatim).  Every completed microscopic world before
BIG-N contributes the aligned factor `2^j * 3^j`, weighted by the five-unit full SURVIVE mass. -/
def gstHandwrittenThreeWorldJoinedPrefixS (K : Nat) : Nat :=
  5 * Finset.sum (Finset.range K)
    (fun j => gstBinaryWorldFactorS j * gstTernaryWorldFactorS j)

/-- The three exponent worlds collapse exactly to the mixed six-world geometric prefix: `5 * Σ_{j<K} 6^j = 6^K - 1`
(L118, statement verbatim).  Proof as in the repository: induction on `K` with the `Finset.range` step
`Finset.sum_range_succ` (ErdosTernary2.lean L11516); `2^K * 3^K = 6^K` is the first law above. -/
theorem gst_handwritten_three_world_joined_prefix_closedS (K : Nat) :
    gstHandwrittenThreeWorldJoinedPrefixS K = 6^K - 1 := by
  unfold gstHandwrittenThreeWorldJoinedPrefixS
  unfold gstBinaryWorldFactorS gstTernaryWorldFactorS
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih, ← gst_three_world_factor_rawS K, Nat.pow_succ]
      have hp : 0 < 6^K := Nat.pow_pos (by decide)
      omega
#print axioms gst_handwritten_three_world_joined_prefix_closedS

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
      rcases h with hs | hc
      · exact hs.2
      · rcases hc with h | h
        · exact absurd h.2 (by omega)
        · exact absurd h.2 (by omega)
  · rw [op114_pf_quiet_create_iff R p hd]
    constructor
    · intro h
      rcases h with ⟨h2, h0⟩ | ⟨h1, h1d⟩
      · exact Or.inr (Or.inl ⟨h2, h0⟩)
      · exact Or.inr (Or.inr ⟨h1, h1d⟩)
    · intro h
      rcases h with hsurv | hcrea
      · exact absurd hsurv.1 hd
      · rcases hcrea with h | h
        · exact Or.inl ⟨h.1, h.2⟩
        · exact Or.inr ⟨h.1, h.2⟩
#print axioms op114_qw3_row_criterion

/-- The repository's event classification: the two-cells are exactly the SURVIVE and CREATE cells of the Ω
event lattice (`gstOmegaEventOfState`, L8033), read through the raw classifications L8044 and S2. -/
theorem op114_qw3_two_cell_iff_event (C d : Nat) (hC : C < 4) (hd : d < 3) (w : GSTOmegaState)
    (hwC : w.parentCarry = C) (hwD : w.parentDigit = d) :
    op114_qw3_twoCell C d ↔
      (gstOmegaEventOfState w = GSTOmegaEvent.survive ∨ gstOmegaEventOfState w = GSTOmegaEvent.create) := by
  have hout : gstOmegaParentOutputDigit w = gstCellOutputV2S C d := by
    rw [gst_omega_parent_output_digit_eq_cell_outputV2S w, hwC, hwD]
  have hsurv := gst_omega_event_survive_iff_raw w
  have hcrea := gst_omega_event_create_iff_raw w
  rw [hwD, hout] at hsurv hcrea
  constructor
  · intro h
    have ho := (op114_qw3_cell_criterion C d hC hd).2 h
    by_cases hd2 : d = 2
    · exact Or.inl (hsurv.2 ⟨hd2, ho⟩)
    · exact Or.inr (hcrea.2 ⟨hd2, ho⟩)
  · intro h
    rcases h with h | h
    · exact (op114_qw3_cell_criterion C d hC hd).1 (hsurv.1 h).2
    · exact (op114_qw3_cell_criterion C d hC hd).1 (hcrea.1 h).2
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
      exact ⟨p, hp1, hd2, by omega⟩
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

/-! ## 3. Coupling of the 2^j, 3^j, 6^j worlds (G02 T1-T5 with the repository's names) -/

/-- `digit3` (SevenAxisBridge L22) and the monolith's `gstDigit` (L4769) are the same function. -/
theorem op114_qw3_digit3_eq_gstDigit (R p : Nat) : digit3 R p = gstDigit R p := rfl
#print axioms op114_qw3_digit3_eq_gstDigit

/-- T4: a power of four is a power of two; below saturation `N ≤ 2K` its cardinal residue carries no information. -/
theorem op114_qw3_four_pow_eq_two_pow (K : Nat) : 4 ^ K = 2 ^ (2 * K) := by
  rw [Nat.pow_mul]
#print axioms op114_qw3_four_pow_eq_two_pow

theorem op114_qw3_four_pow_dyadic (K N : Nat) (hN : N ≤ 2 * K) : 4 ^ K % 2 ^ N = 0 := by
  rw [op114_qw3_four_pow_eq_two_pow]
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow (2 : Nat) hN)
#print axioms op114_qw3_four_pow_dyadic

/-- T5 (a): the mixed world is the ternary world with `j` zeros appended (repository L57, L51). -/
theorem op114_qw3_mixed_world_eq (j : Nat) :
    gstMixedWorldFactorS j = gstBinaryWorldFactorS j * gstTernaryWorldFactorS j :=
  gst_three_world_mixed_factor_exactS j
#print axioms op114_qw3_mixed_world_eq

theorem op114_qw3_mul_mod_mul_right (a b n : Nat) (ha : 0 < a) (hn : 0 < n) :
    (a * b) % (a * n) = a * (b % n) := by
  have h := Nat.div_add_mod b n
  have h2 : a * b = a * (n * (b / n) + b % n) := congrArg (fun x => a * x) h.symm
  rw [Nat.mul_add, ← Nat.mul_assoc] at h2
  rw [h2, Nat.add_comm, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt b hn) ha)]
#print axioms op114_qw3_mul_mod_mul_right

/-- T5 (b): for `2K ≥ j` the 6^j-world residue of `4^K` is the 3^j-world residue of `4^K / 2^j`, with `j` zeros
appended — the mixed world carries exactly the information of the ternary world. -/
theorem op114_qw3_six_world_residue (K j : Nat) (hj : j ≤ 2 * K) :
    4 ^ K % 6 ^ j = gstBinaryWorldFactorS j * ((4 ^ K / gstBinaryWorldFactorS j) % gstTernaryWorldFactorS j) := by
  have h2 : (0 : Nat) < 2 ^ j := Nat.pow_pos (by decide)
  have h3 : (0 : Nat) < 3 ^ j := Nat.pow_pos (by decide)
  have hdvd : 2 ^ j ∣ 4 ^ K := by
    rw [op114_qw3_four_pow_eq_two_pow]; exact Nat.pow_dvd_pow (2 : Nat) hj
  have hq : 4 ^ K = 2 ^ j * (4 ^ K / 2 ^ j) := (Nat.mul_div_cancel' hdvd).symm
  have hq' : 4 ^ K % (2 ^ j * 3 ^ j) = 2 ^ j * (4 ^ K / 2 ^ j) % (2 ^ j * 3 ^ j) := by rw [← hq]
  unfold gstBinaryWorldFactorS gstTernaryWorldFactorS
  rw [gst_three_world_factor_rawS j, hq', op114_qw3_mul_mod_mul_right _ _ _ h2 h3]
#print axioms op114_qw3_six_world_residue

/-- T5 (c): the triadic shadow of a mixed-world residue is the ternary residue itself. -/
theorem op114_qw3_six_residue_triadic (X j : Nat) : X % 6 ^ j % 3 ^ j = X % 3 ^ j :=
  Nat.mod_mod_of_dvd X ⟨2 ^ j, by rw [gst_three_world_factor_rawS j]; exact Nat.mul_comm (2 ^ j) (3 ^ j)⟩
#print axioms op114_qw3_six_residue_triadic

/-- Geometric series (repository L118, `5 * sum_{j<K} 6^j = 6^K - 1`) in step form. -/
theorem op114_qw3_geometric_step (K : Nat) :
    gstHandwrittenThreeWorldJoinedPrefixS (K + 1) = 6 * gstHandwrittenThreeWorldJoinedPrefixS K + 5 := by
  have h0 : (0 : Nat) < 6 ^ K := Nat.pow_pos (by decide)
  have h1 : 6 ^ (K + 1) = 6 ^ K * 6 := Nat.pow_succ 6 K
  rw [gst_handwritten_three_world_joined_prefix_closedS (K + 1), gst_handwritten_three_world_joined_prefix_closedS K, h1]
  omega
#print axioms op114_qw3_geometric_step

/-- T2: the cardinal identity as stated in the repository (`d_identity`, L967), solved for `3^(2^j)`. -/
theorem op114_qw3_cardinal_identity (j : Nat) (hj : 1 ≤ j) : 3 ^ (2 ^ j) = 1 + 2 ^ (j + 2) * d j := by
  have h := d_identity j hj
  have hpos := three_pow_2j_pos j
  obtain ⟨P, hP⟩ : ∃ P, 2 ^ (j + 2) * d j = P := ⟨_, rfl⟩
  rw [hP] at h
  omega
#print axioms op114_qw3_cardinal_identity

/-- T3: the reciprocal encoding `3^(s+1) * Q_s(j) + 1 = 2^M`, `M = 2 * 3^s * j`, for the repository's
`gstNavigationConstant` (L5102) through its decomposition law (L5220). -/
theorem op114_qw3_reciprocal_encoding (s j : Nat) (hs : 1 ≤ s) :
    3 ^ (s + 1) * gstNavigationConstant s j + 1 = 2 ^ (2 * (3 ^ s * j)) := by
  have h := gst_navigation_decomposition s j hs
  rw [op114_qw3_four_pow_eq_two_pow] at h
  rw [h]
  exact Nat.add_comm (3 ^ (s + 1) * gstNavigationConstant s j) 1
#print axioms op114_qw3_reciprocal_encoding

/-- T1 in the repository's vocabulary: six-adic resolution IS simultaneous dyadic and triadic resolution
(GSTGraphV2SixAdicSynchronizedShadows.lean L44). -/
theorem op114_qw3_synchronized_shadows (k : Nat) (x y : Int) :
    GSTGraphV2SixAdicOntologicalGeometry.SixAdicIsoAt k x y ↔
      (GSTGraphV2SixAdicOntologicalGeometry.DyadicShadowAt k x y ∧
        GSTGraphV2SixAdicOntologicalGeometry.TriadicShadowAt k x y) :=
  GSTGraphV2SixAdicSynchronizedShadows.six_iso_iff_synchronized_shadows
#print axioms op114_qw3_synchronized_shadows

/-! ## 4. Composition: the creation criterion transported along the 6^j world -/

/-- The repository's prefix-digit law (`gst_affine_prefix_digit`, L5420) in cell vocabulary: the digits of `X`
below row `k` are those of `X mod 3^k`. -/
theorem op114_qw3_digit_of_residue (X k p : Nat) (hp : p < k) : digit3 (X % 3 ^ k) p = digit3 X p := by
  have h := gst_affine_prefix_digit (X % 3 ^ k) 1 (X / 3 ^ k) k p hp
  have hX : X % 3 ^ k + 3 ^ k * 1 * (X / 3 ^ k) = X := by
    rw [Nat.mul_one]; exact Nat.mod_add_div X (3 ^ k)
  rw [hX] at h
  exact h.symm
#print axioms op114_qw3_digit_of_residue

theorem op114_qw3_carry_of_residue (X k p : Nat) (hp : p ≤ k) : carry4 (X % 3 ^ k) p = carry4 X p := by
  have hd : 3 ^ p ∣ 3 ^ k := Nat.pow_dvd_pow (3 : Nat) hp
  show (4 * (X % 3 ^ k % 3 ^ p)) / 3 ^ p = (4 * (X % 3 ^ p)) / 3 ^ p
  rw [Nat.mod_mod_of_dvd X hd]
#print axioms op114_qw3_carry_of_residue

/-- **THE CRITERION IN THE 6^j WORLD.**  At every row `p < j` both sides of the row criterion are read from the
6^j-world residues `R mod 6^j` and `4 * R mod 6^j` alone. -/
theorem op114_qw3_criterion_in_six_world (R j p : Nat) (hp : p < j) :
    digit3 (4 * R % 6 ^ j) p = 2 ↔
      op114_qw3_twoCell (carry4 (R % 6 ^ j) p) (digit3 (R % 6 ^ j) p) := by
  have e1 : digit3 (4 * R % 6 ^ j) p = digit3 (4 * R) p := by
    have h1 := op114_qw3_digit_of_residue (4 * R % 6 ^ j) j p hp
    have h2 := op114_qw3_six_residue_triadic (4 * R) j
    have h3 := op114_qw3_digit_of_residue (4 * R) j p hp
    rw [h2] at h1
    rw [← h1, h3]
  have e2 : digit3 (R % 6 ^ j) p = digit3 R p := by
    have h1 := op114_qw3_digit_of_residue (R % 6 ^ j) j p hp
    have h2 := op114_qw3_six_residue_triadic R j
    have h3 := op114_qw3_digit_of_residue R j p hp
    rw [h2] at h1
    rw [← h1, h3]
  have e3 : carry4 (R % 6 ^ j) p = carry4 R p := by
    have h := op114_qw3_carry_of_residue (R % 6 ^ j) j p (by omega)
    rw [op114_qw3_six_residue_triadic R j] at h
    have h' := op114_qw3_carry_of_residue R j p (by omega)
    rw [← h, h']
  rw [e1, e2, e3, op114_qw3_row_criterion R p]
#print axioms op114_qw3_criterion_in_six_world

/-- Power form: the twos of `4^(K+1)` below row `j` are decided by the 6^j-world residues of `4^K`. -/
theorem op114_qw3_criterion_in_six_world_power (K j p : Nat) (hp : p < j) :
    digit3 (4 ^ (K + 1) % 6 ^ j) p = 2 ↔
      op114_qw3_twoCell (carry4 (4 ^ K % 6 ^ j) p) (digit3 (4 ^ K % 6 ^ j) p) := by
  have h4 : 4 ^ (K + 1) = 4 * 4 ^ K := by rw [Nat.pow_succ 4 K]; exact Nat.mul_comm (4 ^ K) 4
  rw [h4]
  exact op114_qw3_criterion_in_six_world (4 ^ K) j p hp
#print axioms op114_qw3_criterion_in_six_world_power

/-- The same, with the residue written as the 3^j world with `j` zeros appended (T5 (b)). -/
theorem op114_qw3_criterion_via_ternary_residue (K j p : Nat) (hj : j ≤ 2 * K) (hp : p < j) :
    digit3 (4 ^ (K + 1) % 6 ^ j) p = 2 ↔
      op114_qw3_twoCell
        (carry4 (gstBinaryWorldFactorS j * ((4 ^ K / gstBinaryWorldFactorS j) % gstTernaryWorldFactorS j)) p)
        (digit3 (gstBinaryWorldFactorS j * ((4 ^ K / gstBinaryWorldFactorS j) % gstTernaryWorldFactorS j)) p) := by
  rw [op114_qw3_criterion_in_six_world_power K j p hp, op114_qw3_six_world_residue K j hj]
#print axioms op114_qw3_criterion_via_ternary_residue
