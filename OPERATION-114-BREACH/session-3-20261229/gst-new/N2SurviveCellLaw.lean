/-
N2SurviveCellLaw.lean — THE SURVIVE-CELL LAW (Operation 114, wave 20, seat N2).

Boss's vocabulary (BOSS-PALETTE): GST graph, cell (carry, digit), Happy Gate / Happy cell, CREATE / DESTROY /
SURVIVE / NEITHER, Navigation witness, bad space (complete-bad trace), Ω∞ orbit, residual termination,
cardinal mirror (CREATE ↔ DESTROY, SURVIVE fixed), micro bridge table (×4 as two ×2 events), origin trit,
renormalization.  Repository mathematics only: ErdosTernary2.lean (GSTSpace / gstCarry / gstDigit / gstSpaceAt
L4759-4781, gstStepCarry / gstOutputDigit L4871-4874, GSTBadPair L4996, GSTNavigationWitness L5108,
GSTCompleteBadTrace L8484, the Ω∞ block L6777-7062 and L7220-7272, the event type and classifier L8023-8089),
the root file GSTU2DEventTransport.lean (HappyCell L11), and the kernel-checked law files of gst-new
S2MirrorLaw (the event equation, the raw CREATE / DESTROY laws), PBDivisionBTransformationLaw (the physical
cell pbCell, the physical row event pbRowEvent, the signed mirror cell pbMirrorCell and its mirror law) and
MY22MicroBridgeLaw (the micro bridge table, the composition law, the origin-trit law, the renormalization).

LABELS (every theorem is RESTATEMENT of the named repository theorem or NEW):
  §0  For an ARBITRARY number R (Boss's move 38): a Navigation witness IS a SURVIVE cell of the ×4 GST graph
      (`op114_n2_navigation_witness_iff_survive_cell`, NEW); a complete-bad trace IS the absence of a SURVIVE
      cell at every row (`op114_n2_complete_bad_iff_no_survive_cell`, NEW).
  §1  The Ω∞ orbit at GENERAL cut k in cell language (Boss's move 39; the monolith has k = 1 only): a
      complete-bad Ω orbit IS the parent's ×4 graph having no SURVIVE cell from position k on
      (`op114_n2_bad_trace_iff_parent_no_survive_from_k`, NEW); every active cell of it is a free mirror pair
      (`op114_n2_bad_trace_active_free`, `_active_is_create_or_destroy`, NEW at general k); residual
      termination IS the closing statement "a SURVIVE cell of the child forces a SURVIVE cell of the parent
      at some position ≥ k" (`op114_n2_residual_termination_iff_closing_cell`, NEW).
  §2  The parent digit at index j is the child digit rotated by the affine-cascade carry
      (`op114_n2_parent_digit_rotation`, NEW).
  §3  The mirror step (Boss's Principle 4): the mirror image of a complete-bad orbit is complete-bad and
      CREATE pairs with DESTROY at the same index (cell level, NEW from PB L116); the ORBIT-level mirror
      FAILS: the mirror image of a physical orbit is physical only through the cells (0,0), (1,2), (3,1)
      (`op114_n2_mirror_step_physical_table`, `op114_n2_mirror_orbit_not_physical`, NEW), so there is no
      global mirror; the kernel-decided counterexample is chart (1,1,1).
  §4  The micro bridge table and the composition law in SURVIVE-cell language (move 22; RESTATEMENT of
      MY22MicroBridgeLaw with NEW corollaries).
  §5  The origin-trit event law and the renormalization (move 24; RESTATEMENT of MY22MicroBridgeLaw).

THE TARGET IS NOT PROVED.  `GSTResidualOmegaTermination` (ErdosTernary2.lean L7058) stays open: §1 proves it
EQUIVALENT to the cell-language closing statement; that statement is not proved here.

Tactics: exact, intro, refine, obtain, rcases, by_cases, rw, unfold, simp only (core lemmas), omega, decide on
closed cells / small charts.  No sorry / admit / axiom / native_decide / set_option.  No Mathlib tactic.
-/
import ErdosTernary2
import S2MirrorLaw
import PBDivisionBTransformationLaw
import MY22MicroBridgeLaw

open GSTU2DEventTransport (HappyCell)

-- ============================================================================
-- §0  The SURVIVE cell of the ×4 GST graph of an arbitrary number (move 38)
-- ============================================================================

/-- The SURVIVE cell of the ×4 GST graph of `R` at row `j`: the physical row event of PB is SURVIVE. -/
def op114_n2_surviveCell (R j : Nat) : Prop := pbRowEvent R j = GSTOmegaEvent.survive

/-- RESTATEMENT of gst_omega_event_of_state_eq_if (S2MirrorLaw.lean L14) + my22_classify (MY22 L39): the
event of a state is the classifier on its parent cell (definitional). -/
theorem op114_n2_event_eq_classify (w : GSTOmegaState) :
    gstOmegaEventOfState w = my22Classify w.parentDigit (gstOutputDigit w.parentCarry w.parentDigit) :=
  rfl

/-- NEW (classifier logic): the event of a state reads only its parent cell. -/
theorem op114_n2_event_congr (w v : GSTOmegaState) (hd : w.parentDigit = v.parentDigit)
    (hC : w.parentCarry = v.parentCarry) : gstOmegaEventOfState w = gstOmegaEventOfState v := by
  rw [op114_n2_event_eq_classify, op114_n2_event_eq_classify, hd, hC]

/-- RESTATEMENT of gstDigit_lt_three (L4892). -/
theorem op114_n2_digit_lt_three (R p : Nat) : gstDigit R p < 3 := Nat.mod_lt _ (by decide)

/-- NEW.  The physical row event is SURVIVE exactly at a Happy cell (L8044 + L4874 + L14671). -/
theorem op114_n2_survive_row_iff (R j : Nat) :
    pbRowEvent R j = GSTOmegaEvent.survive ↔
      gstDigit R j = 2 ∧ (gstCarry R j = 0 ∨ gstCarry R j = 3) := by
  rw [pbRowEvent_eq, gst_omega_event_survive_iff_raw, pbCell_parentDigit, pbCell_output]
  have eD : gstDigitS R j = gstDigit R j := rfl
  have eC : gstCarryS R j = gstCarry R j := rfl
  rw [eD, eC]
  have hC : gstCarry R j < 4 := gst_carryS_lt_four_allS R j
  constructor
  · rintro ⟨hd, he⟩
    refine ⟨hd, ?_⟩
    unfold gstOutputDigit at he
    rw [hd] at he
    omega
  · rintro ⟨hd, h0 | h3⟩
    · refine ⟨hd, ?_⟩
      unfold gstOutputDigit
      rw [hd, h0]
    · refine ⟨hd, ?_⟩
      unfold gstOutputDigit
      rw [hd, h3]

/-- NEW (definition level).  The Happy cell is the digit-two vertex sitting in GST+ or NULL (L5108). -/
theorem op114_n2_happyCell_iff_witness_vertex (R j : Nat) :
    HappyCell (gstCarry R j) (gstDigit R j) ↔
      (gstDigit R j = 2 ∧
        (gstSpaceAt R j = GSTSpace.gstPlus ∨ gstSpaceAt R j = GSTSpace.null)) := by
  constructor
  · rintro ⟨hd, h0 | h3⟩
    · exact ⟨hd, Or.inr (by unfold gstSpaceAt; rw [if_pos h0])⟩
    · exact ⟨hd, Or.inl (by unfold gstSpaceAt; rw [if_neg (by omega), if_pos h3])⟩
  · rintro ⟨hd, hspace⟩
    have hcar : gstCarry R j = 0 ∨ gstCarry R j = 3 := by
      rcases hspace with h | h
      · by_cases h3 : gstCarry R j = 3
        · exact Or.inr h3
        · exfalso
          unfold gstSpaceAt at h
          by_cases h0 : gstCarry R j = 0
          · rw [if_pos h0] at h; exact GSTSpace.noConfusion h
          · rw [if_neg h0, if_neg h3] at h; exact GSTSpace.noConfusion h
      · by_cases h0 : gstCarry R j = 0
        · exact Or.inl h0
        · exfalso
          unfold gstSpaceAt at h
          rw [if_neg h0] at h
          by_cases h3 : gstCarry R j = 3
          · rw [if_pos h3] at h; exact GSTSpace.noConfusion h
          · rw [if_neg h3] at h; exact GSTSpace.noConfusion h
    exact ⟨hd, hcar⟩

/-- **NEW -- BOSS'S MOVE 38** (`gst_navigationWitness_iff_survive`, P37 L316-323 and L413-417).  For an
arbitrary `R`: `R` has a Navigation witness if and only if its ×4 GST graph has a SURVIVE cell. -/
theorem op114_n2_navigation_witness_iff_survive_cell (R : Nat) :
    GSTNavigationWitness R ↔ ∃ j, op114_n2_surviveCell R j := by
  constructor
  · rintro ⟨j, hd, hspace⟩
    exact ⟨j, (op114_n2_survive_row_iff R j).2
      ((op114_n2_happyCell_iff_witness_vertex R j).2 ⟨hd, hspace⟩)⟩
  · rintro ⟨j, hj⟩
    obtain ⟨hd, hspace⟩ :=
      (op114_n2_happyCell_iff_witness_vertex R j).1 ((op114_n2_survive_row_iff R j).1 hj)
    exact ⟨j, hd, hspace⟩

/-- NEW.  The same in Happy-cell language: a Navigation witness is a Happy cell of the ×4 graph. -/
theorem op114_n2_navigation_witness_iff_happyCell (R : Nat) :
    GSTNavigationWitness R ↔ ∃ j, HappyCell (gstCarry R j) (gstDigit R j) := by
  unfold HappyCell
  rw [op114_n2_navigation_witness_iff_survive_cell]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, (op114_n2_survive_row_iff R j).1 hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, (op114_n2_survive_row_iff R j).2 hj⟩

/-- RESTATEMENT of gstNavigationWitness_iff_not_badTrace (L5127). -/
theorem op114_n2_complete_bad_iff_no_witness (R : Nat) :
    GSTCompleteBadTrace R ↔ ¬ GSTNavigationWitness R := by
  constructor
  · intro hbad hwitness
    exact (gstNavigationWitness_iff_not_badTrace R).1 hwitness hbad
  · intro hno
    exact fun j => gstBadTrace_of_no_navigation_witness R hno j

/-- **NEW -- BOSS'S MOVE 39 for an arbitrary number** (`gst_omega_complete_bad_iff_no_survive`, P37 L583-603):
a complete-bad trace is the absence of a SURVIVE cell at every row. -/
theorem op114_n2_complete_bad_iff_no_survive_cell (R : Nat) :
    GSTCompleteBadTrace R ↔ ∀ j, ¬ op114_n2_surviveCell R j := by
  constructor
  · intro hbad j
    unfold op114_n2_surviveCell
    rw [op114_n2_survive_row_iff]
    intro hgood
    exact hbad j hgood
  · intro hno
    unfold GSTCompleteBadTrace
    intro j hgood
    exact hno j ((op114_n2_survive_row_iff R j).2 hgood)

/-- NEW.  Every physical cell has exactly one of the four kinds. -/
theorem op114_n2_row_event_cases (R j : Nat) :
    pbRowEvent R j = GSTOmegaEvent.create ∨ pbRowEvent R j = GSTOmegaEvent.destroy ∨
      pbRowEvent R j = GSTOmegaEvent.survive ∨ pbRowEvent R j = GSTOmegaEvent.neither := by
  cases hb : pbRowEvent R j with
  | create => exact Or.inl rfl
  | destroy => exact Or.inr (Or.inl rfl)
  | survive => exact Or.inr (Or.inr (Or.inl rfl))
  | neither => exact Or.inr (Or.inr (Or.inr rfl))

-- ============================================================================
-- §1  The Ω∞ orbit at general cut k in cell language (move 39, residual termination)
-- ============================================================================

/-- NEW (general `k`; the monolith's `gst_omega_prefix_one_parentCarry_lt_four` L8091 is `k = 1`). -/
theorem op114_n2_omega_parentCarry_lt_four (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (gstOmega s k m j).parentCarry < 4 := by
  have hp := gst_omega_parent_projection s k m j hs
  have hpos : 1 ≤ k + j := by omega
  have hlt : gstCarry (gstNavigationConstant s (1 + 3^k*m)) (k + j) < 4 :=
    gstCarry_lt_four _ _ hpos
  rw [hp.2] at hlt
  exact hlt

/-- NEW.  The Ω parent digit is a ternary digit (L14678 through L6883). -/
theorem op114_n2_omega_parentDigit_lt_three (s k m j : Nat) :
    (gstOmega s k m j).parentDigit < 3 :=
  gst_digitS_lt_three_allS (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j

/-- NEW (general `k`; the monolith's `gst_omega_prefix_one_survive_iff_gatePolynomial_zero` L8140 is `k = 1`):
SURVIVE is the zero of the Happy-Gate polynomial at every cut. -/
theorem op114_n2_omega_survive_iff_gate (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    gstOmegaEvent s k m j = GSTOmegaEvent.survive ↔
      GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := by
  constructor
  · intro hsurvive
    have hraw := (gst_omega_event_survive_iff_raw (gstOmega s k m j)).1 hsurvive
    have hout := hraw.2
    unfold gstOmegaParentOutputDigit gstOutputDigit at hout
    rw [hraw.1] at hout
    have hC := op114_n2_omega_parentCarry_lt_four s k m j hs hk
    apply (gst_omega_gate_polynomial_zero_iff (gstOmega s k m j)).2
    exact ⟨hraw.1, by omega⟩
  · intro hzero
    obtain ⟨hd, h0 | h3⟩ := (gst_omega_gate_polynomial_zero_iff (gstOmega s k m j)).1 hzero
    · apply (gst_omega_event_survive_iff_raw (gstOmega s k m j)).2
      refine ⟨hd, ?_⟩
      unfold gstOmegaParentOutputDigit gstOutputDigit
      rw [hd, h0]
    · apply (gst_omega_event_survive_iff_raw (gstOmega s k m j)).2
      refine ⟨hd, ?_⟩
      unfold gstOmegaParentOutputDigit gstOutputDigit
      rw [hd, h3]

/-- **NEW -- BOSS'S MOVE 39 at general cut k** (the monolith's `gst_prefix_one_bad_implies_no_survive` L8162 is
the ← direction at `k = 1`): the complete-bad Ω orbit is the absence of SURVIVE at every index. -/
theorem op114_n2_bad_trace_iff_no_survive (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    GSTOmegaInfiniteBadTrace s k m ↔ ∀ j, gstOmegaEvent s k m j ≠ GSTOmegaEvent.survive := by
  constructor
  · intro hbad j hsurvive
    exact hbad j ((op114_n2_omega_survive_iff_gate s k m j hs hk).1 hsurvive)
  · intro hno j
    change GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0
    intro hzero
    exact hno j ((op114_n2_omega_survive_iff_gate s k m j hs hk).2 hzero)

/-- NEW.  The parent number's row `k + j` carries the Ω∞ parent cell (L6925 through PB's physical cell). -/
theorem op114_n2_parent_row_event (s k m j : Nat) (hs : 1 ≤ s) :
    pbRowEvent (gstNavigationConstant s (1 + 3^k*m)) (k + j) = gstOmegaEvent s k m j := by
  have hp := gst_omega_parent_projection s k m j hs
  rw [pbRowEvent_eq]
  unfold gstOmegaEvent
  apply op114_n2_event_congr
  · rw [pbCell_parentDigit]
    exact hp.1
  · rw [pbCell_parentCarry]
    exact hp.2

/-- **NEW -- the complete-bad Ω orbit in cell language**: the parent's ×4 GST graph has no SURVIVE cell at
any position `≥ k` (positions below `k` are the prefix `c s % 3^k`, outside the orbit). -/
theorem op114_n2_bad_trace_iff_parent_no_survive_from_k (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    GSTOmegaInfiniteBadTrace s k m ↔
      ∀ i, k ≤ i → ¬ op114_n2_surviveCell (gstNavigationConstant s (1 + 3^k*m)) i := by
  constructor
  · intro hbad i hi hcell
    have hi' : i = k + (i - k) := by omega
    rw [hi'] at hcell
    unfold op114_n2_surviveCell at hcell
    rw [op114_n2_parent_row_event s k m (i - k) hs] at hcell
    exact (op114_n2_bad_trace_iff_no_survive s k m hs hk).1 hbad (i - k) hcell
  · intro hno
    apply (op114_n2_bad_trace_iff_no_survive s k m hs hk).2
    intro j hsurvive
    exact hno (k + j) (by omega) ((op114_n2_parent_row_event s k m j hs).trans hsurvive)

/-- NEW (general `k`; the monolith's `gst_prefix_one_bad_implies_active_free` L8253 is `k = 1`).  Under a
complete-bad Ω orbit every active cell is a free mirror pair. -/
theorem op114_n2_bad_trace_active_free (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hbad : GSTOmegaInfiniteBadTrace s k m) (j : Nat)
    (hActive : (gstOmegaEvent s k m j).Active) :
    (gstOmegaEvent s k m j).mirror ≠ gstOmegaEvent s k m j := by
  intro hFixed
  exact (op114_n2_bad_trace_iff_no_survive s k m hs hk).1 hbad j
    ((gst_omega_active_mirror_fixed_iff_survive (gstOmegaEvent s k m j)).1 ⟨hActive, hFixed⟩)

/-- NEW (general `k`; the monolith's `gst_prefix_one_bad_active_is_create_or_destroy` L8265 is `k = 1`).  In a
complete-bad parent orbit every active cell at index `j` is CREATE or DESTROY. -/
theorem op114_n2_bad_trace_active_is_create_or_destroy (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hbad : GSTOmegaInfiniteBadTrace s k m) (j : Nat)
    (hActive : (gstOmegaEvent s k m j).Active) :
    gstOmegaEvent s k m j = GSTOmegaEvent.create ∨
      gstOmegaEvent s k m j = GSTOmegaEvent.destroy :=
  (gst_omega_active_nonfixed_iff_create_or_destroy _).1
    ⟨hActive, op114_n2_bad_trace_active_free s k m hs hk hbad j hActive⟩

/-- NEW (general `k`): the explicit trichotomy of a complete-bad orbit -- every cell is CREATE, DESTROY or
NEITHER, never SURVIVE. -/
theorem op114_n2_bad_trace_cell_kinds (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hbad : GSTOmegaInfiniteBadTrace s k m) (j : Nat) :
    gstOmegaEvent s k m j = GSTOmegaEvent.create ∨ gstOmegaEvent s k m j = GSTOmegaEvent.destroy ∨
      gstOmegaEvent s k m j = GSTOmegaEvent.neither := by
  cases hb : gstOmegaEvent s k m j with
  | create => exact Or.inl rfl
  | destroy => exact Or.inr (Or.inl rfl)
  | survive => exact absurd hb ((op114_n2_bad_trace_iff_no_survive s k m hs hk).1 hbad j)
  | neither => exact Or.inr (Or.inr rfl)

/-- NEW (L7220 through L6879-6880): the child zero set IS the child's SURVIVE-cell set. -/
theorem op114_n2_child_zero_iff_survive_cell (s k m j : Nat) :
    j ∈ GSTOmegaChildZeroSet s k m ↔
      op114_n2_surviveCell (gstNavigationConstant (s+k) m) j := by
  unfold op114_n2_surviveCell
  rw [op114_n2_survive_row_iff]
  constructor
  · intro h
    exact h
  · intro h
    exact h

/-- **THE CLOSING STATEMENT IN CELL LANGUAGE** (a definition, not an axiom): on every open chart, a SURVIVE
cell of the child at some index forces a SURVIVE cell of the parent at some position `≥ k`.  By
`op114_n2_residual_termination_iff_closing_cell` this is exactly residual termination.  NOT PROVED here. -/
def op114_n2_closing_cell : Prop :=
  ∀ s k m, 1 ≤ s → 1 ≤ k → 1 ≤ m → m % 3 ≠ 0 → ¬ GSTOriginClosed s k (m % 3) →
    (∃ j, op114_n2_surviveCell (gstNavigationConstant (s+k) m) j) →
    (∃ i, k ≤ i ∧ op114_n2_surviveCell (gstNavigationConstant s (1 + 3^k*m)) i)

/-- **NEW.  Residual termination IS the closing statement in cell language.** -/
theorem op114_n2_residual_termination_iff_closing_cell :
    GSTResidualOmegaTermination ↔ op114_n2_closing_cell := by
  constructor
  · intro hterm s k m hs hk hm hm3 hnot hcell
    have hchild : GSTNavigationWitness (gstNavigationConstant (s+k) m) :=
      (op114_n2_navigation_witness_iff_survive_cell _).2 hcell
    obtain ⟨j, hj⟩ :=
      (gst_omega_noInfiniteBadTrace_iff_zeroSet_nonempty s k m).1
        (hterm s k m hs hk hm hm3 hnot hchild)
    refine ⟨k + j, by omega, ?_⟩
    unfold op114_n2_surviveCell
    exact (op114_n2_parent_row_event s k m j hs).trans
      ((op114_n2_omega_survive_iff_gate s k m j hs hk).2 hj)
  · intro hcell s k m hs hk hm hm3 hnot hchild
    obtain ⟨j, hj⟩ := (op114_n2_navigation_witness_iff_survive_cell _).1 hchild
    obtain ⟨i, hi, hsurv⟩ := hcell s k m hs hk hm hm3 hnot ⟨j, hj⟩
    intro hbad
    exact (op114_n2_bad_trace_iff_parent_no_survive_from_k s k m hs hk).1 hbad i hi hsurv

-- ============================================================================
-- §2  The parent digit is the child digit rotated by the affine-cascade carry
-- ============================================================================

/-- **NEW** (gst_affine_mul_digit_exact L6795 + gst_pow4_mod3_oneS L12387).  At every index `j` the parent
digit is the child digit at `j` rotated by the affine-cascade carry trit: `A = 4^(3^s) ≡ 1 (mod 3)`, so
`parentDigit j = (affineCarry j + childDigit j) mod 3`.  The parent cell at `j` is a digit-two cell exactly
when the carry trit rotates the child digit to 2. -/
theorem op114_n2_parent_digit_rotation (s k m j : Nat) :
    (gstOmega s k m j).parentDigit =
      (gstAffineMulCarry (4^(3^s)) (c s / 3^k) (gstNavigationConstant (s+k) m) j +
        gstDigit (gstNavigationConstant (s+k) m) j) % 3 := by
  have hA : 4^(3^s) % 3 = 1 := gst_pow4_mod3_oneS (3^s)
  have hmul : ((4^(3^s)) * gstDigit (gstNavigationConstant (s+k) m) j) % 3 =
      gstDigit (gstNavigationConstant (s+k) m) j % 3 := by
    rw [Nat.mul_mod, hA, Nat.one_mul, Nat.mod_mod]
  have h := gst_affine_mul_digit_exact (4^(3^s)) (c s / 3^k) (gstNavigationConstant (s+k) m) j
  rw [Nat.add_mod, ← hmul, ← Nat.add_mod]
  exact h

/-- NEW (the affine carry of the Ω state is the carry of `gstAffineMulCarry`, L6881). -/
theorem op114_n2_parent_digit_eq_affine_plus_child (s k m j : Nat) :
    (gstOmega s k m j).parentDigit =
      ((gstOmega s k m j).affineCarry + (gstOmega s k m j).childDigit) % 3 := by
  rw [op114_n2_parent_digit_rotation]
  rfl

-- ============================================================================
-- §3  The mirror step (Boss's Principle 4)
-- ============================================================================

/-- **NEW** (pbMirrorCell_event PB L116 + gst_omega_event_mirror_involutive L8078): the mirror image of an
orbit without SURVIVE cells is an orbit without SURVIVE cells (the cell-level mirror law). -/
theorem op114_n2_mirror_image_no_survive (w : Nat → GSTOmegaState)
    (hd : ∀ j, (w j).parentDigit < 3)
    (hno : ∀ j, gstOmegaEventOfState (w j) ≠ GSTOmegaEvent.survive) (j : Nat) :
    gstOmegaEventOfState (pbMirrorCell (w j)) ≠ GSTOmegaEvent.survive := by
  intro h
  have hm := pbMirrorCell_event (w j) (hd j)
  rw [h] at hm
  have hm2 := congrArg GSTOmegaEvent.mirror hm
  have hinv := gst_omega_event_mirror_involutive (gstOmegaEventOfState (w j))
  rw [hinv] at hm2
  exact hno j hm2.symm

/-- **NEW**: the mirror image of a complete-bad parent orbit is complete-bad. -/
theorem op114_n2_bad_trace_mirror_image_bad (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hbad : GSTOmegaInfiniteBadTrace s k m) (j : Nat) :
    gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j)) ≠ GSTOmegaEvent.survive :=
  op114_n2_mirror_image_no_survive (gstOmega s k m) (fun j => op114_n2_omega_parentDigit_lt_three s k m j)
    (fun j => (op114_n2_bad_trace_iff_no_survive s k m hs hk).1 hbad j) j

/-- NEW (pbMirrorCell_event PB L116): the mirror of the Ω cell at index `j` is the cardinal mirror of its event. -/
theorem op114_n2_omega_mirror_event (s k m j : Nat) :
    gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j)) =
      (gstOmegaEvent s k m j).mirror := by
  rw [pbMirrorCell_event _ (op114_n2_omega_parentDigit_lt_three s k m j)]
  rfl

/-- **NEW**: a CREATE at index `j` of the parent pairs with a DESTROY at the same index of the mirror image. -/
theorem op114_n2_mirror_pairs_create_destroy (s k m j : Nat)
    (hcreate : gstOmegaEvent s k m j = GSTOmegaEvent.create) :
    gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j)) = GSTOmegaEvent.destroy := by
  rw [op114_n2_omega_mirror_event, hcreate]
  rfl

/-- **NEW**: a DESTROY at index `j` of the parent pairs with a CREATE at the same index of the mirror image. -/
theorem op114_n2_mirror_pairs_destroy_create (s k m j : Nat)
    (hdestroy : gstOmegaEvent s k m j = GSTOmegaEvent.destroy) :
    gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j)) = GSTOmegaEvent.create := by
  rw [op114_n2_omega_mirror_event, hdestroy]
  rfl

/-- **NEW**: SURVIVE is mirror-fixed at the cell level. -/
theorem op114_n2_mirror_fixes_survive (s k m j : Nat)
    (hsurvive : gstOmegaEvent s k m j = GSTOmegaEvent.survive) :
    gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j)) = GSTOmegaEvent.survive := by
  rw [op114_n2_omega_mirror_event, hsurvive]
  rfl

/-- **NEW -- THE ORBIT-LEVEL MIRROR FAILS (kernel `decide` on the 12 cells).**  A physical orbit obeys the carry
recursion `C⁺ = (C + 4d) / 3` (L4880).  The mirror image of a physical orbit obeys it at a cell `(C, d)` only
at the three cells `(0,0)`, `(1,2)`, `(3,1)`; at the other nine cells the mirror image of two consecutive
physical cells is not consecutive in any physical orbit.  This is Boss's "no global mirror". -/
theorem op114_n2_mirror_step_physical_table (C d : Nat) (hC : C < 4) (hd : d < 3) :
    ((3 - C % 3) % 3 + 4 * ((C + 4 * d) % 3)) / 3 = (3 - ((C + 4 * d) / 3) % 3) % 3 ↔
      (C = 0 ∧ d = 0) ∨ (C = 1 ∧ d = 2) ∨ (C = 3 ∧ d = 1) := by
  have hCc : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  have hdc : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hCc with h0 | h1 | h2 | h3 <;> rcases hdc with d0 | d1 | d2 <;>
    subst C <;> subst d <;> decide

/-- **NEW** (gstCarry_forward_exact L4880 + the table): there is no orbit-level mirror.  If the cell of `R`
at row `p` is not one of `(0,0)`, `(1,2)`, `(3,1)`, then no number `N` has the mirror cells of rows `p`,
`p + 1` of `R` as its own cells at rows `p`, `p + 1`. -/
theorem op114_n2_mirror_orbit_not_physical (R p : Nat) (hp : 1 ≤ p)
    (hcell : ¬ ((gstCarry R p = 0 ∧ gstDigit R p = 0) ∨ (gstCarry R p = 1 ∧ gstDigit R p = 2) ∨
      (gstCarry R p = 3 ∧ gstDigit R p = 1))) :
    ¬ ∃ N : Nat,
      (pbMirrorCell (pbCell R R p)).parentCarry = gstCarry N p ∧
      (pbMirrorCell (pbCell R R p)).parentDigit = gstDigit N p ∧
      (pbMirrorCell (pbCell R R (p + 1))).parentCarry = gstCarry N (p + 1) := by
  rintro ⟨N, hC, hd, hC1⟩
  have hClt : gstCarry R p < 4 := gstCarry_lt_four R p hp
  have hdlt : gstDigit R p < 3 := op114_n2_digit_lt_three R p
  have eS : ∀ q : Nat, gstCarryS R q = gstCarry R q := fun q => rfl
  have eD : ∀ q : Nat, gstDigitS R q = gstDigit R q := fun q => rfl
  have hfwd := gstCarry_forward_exact N p hp
  rw [← hC, ← hd, ← hC1, pbMirrorCell_parentCarry, pbMirrorCell_parentDigit, pb_output_digit_eq,
    pbCell_parentCarry, pbCell_parentDigit, eS, eD] at hfwd
  have hfwdR := gstCarry_forward_exact R p hp
  unfold gstStepCarry at hfwd hfwdR
  rw [hfwdR] at hfwd
  exact hcell ((op114_n2_mirror_step_physical_table (gstCarry R p) (gstDigit R p) hClt hdlt).1 hfwd.symm)

/-- NEW (kernel `decide`): the parent cells of chart `(1,1,1)` at positions 1, 2 (Ω indices 0, 1). -/
theorem op114_n2_chart_111_parent_cells :
    gstCarry (gstNavigationConstant 1 (1 + 3^1 * 1)) 1 = 1 ∧
      gstDigit (gstNavigationConstant 1 (1 + 3^1 * 1)) 1 = 0 ∧
      gstCarry (gstNavigationConstant 1 (1 + 3^1 * 1)) 2 = 0 ∧
      gstDigit (gstNavigationConstant 1 (1 + 3^1 * 1)) 2 = 0 := by decide

/-- **NEW -- THE COUNTEREXAMPLE**: on chart `(1,1,1)` the mirror image of the parent's rows 1, 2 -- the cells
`(1,0)`, `(0,0)` -- is the cell sequence `(2,1)`, `(0,0)`, which is not the beginning of the ×4 graph of any
number.  The cell-level mirror law holds, the orbit-level mirror does not. -/
theorem op114_n2_chart_111_mirror_not_physical :
    ¬ ∃ N : Nat,
      (pbMirrorCell (pbCell (gstNavigationConstant 1 (1 + 3^1 * 1)) (gstNavigationConstant 1 (1 + 3^1 * 1)) 1)).parentCarry = gstCarry N 1 ∧
      (pbMirrorCell (pbCell (gstNavigationConstant 1 (1 + 3^1 * 1)) (gstNavigationConstant 1 (1 + 3^1 * 1)) 1)).parentDigit = gstDigit N 1 ∧
      (pbMirrorCell (pbCell (gstNavigationConstant 1 (1 + 3^1 * 1)) (gstNavigationConstant 1 (1 + 3^1 * 1)) (1 + 1))).parentCarry = gstCarry N (1 + 1) :=
  op114_n2_mirror_orbit_not_physical (gstNavigationConstant 1 (1 + 3^1 * 1)) 1 (by decide)
    (by unfold gstCarry gstDigit gstNavigationConstant; decide)

/-- NEW (kernel `decide`): the mirror cells of chart `(1,1,1)` at Ω indices 0, 1 are `(2,1)` and `(0,0)`. -/
theorem op114_n2_chart_111_mirror_cells :
    (pbMirrorCell (pbCell 0 (gstNavigationConstant 1 (1 + 3^1 * 1)) 1)).parentCarry = 2 ∧
      (pbMirrorCell (pbCell 0 (gstNavigationConstant 1 (1 + 3^1 * 1)) 1)).parentDigit = 1 ∧
      (pbMirrorCell (pbCell 0 (gstNavigationConstant 1 (1 + 3^1 * 1)) 2)).parentCarry = 0 := by decide

-- ============================================================================
-- §4  The micro bridge table and the composition law in SURVIVE-cell language (move 22)
-- ============================================================================

/-- RESTATEMENT of my22_event_of_mass4_classify (MY22 L175) + pb_event_cell (PB L51): MY22's ×4 cell event IS
the physical row event. -/
theorem op114_n2_cell_event4_eq_row_event (R p : Nat) :
    my22CellEvent4 (gstCarryS R p) (gstDigitS R p) = pbRowEvent R p := by
  rw [pbRowEvent_eq, pb_event_cell]
  exact my22_event_of_mass4_classify (gstCarryS R p) (gstDigitS R p)
    (gst_carryS_lt_four_allS R p) (gst_digitS_lt_three_allS R p)

/-- RESTATEMENT of my22_composition_cell (MY22 L353): two ×2 events compose to the ×4 event of the row. -/
theorem op114_n2_row_event_composes (R p : Nat) :
    pbRowEvent R p =
      my22Compose (my22CellEvent1 (gstCarryS R p) (gstDigitS R p))
        (my22CellEvent2 (gstCarryS R p) (gstDigitS R p)) :=
  my22_composition_cell R p

/-- NEW (my22_compose_cells MY22 L285 through the classifier): the Ω event of a state with a legal parent cell
is the composition of its two ×2 cell events -- so the micro bridge table governs the Ω orbit too. -/
theorem op114_n2_state_event_composes (w : GSTOmegaState) (hC : w.parentCarry < 4) (hd : w.parentDigit < 3) :
    gstOmegaEventOfState w =
      my22Compose (my22CellEvent1 w.parentCarry w.parentDigit)
        (my22CellEvent2 w.parentCarry w.parentDigit) := by
  rw [← my22_compose_cells w.parentCarry w.parentDigit hC hd, gst_omega_event_of_state_eq_if]
  exact (my22_event_of_mass4_classify w.parentCarry w.parentDigit hC hd).symm

/-- NEW (the Ω form at general cut `k`). -/
theorem op114_n2_omega_event_composes (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    gstOmegaEvent s k m j =
      my22Compose (my22CellEvent1 (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit)
        (my22CellEvent2 (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit) :=
  op114_n2_state_event_composes (gstOmega s k m j)
    (op114_n2_omega_parentCarry_lt_four s k m j hs hk) (op114_n2_omega_parentDigit_lt_three s k m j)

/-- **NEW** (kernel `decide` on the 12 cells; the SURVIVE rows of MY22's micro bridge table L234): the ×4 cell
is SURVIVE exactly at the NULL gate `(0,2)` -- phase one DESTROY, phase two CREATE -- or the GST+ gate
`(3,2)` -- SURVIVE, SURVIVE. -/
theorem op114_n2_survive_phase_pairs (C d : Nat) (hC : C < 4) (hd : d < 3) :
    my22CellEvent4 C d = GSTOmegaEvent.survive ↔
      ((C = 0 ∧ d = 2) ∧ my22CellEvent1 C d = GSTOmegaEvent.destroy ∧
        my22CellEvent2 C d = GSTOmegaEvent.create) ∨
      ((C = 3 ∧ d = 2) ∧ my22CellEvent1 C d = GSTOmegaEvent.survive ∧
        my22CellEvent2 C d = GSTOmegaEvent.survive) := by
  have hCc : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  have hdc : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hCc with h0 | h1 | h2 | h3 <;> rcases hdc with d0 | d1 | d2 <;>
    subst C <;> subst d <;> decide

/-- RESTATEMENT of my22_phase_one_origin (MY22 L255): phase one = CREATE → DESTROY at the origin cell `(0,1)`. -/
theorem op114_n2_phase_one_origin :
    my22CellEvent1 0 1 = GSTOmegaEvent.create ∧ my22CellEvent2 0 1 = GSTOmegaEvent.destroy ∧
      my22CellEvent4 0 1 = GSTOmegaEvent.neither :=
  my22_phase_one_origin

/-- RESTATEMENT of my22_phase_two_null_gate (MY22 L262): the phase-two NULL gate = DESTROY → CREATE at `(0,2)`. -/
theorem op114_n2_phase_two_null_gate :
    my22CellEvent1 0 2 = GSTOmegaEvent.destroy ∧ my22CellEvent2 0 2 = GSTOmegaEvent.create ∧
      my22CellEvent4 0 2 = GSTOmegaEvent.survive :=
  my22_phase_two_null_gate

/-- RESTATEMENT of my22_gst_plus_gate (MY22 L269): the GST+ gate = SURVIVE → SURVIVE at `(3,2)`. -/
theorem op114_n2_gst_plus_gate :
    my22CellEvent1 3 2 = GSTOmegaEvent.survive ∧ my22CellEvent2 3 2 = GSTOmegaEvent.survive ∧
      my22CellEvent4 3 2 = GSTOmegaEvent.survive :=
  my22_gst_plus_gate

/-- **NEW**: in a complete-bad parent orbit the phase pair of every cell is neither (DESTROY, CREATE) at the NULL
gate nor (SURVIVE, SURVIVE) at the GST+ gate -- the two SURVIVE pairs of the micro bridge table. -/
theorem op114_n2_bad_trace_avoids_survive_pairs (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hbad : GSTOmegaInfiniteBadTrace s k m) (j : Nat) :
    ¬ (((gstOmega s k m j).parentCarry = 0 ∧ (gstOmega s k m j).parentDigit = 2) ∧
        my22CellEvent1 (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit = GSTOmegaEvent.destroy ∧
        my22CellEvent2 (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit = GSTOmegaEvent.create) ∧
    ¬ (((gstOmega s k m j).parentCarry = 3 ∧ (gstOmega s k m j).parentDigit = 2) ∧
        my22CellEvent1 (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit = GSTOmegaEvent.survive ∧
        my22CellEvent2 (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit = GSTOmegaEvent.survive) := by
  have hno := (op114_n2_bad_trace_iff_no_survive s k m hs hk).1 hbad j
  have hC := op114_n2_omega_parentCarry_lt_four s k m j hs hk
  have hd := op114_n2_omega_parentDigit_lt_three s k m j
  constructor
  · intro h
    have hpairs := (op114_n2_survive_phase_pairs _ _ hC hd).2 (Or.inl h)
    exact hno ((op114_n2_state_event_composes _ hC hd).trans
      ((my22_compose_cells _ _ hC hd).symm.trans hpairs))
  · intro h
    have hpairs := (op114_n2_survive_phase_pairs _ _ hC hd).2 (Or.inr h)
    exact hno ((op114_n2_state_event_composes _ hC hd).trans
      ((my22_compose_cells _ _ hC hd).symm.trans hpairs))

-- ============================================================================
-- §5  The origin-trit event law and the renormalization (move 24)
-- ============================================================================

/-- RESTATEMENT of my22_origin_trit_event_physical (MY22 L777): on the Navigation Constant of a trit-one
origin `3u + 1`, the physical event of row one is `0 → DESTROY`, `1 → NEITHER / NULL`, `2 → CREATE`,
selected by the origin trit `u mod 3`. -/
theorem op114_n2_origin_trit_event (t u : Nat) (ht : 1 ≤ t) :
    pbRowEvent (gstNavigationConstant (t + 1) (3 * u + 1)) 1 =
      (if u % 3 = 0 then GSTOmegaEvent.destroy
       else if u % 3 = 1 then GSTOmegaEvent.neither else GSTOmegaEvent.create) :=
  my22_origin_trit_event_physical t u ht

/-- NEW (corollary): the first row of a trit-one origin is never a SURVIVE cell. -/
theorem op114_n2_origin_trit_not_survive (t u : Nat) (ht : 1 ≤ t) :
    ¬ op114_n2_surviveCell (gstNavigationConstant (t + 1) (3 * u + 1)) 1 := by
  unfold op114_n2_surviveCell
  rw [op114_n2_origin_trit_event t u ht]
  by_cases h0 : u % 3 = 0
  · rw [if_pos h0]
    decide
  · rw [if_neg h0]
    by_cases h1 : u % 3 = 1
    · rw [if_pos h1]
      decide
    · rw [if_neg h1]
      decide

/-- RESTATEMENT of my22_renormalization (MY22 L865): `F_s^3(3Y) = 3 F_(s+1)(Y)`. -/
theorem op114_n2_renormalization (s Y : Nat) (hs : 1 ≤ s) :
    my22F s (my22F s (my22F s (3 * Y))) = 3 * my22F (s + 1) Y :=
  my22_renormalization s Y hs

-- ============================================================================
-- §6  Kernel-decided finite facts of chart (1,1,1) in cell language
-- ============================================================================

/-- NEW (kernel `decide`): the child `Q(2,1)` of chart `(1,1,1)` has its first SURVIVE cell at index 4. -/
theorem op114_n2_chart_111_child_first_survive :
    (∀ j, j < 4 → ¬ op114_n2_surviveCell (gstNavigationConstant 2 1) j) ∧
      op114_n2_surviveCell (gstNavigationConstant 2 1) 4 := by
  unfold op114_n2_surviveCell
  decide

/-- NEW (kernel `decide`): the parent of chart `(1,1,1)` has its first SURVIVE cell at index 7 -- three
indices after the child's first SURVIVE cell, and SURVIVE at none of the indices 3, 4, 5. -/
theorem op114_n2_chart_111_parent_first_survive :
    (∀ j, j < 7 → gstOmegaEvent 1 1 1 j ≠ GSTOmegaEvent.survive) ∧
      gstOmegaEvent 1 1 1 7 = GSTOmegaEvent.survive := by
  have hiff : ∀ j, (gstOmegaEvent 1 1 1 j = GSTOmegaEvent.survive) ↔
      (GSTOmegaGatePolynomial (gstOmega 1 1 1 j) = 0) :=
    fun j => op114_n2_omega_survive_iff_gate 1 1 1 j (by decide) (by decide)
  constructor
  · intro j hj
    have hd : ∀ j, j < 7 → GSTOmegaGatePolynomial (gstOmega 1 1 1 j) ≠ 0 := by decide
    intro h
    exact hd j hj ((hiff j).1 h)
  · exact (hiff 7).2 (by decide)

#print axioms op114_n2_surviveCell
#print axioms op114_n2_closing_cell
#print axioms op114_n2_event_eq_classify
#print axioms op114_n2_event_congr
#print axioms op114_n2_digit_lt_three
#print axioms op114_n2_survive_row_iff
#print axioms op114_n2_happyCell_iff_witness_vertex
#print axioms op114_n2_navigation_witness_iff_survive_cell
#print axioms op114_n2_navigation_witness_iff_happyCell
#print axioms op114_n2_complete_bad_iff_no_witness
#print axioms op114_n2_complete_bad_iff_no_survive_cell
#print axioms op114_n2_row_event_cases
#print axioms op114_n2_omega_parentCarry_lt_four
#print axioms op114_n2_omega_parentDigit_lt_three
#print axioms op114_n2_omega_survive_iff_gate
#print axioms op114_n2_bad_trace_iff_no_survive
#print axioms op114_n2_parent_row_event
#print axioms op114_n2_bad_trace_iff_parent_no_survive_from_k
#print axioms op114_n2_bad_trace_active_free
#print axioms op114_n2_bad_trace_active_is_create_or_destroy
#print axioms op114_n2_bad_trace_cell_kinds
#print axioms op114_n2_child_zero_iff_survive_cell
#print axioms op114_n2_residual_termination_iff_closing_cell
#print axioms op114_n2_parent_digit_rotation
#print axioms op114_n2_parent_digit_eq_affine_plus_child
#print axioms op114_n2_mirror_image_no_survive
#print axioms op114_n2_bad_trace_mirror_image_bad
#print axioms op114_n2_omega_mirror_event
#print axioms op114_n2_mirror_pairs_create_destroy
#print axioms op114_n2_mirror_pairs_destroy_create
#print axioms op114_n2_mirror_fixes_survive
#print axioms op114_n2_mirror_step_physical_table
#print axioms op114_n2_mirror_orbit_not_physical
#print axioms op114_n2_chart_111_parent_cells
#print axioms op114_n2_chart_111_mirror_not_physical
#print axioms op114_n2_chart_111_mirror_cells
#print axioms op114_n2_cell_event4_eq_row_event
#print axioms op114_n2_row_event_composes
#print axioms op114_n2_state_event_composes
#print axioms op114_n2_omega_event_composes
#print axioms op114_n2_survive_phase_pairs
#print axioms op114_n2_phase_one_origin
#print axioms op114_n2_phase_two_null_gate
#print axioms op114_n2_gst_plus_gate
#print axioms op114_n2_bad_trace_avoids_survive_pairs
#print axioms op114_n2_origin_trit_event
#print axioms op114_n2_origin_trit_not_survive
#print axioms op114_n2_renormalization
#print axioms op114_n2_chart_111_child_first_survive
#print axioms op114_n2_chart_111_parent_first_survive
