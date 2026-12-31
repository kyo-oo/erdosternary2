-- Operation 114, seat MY22 (wave 19): Boss's moves 22, 23, 24 -- THE MICRO BRIDGE TABLE AND THE COMPOSITION LAW.
-- x4 AS TWO x2 EVENTS, ON THE REPOSITORY'S OWN CELLS.  GST-only.
-- Repository mathematics only: ErdosTernary2.lean (the arbitrary-multiplier carry gstWideCarryS with
-- gst_wide_carry_forward_exactS / gst_wide_output_digit_exactS / gst_wide_quotient_decompositionS L12896-L12966, the
-- microscopic x2 bridge gstBinaryBridgeOutputS / NextCarryS / MassS / EventS L14266-L14278 with its CREATE = 7,
-- DESTROY = 5, SURVIVE = 8 laws L14333-L14357, the 12-cell mass sectors gst_cell_*_iff_massV2S L13020-L13042, the Ω
-- event type and classifier GSTOmegaEvent / gstOmegaEventOfState L8023-L8038, gstNavigationConstant L5102 with
-- gstNavigationConstant_mod3 L5203, gst_navigation_constant_mul3 L5815 and gst_navigation_constant_general_recurrence
-- L5378, the cascade c L255 with lte_identity L371 / c_recursion L293 / c_mod9 L424, gst_pow4_mod3_oneS L12387, the
-- prefix-one tail gstPrefixOneUPotentialTailS L9555); gst-new (kernel-checked): S2MirrorLaw (the event equation),
-- PBDivisionBTransformationLaw (the physical cell pbCell / pbRowEvent / pb_event_cell), PFDivisionFCarryGeometryLaw
-- (the quiet band op114_pf_quiet_carry_is_previous_digit), QW3DualityCriterionLaw (4^K = 2^(2K)),
-- QW4RegenerationLaw (the trit-one origin op114_qw4_nav_trit_one), MY26RegenerationLaw (the x2 carry my26Carry2 and
-- THE CARRY BRIDGE my26_carry2_double: carry2 (2X) + 2 carry2 X = carry4 X).
-- Boss's vocabulary (BOSS-PALETTE §5, moves 22, 23, 24): the micro bridge table, "phase one = CREATE -> DESTROY;
-- phase two NULL gate = DESTROY -> CREATE; GST+ gate = SURVIVE -> SURVIVE" (GST_V2_MICRO_BRIDGE_TABLE_AND_NESTED_
-- BINARY_QUOTIENTS.md §1-§3); the x2 event masses 2 = CREATE, 4 = DESTROY, 5 = SURVIVE in the coordinate
-- m_(n,p) = floor(2^(n+1)/3^p) mod 6 and the x4 gate pairs (4,2), (5,5) (DISCOVERY_INDEX_CONTINUATION §11); the
-- origin-trit event law 0 -> DESTROY, 1 -> NEITHER / NULL, 2 -> CREATE with F_s^3(3Y) = 3F_(s+1)(Y)
-- (GST_V2_ORIGIN_TRIT_EVENT_AND_RENORMALIZATION.md §3, §6).
-- Every `my22_` name is a transparent definition in repository objects or a theorem proved from repository laws.
-- Tactics: exact, intro, obtain, rcases, rw, refine, induction, by_cases, simp only (core lemmas), ac_rfl, omega,
-- decide on closed cells (12 cells, 16 event pairs).  No sorry / admit / axiom / native_decide / set_option.
-- No Mathlib tactic.
import ErdosTernary2
import S2MirrorLaw
import PBDivisionBTransformationLaw
import PFDivisionFCarryGeometryLaw
import QW3DualityCriterionLaw
import QW4RegenerationLaw
import MY26RegenerationLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)

/-! ## §0 Definitions: the x2 event on the repository's cells, in the repository's event type -/

/-- The repository's event classifier (`gstOmegaEventOfState`, L8033; S2's equation) read on ONE cell with input
digit `d` and output digit `e`: digit two in and out is SURVIVE, in but not out DESTROY, out but not in CREATE. -/
def my22Classify (d e : Nat) : GSTOmegaEvent :=
  if d = 2 then
    (if e = 2 then GSTOmegaEvent.survive else GSTOmegaEvent.destroy)
  else
    (if e = 2 then GSTOmegaEvent.create else GSTOmegaEvent.neither)

/-- **BOSS'S x2 EVENT MASSES** (DC:76-81): for the x2 cell `a + 2d = e + 3a'` of mass `m = a + 2d`,
`2 = CREATE`, `4 = DESTROY`, `5 = SURVIVE` (the other masses `0, 1, 3` are NEITHER). -/
def my22EventOfMass (m : Nat) : GSTOmegaEvent :=
  if m = 2 then GSTOmegaEvent.create
  else if m = 4 then GSTOmegaEvent.destroy
  else if m = 5 then GSTOmegaEvent.survive
  else GSTOmegaEvent.neither

/-- The repository's x4 mass sectors (L13020 SURVIVE 8, 11; L13031 CREATE 2, 5; L13042 DESTROY 9, 10). -/
def my22EventOfMass4 (M : Nat) : GSTOmegaEvent :=
  if M = 2 ∨ M = 5 then GSTOmegaEvent.create
  else if M = 8 ∨ M = 11 then GSTOmegaEvent.survive
  else if M = 9 ∨ M = 10 then GSTOmegaEvent.destroy
  else GSTOmegaEvent.neither

/-- The x2 event of row `p` of the doubling `X -> 2 * X`: the mass-table event of the repository's x2 cell at
row `p` (carry `gstWideCarryS 2 X p`, digit `gstWideDigitS X p`). -/
def my22Event2 (X p : Nat) : GSTOmegaEvent :=
  my22EventOfMass (gstWideCarryS 2 X p + 2 * gstWideDigitS X p)

/-- **THE COMPOSITION (pair -> event).**  The x4 event of a cell from the pair `(phase one, phase two)` of its x2
events: digit two reaches the x4 output exactly when phase two is CREATE or SURVIVE; it was present at the x4 input
exactly when phase one is DESTROY or SURVIVE. -/
def my22Compose (e1 e2 : GSTOmegaEvent) : GSTOmegaEvent :=
  if e1 = GSTOmegaEvent.destroy ∨ e1 = GSTOmegaEvent.survive then
    (if e2 = GSTOmegaEvent.create ∨ e2 = GSTOmegaEvent.survive then GSTOmegaEvent.survive
     else GSTOmegaEvent.destroy)
  else
    (if e2 = GSTOmegaEvent.create ∨ e2 = GSTOmegaEvent.survive then GSTOmegaEvent.create
     else GSTOmegaEvent.neither)

/-- The x4 cell `(C, d)` read as TWO x2 cells (MY26's bridge `C = 2 * a + b`): phase one has carry `C / 2` and
digit `d`; phase two has carry `C % 2` and the phase-one output digit `(C / 2 + 2d) mod 3`. -/
def my22CellEvent1 (C d : Nat) : GSTOmegaEvent := my22EventOfMass (C / 2 + 2 * d)

def my22CellEvent2 (C d : Nat) : GSTOmegaEvent :=
  my22EventOfMass (C % 2 + 2 * ((C / 2 + 2 * d) % 3))

/-- The ordinary x4 event of the cell `(C, d)` by the repository's mass sectors. -/
def my22CellEvent4 (C d : Nat) : GSTOmegaEvent := my22EventOfMass4 (gstCellMassV2S C d)

/-- The repository's x2 bridge objects are the x2 cell: mass, output digit, carry, event symbol. -/
-- LABEL: RESTATEMENT of gstBinaryBridgeMassS / OutputS / NextCarryS / EventS (definitional)
theorem my22_bridge_objects (a d : Nat) :
    gstBinaryBridgeMassS a d = a + 2 * d ∧ gstBinaryBridgeOutputS a d = (a + 2 * d) % 3 ∧
      gstBinaryBridgeNextCarryS a d = (a + 2 * d) / 3 ∧ gstBinaryBridgeEventS a d = d + 3 * ((a + 2 * d) % 3) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Digit and carry vocabularies coincide (PF §0), recorded for the wide carry at multiplier four. -/
-- LABEL: RESTATEMENT of op114_pf_carry4_eq_gstCarryS / op114_pf_digit3_eq_gstDigitS (definitional)
theorem my22_wide_vocabulary (X p : Nat) :
    gstWideDigitS X p = gstDigitS X p ∧ gstWideCarryS 4 X p = gstCarryS X p ∧ my26Carry2 X p = gstWideCarryS 2 X p :=
  ⟨rfl, rfl, rfl⟩

/-! ## §1 The classifier and the path law -/

-- LABEL: RESTATEMENT of gst_omega_event_create_iff_raw (L8044-; S2's raw laws) on the cell classifier
theorem my22_classify_create_iff (d e : Nat) :
    my22Classify d e = GSTOmegaEvent.create ↔ (d ≠ 2 ∧ e = 2) := by
  unfold my22Classify
  by_cases hd : d = 2 <;> by_cases he : e = 2 <;> simp [hd, he]

-- LABEL: RESTATEMENT of gst_omega_event_destroy_iff_raw (L8044-; S2's raw laws) on the cell classifier
theorem my22_classify_destroy_iff (d e : Nat) :
    my22Classify d e = GSTOmegaEvent.destroy ↔ (d = 2 ∧ e ≠ 2) := by
  unfold my22Classify
  by_cases hd : d = 2 <;> by_cases he : e = 2 <;> simp [hd, he]

-- LABEL: RESTATEMENT of gst_omega_event_survive_iff_raw (L8044-; S2's raw laws) on the cell classifier
theorem my22_classify_survive_iff (d e : Nat) :
    my22Classify d e = GSTOmegaEvent.survive ↔ (d = 2 ∧ e = 2) := by
  unfold my22Classify
  by_cases hd : d = 2 <;> by_cases he : e = 2 <;> simp [hd, he]

-- LABEL: RESTATEMENT of gst_omega_event_of_state_eq_if (the NEITHER branch) on the cell classifier
theorem my22_classify_neither_iff (d e : Nat) :
    my22Classify d e = GSTOmegaEvent.neither ↔ (d ≠ 2 ∧ e ≠ 2) := by
  unfold my22Classify
  by_cases hd : d = 2 <;> by_cases he : e = 2 <;> simp [hd, he]

/-- Digit two at the x4 input of a cell, read on the phase-one event. -/
-- LABEL: NEW (classifier logic)
theorem my22_classify_left_iff (d e : Nat) :
    (my22Classify d e = GSTOmegaEvent.destroy ∨ my22Classify d e = GSTOmegaEvent.survive) ↔ d = 2 := by
  unfold my22Classify
  by_cases hd : d = 2 <;> by_cases he : e = 2 <;> simp [hd, he]

/-- Digit two at the output of a cell, read on its event. -/
-- LABEL: NEW (classifier logic)
theorem my22_classify_right_iff (d e : Nat) :
    (my22Classify d e = GSTOmegaEvent.create ∨ my22Classify d e = GSTOmegaEvent.survive) ↔ e = 2 := by
  unfold my22Classify
  by_cases hd : d = 2 <;> by_cases he : e = 2 <;> simp [hd, he]

/-- **THE PATH LAW.**  Two x2 cells glued at their common digit `e` compose as one cell from `d` to `f`: the
composition drops the middle digit.  (Pure classifier logic; the arithmetic enters in §3 through the carry bridge.) -/
-- LABEL: NEW (classifier logic)
theorem my22_compose_classify (d e f : Nat) :
    my22Compose (my22Classify d e) (my22Classify e f) = my22Classify d f := by
  unfold my22Compose my22Classify
  by_cases hd : d = 2 <;> by_cases he : e = 2 <;> by_cases hf : f = 2 <;> simp [hd, he, hf]

/-! ## §2 The x2 typed law: Boss's mass table IS the repository's event on the x2 cell -/

-- LABEL: RESTATEMENT of my26_carry2_lt_two (definitional)
theorem my22_carry2_lt_two (R p : Nat) : gstWideCarryS 2 R p < 2 := my26_carry2_lt_two R p

-- LABEL: RESTATEMENT of my26_carry2_zero (definitional)
theorem my22_carry2_zero (R : Nat) : gstWideCarryS 2 R 0 = 0 := my26_carry2_zero R

/-- Digits are ternary in the wide vocabulary too. -/
-- LABEL: RESTATEMENT of gst_digitS_lt_three_allS (definitional)
theorem my22_digit_lt_three (X p : Nat) : gstWideDigitS X p < 3 := gst_digitS_lt_three_allS X p

/-- **THE x2 TYPED LAW.**  On a legal x2 cell (`a < 2`, `d < 3`) Boss's mass table `2 = CREATE, 4 = DESTROY,
5 = SURVIVE` is exactly the repository's event classifier on the cell's input and output digits.  This is the
repository's `gst_binary_bridge_create_iff_event7S` / `_destroy_iff_event5S` / `_survive_iff_event8S` (L14333-L14357)
read in the event type `GSTOmegaEvent`. -/
-- LABEL: RESTATEMENT of gst_binary_bridge_create_iff_event7S, gst_binary_bridge_destroy_iff_event5S,
--   gst_binary_bridge_survive_iff_event8S (in GSTOmegaEvent; 6 cells by decide)
theorem my22_event_of_mass_classify (a d : Nat) (ha : a < 2) (hd : d < 3) :
    my22EventOfMass (a + 2 * d) = my22Classify d ((a + 2 * d) % 3) := by
  have hac : a = 0 ∨ a = 1 := by omega
  have hdc : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hac with h0 | h1 <;> rcases hdc with d0 | d1 | d2 <;>
    subst a <;> subst d <;> decide

/-- The x4 mass sectors are the repository's classifier on the x4 cell (12 cells by decide). -/
-- LABEL: RESTATEMENT of gst_cell_survive_iff_massV2S, gst_cell_create_iff_massV2S, gst_cell_destroy_iff_massV2S
--   (in GSTOmegaEvent)
theorem my22_event_of_mass4_classify (C d : Nat) (hC : C < 4) (hd : d < 3) :
    my22EventOfMass4 (gstCellMassV2S C d) = my22Classify d (gstCellOutputV2S C d) := by
  have hCc : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  have hdc : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hCc with h0 | h1 | h2 | h3 <;> rcases hdc with d0 | d1 | d2 <;>
    subst C <;> subst d <;> decide

/-- **ACTIVE x4 CELLS HAVE MASS IN {2, 5, 9, 10}**, read through the classifier: CREATE or DESTROY at a legal x4
cell is exactly the repository's CREATE sector `{2, 5}` or DESTROY sector `{9, 10}`. -/
-- LABEL: RESTATEMENT of gst_cell_create_iff_massV2S and gst_cell_destroy_iff_massV2S (the two sectors joined)
theorem my22_x4_active_iff_mass (C d : Nat) (hC : C < 4) (hd : d < 3) :
    (my22Classify d (gstCellOutputV2S C d) = GSTOmegaEvent.create ∨
      my22Classify d (gstCellOutputV2S C d) = GSTOmegaEvent.destroy) ↔
      (gstCellMassV2S C d = 2 ∨ gstCellMassV2S C d = 5 ∨ gstCellMassV2S C d = 9 ∨ gstCellMassV2S C d = 10) := by
  have hcre := gst_cell_create_iff_massV2S C d hC hd
  have hdes := gst_cell_destroy_iff_massV2S C d hC hd
  constructor
  · intro h
    rcases h with h | h
    · rcases hcre.mp ((my22_classify_create_iff d (gstCellOutputV2S C d)).mp h) with m | m
      · exact Or.inl m
      · exact Or.inr (Or.inl m)
    · rcases hdes.mp ((my22_classify_destroy_iff d (gstCellOutputV2S C d)).mp h) with m | m
      · exact Or.inr (Or.inr (Or.inl m))
      · exact Or.inr (Or.inr (Or.inr m))
  · intro h
    rcases h with m | m | m | m
    · exact Or.inl ((my22_classify_create_iff d (gstCellOutputV2S C d)).2 (hcre.2 (Or.inl m)))
    · exact Or.inl ((my22_classify_create_iff d (gstCellOutputV2S C d)).2 (hcre.2 (Or.inr m)))
    · exact Or.inr ((my22_classify_destroy_iff d (gstCellOutputV2S C d)).2 (hdes.2 (Or.inl m)))
    · exact Or.inr ((my22_classify_destroy_iff d (gstCellOutputV2S C d)).2 (hdes.2 (Or.inr m)))

/-- The x2 row event is the classifier on the row's input digit and the doubled number's digit. -/
-- LABEL: NEW (gst_wide_output_digit_exactS at B = 2 + my22_event_of_mass_classify)
theorem my22_event2_eq_classify (X p : Nat) :
    my22Event2 X p = my22Classify (gstWideDigitS X p) (gstWideDigitS (2 * X) p) := by
  unfold my22Event2
  rw [gst_wide_output_digit_exactS 2 X p]
  exact my22_event_of_mass_classify (gstWideCarryS 2 X p) (gstWideDigitS X p)
    (my22_carry2_lt_two X p) (my22_digit_lt_three X p)

/-- The repository's physical x4 event of row `p` (PB's `pbRowEvent`) is the classifier on the row's digit and the
digit of `4 * X` at `p`. -/
-- LABEL: RESTATEMENT of pb_event_cell + gst_wide_output_digit_exactS at B = 4
theorem my22_event4_eq_classify (X p : Nat) :
    pbRowEvent X p = my22Classify (gstWideDigitS X p) (gstWideDigitS (4 * X) p) := by
  have h := pb_event_cell X X p
  have hd : gstWideDigitS (4 * X) p = gstOutputDigit (gstCarryS X p) (gstDigitS X p) := by
    rw [gst_wide_output_digit_exactS 4 X p]
    rfl
  unfold pbRowEvent my22Classify
  rw [hd]
  exact h

/-! ## §3 The micro bridge table: 12 cells of x4 as two x2 events (kernel `decide` on the closed table) -/

/-- **THE MICRO BRIDGE TABLE** (GST_V2_MICRO_BRIDGE_TABLE §2).  Rows `(C, d)` for `C = 0, 1, 2, 3`, `d = 0, 1, 2`:
`(phase-one x2 event, phase-two x2 event, x4 event)`. -/
-- LABEL: NEW (kernel decide on the definitions of §0)
theorem my22_micro_bridge_table :
    List.map (fun cd : Nat × Nat =>
        (my22CellEvent1 cd.1 cd.2, my22CellEvent2 cd.1 cd.2, my22CellEvent4 cd.1 cd.2))
      [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)] =
    [(GSTOmegaEvent.neither, GSTOmegaEvent.neither, GSTOmegaEvent.neither),
     (GSTOmegaEvent.create, GSTOmegaEvent.destroy, GSTOmegaEvent.neither),
     (GSTOmegaEvent.destroy, GSTOmegaEvent.create, GSTOmegaEvent.survive),
     (GSTOmegaEvent.neither, GSTOmegaEvent.neither, GSTOmegaEvent.neither),
     (GSTOmegaEvent.create, GSTOmegaEvent.survive, GSTOmegaEvent.create),
     (GSTOmegaEvent.destroy, GSTOmegaEvent.neither, GSTOmegaEvent.destroy),
     (GSTOmegaEvent.neither, GSTOmegaEvent.create, GSTOmegaEvent.create),
     (GSTOmegaEvent.neither, GSTOmegaEvent.neither, GSTOmegaEvent.neither),
     (GSTOmegaEvent.survive, GSTOmegaEvent.destroy, GSTOmegaEvent.destroy),
     (GSTOmegaEvent.neither, GSTOmegaEvent.neither, GSTOmegaEvent.neither),
     (GSTOmegaEvent.neither, GSTOmegaEvent.neither, GSTOmegaEvent.neither),
     (GSTOmegaEvent.survive, GSTOmegaEvent.survive, GSTOmegaEvent.survive)] := by
  decide

/-- Phase one = CREATE -> DESTROY: the origin cell `(0, 1)` (x2 masses `(2, 4)`) is x4 NEITHER although a BIG2 is
realized and destroyed inside the two binary bridge layers. -/
-- LABEL: NEW (row (0,1) of the table)
theorem my22_phase_one_origin :
    my22CellEvent1 0 1 = GSTOmegaEvent.create ∧ my22CellEvent2 0 1 = GSTOmegaEvent.destroy ∧
      my22CellEvent4 0 1 = GSTOmegaEvent.neither := by
  decide

/-- Phase two NULL gate = DESTROY -> CREATE: the cell `(0, 2)` (x2 masses `(4, 2)`) is a full NULL Happy Gate. -/
-- LABEL: NEW (row (0,2) of the table)
theorem my22_phase_two_null_gate :
    my22CellEvent1 0 2 = GSTOmegaEvent.destroy ∧ my22CellEvent2 0 2 = GSTOmegaEvent.create ∧
      my22CellEvent4 0 2 = GSTOmegaEvent.survive := by
  decide

/-- GST+ gate = SURVIVE -> SURVIVE: the cell `(3, 2)` (x2 masses `(5, 5)`). -/
-- LABEL: NEW (row (3,2) of the table)
theorem my22_gst_plus_gate :
    my22CellEvent1 3 2 = GSTOmegaEvent.survive ∧ my22CellEvent2 3 2 = GSTOmegaEvent.survive ∧
      my22CellEvent4 3 2 = GSTOmegaEvent.survive := by
  decide

/-- **THE x4 MASS IS A FUNCTION OF THE PAIR OF x2 MASSES**: `C + 4d = 6 * (m1 / 3) + m2`, where
`m1 = C / 2 + 2d` and `m2 = C % 2 + 2 * (m1 % 3)` are the two x2 masses -- the 12 reachable pairs `(m1, m2)` are in
bijection with the 12 x4 masses (no hypothesis on `C`, `d`). -/
-- LABEL: NEW (core arithmetic on gstCellMassV2S)
theorem my22_mass_bridge (C d : Nat) :
    gstCellMassV2S C d = 6 * ((C / 2 + 2 * d) / 3) + (C % 2 + 2 * ((C / 2 + 2 * d) % 3)) := by
  unfold gstCellMassV2S
  omega

/-- Every legal x4 cell composes: the x4 event of `(C, d)` is the composition of its two x2 events. -/
-- LABEL: NEW (the path law on the 12 cells; kernel decide)
theorem my22_compose_cells (C d : Nat) (hC : C < 4) (hd : d < 3) :
    my22CellEvent4 C d = my22Compose (my22CellEvent1 C d) (my22CellEvent2 C d) := by
  have hCc : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  have hdc : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hCc with h0 | h1 | h2 | h3 <;> rcases hdc with d0 | d1 | d2 <;>
    subst C <;> subst d <;> decide

/-- Exactly eight of the sixteen event pairs are realized by a legal x4 cell; the other eight are impossible. -/
-- LABEL: NEW (kernel decide)
theorem my22_reachable_pairs :
    List.eraseDups
      (List.map (fun cd : Nat × Nat => (my22CellEvent1 cd.1 cd.2, my22CellEvent2 cd.1 cd.2))
        [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)]) =
    [(GSTOmegaEvent.neither, GSTOmegaEvent.neither), (GSTOmegaEvent.create, GSTOmegaEvent.destroy),
     (GSTOmegaEvent.destroy, GSTOmegaEvent.create), (GSTOmegaEvent.create, GSTOmegaEvent.survive),
     (GSTOmegaEvent.destroy, GSTOmegaEvent.neither), (GSTOmegaEvent.neither, GSTOmegaEvent.create),
     (GSTOmegaEvent.survive, GSTOmegaEvent.destroy), (GSTOmegaEvent.survive, GSTOmegaEvent.survive)] := by
  decide

/-! ## §4 THE COMPOSITION LAW: the x4 event of a physical row through MY26's carry bridge -/

/-- The phase-one carry of row `p` is the high bit of the repository's x4 carry
(MY26: `carry2 (2X) + 2 carry2 X = carry4 X`). -/
-- LABEL: NEW (my26_carry2_double + my26_carry2_lt_two)
theorem my22_phase_one_carry (X p : Nat) : gstWideCarryS 2 X p = gstCarryS X p / 2 := by
  have ha := my22_carry2_lt_two X p
  have hb := my22_carry2_lt_two (2 * X) p
  have h : gstWideCarryS 2 (2 * X) p + 2 * gstWideCarryS 2 X p = gstCarryS X p := my26_carry2_double X p
  omega

/-- The phase-two carry of row `p` is the low bit of the repository's x4 carry. -/
-- LABEL: NEW (my26_carry2_double + my26_carry2_lt_two)
theorem my22_phase_two_carry (X p : Nat) : gstWideCarryS 2 (2 * X) p = gstCarryS X p % 2 := by
  have ha := my22_carry2_lt_two X p
  have hb := my22_carry2_lt_two (2 * X) p
  have h : gstWideCarryS 2 (2 * X) p + 2 * gstWideCarryS 2 X p = gstCarryS X p := my26_carry2_double X p
  omega

/-- **PHASE-ONE CELL IDENTIFICATION.**  The x2 event of `X` at row `p` is the phase-one entry of the micro bridge
table at the repository's x4 cell `(gstCarryS X p, gstDigitS X p)` of the same row. -/
-- LABEL: NEW (my26_carry2_double)
theorem my22_phase_one_cell (X p : Nat) :
    my22Event2 X p = my22CellEvent1 (gstCarryS X p) (gstDigitS X p) := by
  unfold my22Event2 my22CellEvent1
  rw [my22_phase_one_carry X p, show gstWideDigitS X p = gstDigitS X p from rfl]

/-- **PHASE-TWO CELL IDENTIFICATION.**  The x2 event of `2 * X` at row `p` is the phase-two entry of the table at the
same x4 cell. -/
-- LABEL: NEW (my26_carry2_double + gst_wide_output_digit_exactS)
theorem my22_phase_two_cell (X p : Nat) :
    my22Event2 (2 * X) p = my22CellEvent2 (gstCarryS X p) (gstDigitS X p) := by
  unfold my22Event2 my22CellEvent2
  rw [my22_phase_two_carry X p, gst_wide_output_digit_exactS 2 X p, my22_phase_one_carry X p,
    show gstWideDigitS X p = gstDigitS X p from rfl]

/-- **THE COMPOSITION LAW.**  For every `X` and row `p`: the repository's physical x4 event of the row is the
composition, through the pair -> event function `my22Compose`, of the two x2 events of the row -- the x2 event of
`X -> 2X` (phase one) and the x2 event of `2X -> 4X` (phase two). -/
-- LABEL: NEW (pb_event_cell + gst_wide_output_digit_exactS + the path law)
theorem my22_composition (X p : Nat) :
    pbRowEvent X p = my22Compose (my22Event2 X p) (my22Event2 (2 * X) p) := by
  rw [my22_event4_eq_classify, my22_event2_eq_classify X p, my22_event2_eq_classify (2 * X) p,
    show gstWideDigitS X p = gstDigitS X p from rfl, show 2 * (2 * X) = 4 * X from by omega]
  exact (my22_compose_classify (gstDigitS X p) (gstWideDigitS (2 * X) p) (gstWideDigitS (4 * X) p)).symm

/-- **THE COMPOSITION LAW AT THE CELL.**  The x4 event of the physical cell of row `p` is the composition of the two
table entries of that very cell: the x4 cell `(C, d)` IS the pair of x2 cells `(C / 2, d)`, `(C % 2, e)`. -/
-- LABEL: NEW (my26_carry2_double + my22_composition)
theorem my22_composition_cell (X p : Nat) :
    pbRowEvent X p =
      my22Compose (my22CellEvent1 (gstCarryS X p) (gstDigitS X p))
        (my22CellEvent2 (gstCarryS X p) (gstDigitS X p)) := by
  rw [← my22_phase_one_cell X p, ← my22_phase_two_cell X p]
  exact my22_composition X p

/-- A digit two in the x4 output of a row is exactly a CREATE or SURVIVE in phase two. -/
-- LABEL: NEW (my22_composition; 16 event pairs by decide)
theorem my22_x4_two_iff_phase_two_two (e1 e2 : GSTOmegaEvent) :
    (my22Compose e1 e2 = GSTOmegaEvent.create ∨ my22Compose e1 e2 = GSTOmegaEvent.survive) ↔
      (e2 = GSTOmegaEvent.create ∨ e2 = GSTOmegaEvent.survive) := by
  rcases e1 <;> rcases e2 <;> decide

/-- **ACTIVE x4 EVENT = THE TWO PHASES DISAGREE.**  The x4 event is CREATE or DESTROY (ACTIVE mass `{2, 5, 9, 10}`)
exactly when exactly one of the two flags holds: a BIG2 at the x4 input (phase one DESTROY or SURVIVE), a BIG2 at
the x4 output (phase two CREATE or SURVIVE). -/
-- LABEL: NEW (my22Compose; 16 event pairs by decide)
theorem my22_x4_active_iff_phases (e1 e2 : GSTOmegaEvent) :
    (my22Compose e1 e2 = GSTOmegaEvent.create ∨ my22Compose e1 e2 = GSTOmegaEvent.destroy) ↔
      ((e1 = GSTOmegaEvent.destroy ∨ e1 = GSTOmegaEvent.survive) ↔
        ¬ (e2 = GSTOmegaEvent.create ∨ e2 = GSTOmegaEvent.survive)) := by
  rcases e1 <;> rcases e2 <;> decide

/-- The ACTIVE masses `{2, 5, 9, 10}` of a legal x4 cell, read on its two x2 events. -/
-- LABEL: NEW (my22_compose_cells + my22_x4_active_iff_mass + my22_x4_active_iff_phases)
theorem my22_x4_active_cells_iff_phases (C d : Nat) (hC : C < 4) (hd : d < 3) :
    (my22CellEvent4 C d = GSTOmegaEvent.create ∨ my22CellEvent4 C d = GSTOmegaEvent.destroy) ↔
      ((my22CellEvent1 C d = GSTOmegaEvent.destroy ∨ my22CellEvent1 C d = GSTOmegaEvent.survive) ↔
        ¬ (my22CellEvent2 C d = GSTOmegaEvent.create ∨ my22CellEvent2 C d = GSTOmegaEvent.survive)) := by
  rw [my22_compose_cells C d hC hd]
  exact my22_x4_active_iff_phases _ _

/-- A digit two in the x4 output of a row (a CREATE or SURVIVE x4 event) is exactly a CREATE or SURVIVE in phase two. -/
-- LABEL: NEW (my22_composition)
theorem my22_x4_two_iff_phase_two_two_row (X p : Nat) :
    (pbRowEvent X p = GSTOmegaEvent.create ∨ pbRowEvent X p = GSTOmegaEvent.survive) ↔
      (my22Event2 (2 * X) p = GSTOmegaEvent.create ∨ my22Event2 (2 * X) p = GSTOmegaEvent.survive) := by
  rw [my22_composition]
  exact my22_x4_two_iff_phase_two_two (my22Event2 X p) (my22Event2 (2 * X) p)

/-- **THE TRANSFER LAW.**  If `4 * R` has digit two at row `p` and `2 * R` does not, then the phase-one carry into
the row is one or `R` itself has digit two there: a digit two under x4 that is not a SURVIVE of phase one's BIG2 is
the phase-two CREATE `(b, e) = (0, 1)`, which needs a BIG2 of `R` at or below the row. -/
-- LABEL: NEW (gst_wide_output_digit_exactS at B = 2 on both phases + my26_carry2_lt_two)
theorem my22_digit_two_transfer (R p : Nat) (h : gstWideDigitS (4 * R) p = 2) :
    gstWideDigitS (2 * R) p = 2 ∨ gstWideCarryS 2 R p = 1 ∨ gstWideDigitS R p = 2 := by
  have ha := my22_carry2_lt_two R p
  have hb := my22_carry2_lt_two (2 * R) p
  have he := gst_wide_output_digit_exactS 2 R p
  have hf := gst_wide_output_digit_exactS 2 (2 * R) p
  rw [show 2 * (2 * R) = 4 * R from by omega] at hf
  have hd := my22_digit_lt_three R p
  have he3 := my22_digit_lt_three (2 * R) p
  have hf3 := my22_digit_lt_three (4 * R) p
  have he2 : gstWideDigitS (2 * R) p + 3 * ((gstWideCarryS 2 R p + 2 * gstWideDigitS R p) / 3) =
      gstWideCarryS 2 R p + 2 * gstWideDigitS R p := by
    rw [he]
    exact Nat.mod_add_div _ 3
  have hf2 : gstWideDigitS (4 * R) p + 3 * ((gstWideCarryS 2 (2 * R) p + 2 * gstWideDigitS (2 * R) p) / 3) =
      gstWideCarryS 2 (2 * R) p + 2 * gstWideDigitS (2 * R) p := by
    rw [hf]
    exact Nat.mod_add_div _ 3
  clear he hf
  rcases (show gstWideCarryS 2 R p = 0 ∨ gstWideCarryS 2 R p = 1 by omega) with c0 | c1
  · rw [c0] at he2
    rcases (show gstWideDigitS R p = 0 ∨ gstWideDigitS R p = 1 ∨ gstWideDigitS R p = 2 by omega) with d0 | d1 | d2
    · rw [d0] at he2
      have he0 : gstWideDigitS (2 * R) p = 0 := by omega
      rw [he0] at hf2
      omega
    · rw [d1] at he2
      exact Or.inl (by omega)
    · exact Or.inr (Or.inr d2)
  · exact Or.inr (Or.inl c1)

/-- **A CARRY-ONE x2 CELL NEEDS A BIG2 BELOW.**  The x2 carry into row `p` is zero, or `R` has a digit two at
some row below `p`. -/
-- LABEL: NEW (gst_wide_carry_forward_exactS at B = 2, induction)
theorem my22_carry2_zero_or_two_below (R : Nat) :
    ∀ p, gstWideCarryS 2 R p = 0 ∨ ∃ q, q < p ∧ gstWideDigitS R q = 2 := by
  intro p
  induction p with
  | zero => exact Or.inl (my22_carry2_zero R)
  | succ p ih =>
    rcases ih with h | h
    · rw [gst_wide_carry_forward_exactS 2 R p, h]
      by_cases hd : gstWideDigitS R p = 2
      · exact Or.inr ⟨p, Nat.lt_succ_self p, hd⟩
      · have hlt := my22_digit_lt_three R p
        exact Or.inl (by omega)
    · obtain ⟨q, hq, hd⟩ := h
      exact Or.inr ⟨q, Nat.lt_succ_of_lt hq, hd⟩

/-- **THE DIGIT-TWO TRANSFER, ABSOLUTE FORM.**  A digit two of `4 * R` at row `p` is a digit two of `2 * R` at the
same row, or `R` has a digit two at some row `≤ p`. -/
-- LABEL: NEW (my22_digit_two_transfer + my22_carry2_zero_or_two_below)
theorem my22_digit_two_transfer_abs (R p : Nat) (h : gstWideDigitS (4 * R) p = 2) :
    gstWideDigitS (2 * R) p = 2 ∨ ∃ q, q ≤ p ∧ gstWideDigitS R q = 2 := by
  rcases my22_digit_two_transfer R p h with h2 | h1 | hd
  · exact Or.inl h2
  · rcases my22_carry2_zero_or_two_below R p with h0 | hex
    · rw [h1] at h0
      exact absurd h0 (by decide)
    · obtain ⟨q, hq, hq2⟩ := hex
      exact Or.inr ⟨q, by omega, hq2⟩
  · exact Or.inr ⟨p, Nat.le_refl p, hd⟩

/-! ## §5 The quiet band through the x2 layers -/

/-- **THE x2 QUIET BAND.**  If the rows below `P` carry no digit two, the x2 carry is zero at every row `≤ P`. -/
-- LABEL: NEW (gst_wide_carry_forward_exactS at B = 2, the x2 twin of op114_pf_quiet_band)
theorem my22_carry2_quiet_band (R P : Nat) (hQ : ∀ q, q < P → gstWideDigitS R q ≠ 2) :
    ∀ p, p ≤ P → gstWideCarryS 2 R p = 0 := by
  intro p
  induction p with
  | zero => intro _; exact my22_carry2_zero R
  | succ p ih =>
    intro hle
    have hp : p ≤ P := by omega
    have h0 := ih hp
    rw [gst_wide_carry_forward_exactS 2 R p, h0]
    have hd := hQ p (by omega)
    have hlt := my22_digit_lt_three R p
    omega

/-- On a quiet prefix `0..P` the x2 chart of `R` CREATEs exactly at the digit-one rows: the doubled number
`2 * R` has digit two at row `p ≤ P` iff `R` has digit one there. -/
-- LABEL: NEW (my22_carry2_quiet_band + gst_wide_output_digit_exactS at B = 2)
theorem my22_quiet_band_digit_two_iff (R P : Nat) (hQ : ∀ q, q ≤ P → gstWideDigitS R q ≠ 2) :
    ∀ p, p ≤ P → (gstWideDigitS (2 * R) p = 2 ↔ gstWideDigitS R p = 1) := by
  intro p hle
  have hc := my22_carry2_quiet_band R P (fun q hq => hQ q (by omega)) p hle
  rw [gst_wide_output_digit_exactS 2 R p, hc]
  have hlt := my22_digit_lt_three R p
  constructor
  · intro h
    rcases (show gstWideDigitS R p = 0 ∨ gstWideDigitS R p = 1 ∨ gstWideDigitS R p = 2 by omega) with d0 | d1 | d2
    · rw [d0] at h; exact absurd h (by decide)
    · exact d1
    · rw [d2] at h; exact absurd h (by decide)
  · intro h
    rw [h] <;> decide

/-- Typed form: on a quiet prefix the phase-one event of row `p` is CREATE at a digit-one row and NEITHER at a
digit-zero row. -/
-- LABEL: NEW (my22_event2_eq_classify + my22_quiet_band_digit_two_iff)
theorem my22_event2_quiet_band (R P : Nat) (hQ : ∀ q, q ≤ P → gstWideDigitS R q ≠ 2) :
    ∀ p, p ≤ P →
      my22Event2 R p = (if gstWideDigitS R p = 1 then GSTOmegaEvent.create else GSTOmegaEvent.neither) := by
  intro p hle
  rw [my22_event2_eq_classify]
  have hlt := my22_digit_lt_three R p
  have h := my22_quiet_band_digit_two_iff R P hQ p hle
  have hq := hQ p hle
  by_cases hd : gstWideDigitS R p = 1
  · have h2 : gstWideDigitS (2 * R) p = 2 := h.2 hd
    have hcr : my22Classify (gstWideDigitS R p) (gstWideDigitS (2 * R) p) = GSTOmegaEvent.create :=
      (my22_classify_create_iff _ _).2 ⟨by omega, h2⟩
    rw [hcr, if_pos hd]
  · have h2 : gstWideDigitS (2 * R) p ≠ 2 := fun hcon => hd (h.1 hcon)
    have hne : my22Classify (gstWideDigitS R p) (gstWideDigitS (2 * R) p) = GSTOmegaEvent.neither :=
      (my22_classify_neither_iff _ _).2 ⟨by omega, h2⟩
    rw [hne, if_neg hd]

/-- **ON A QUIET PREFIX THE PHASE-TWO CARRY IS THE x4 CARRY.**  Phase one carries nothing (`a = 0`), so MY26's bridge
`C = 2a + b` leaves `b = C`: the x2 carry of `2 * R` at row `p` is the repository's x4 carry of `R`. -/
-- LABEL: NEW (my26_carry2_double + my22_carry2_quiet_band)
theorem my22_phase_two_carry_quiet (R P : Nat) (hQ : ∀ q, q ≤ P → gstWideDigitS R q ≠ 2) :
    ∀ p, p ≤ P → gstWideCarryS 2 (2 * R) p = gstCarryS R p := by
  intro p hle
  have h0 := my22_carry2_quiet_band R P (fun q hq => hQ q (by omega)) p hle
  have h : gstWideCarryS 2 (2 * R) p + 2 * gstWideCarryS 2 R p = gstCarryS R p := my26_carry2_double R p
  omega

/-- Hence, on a quiet prefix, the phase-two carry into row `p + 1` is the digit of `R` at row `p` (PF's
`op114_pf_quiet_carry_is_previous_digit` read on the x2 carry of the doubled number). -/
-- LABEL: NEW (my22_phase_two_carry_quiet + op114_pf_quiet_carry_is_previous_digit)
theorem my22_phase_two_carry_is_previous_digit (R P : Nat) (hQ : ∀ q, q ≤ P → gstWideDigitS R q ≠ 2) :
    ∀ p, p < P → gstWideCarryS 2 (2 * R) (p + 1) = gstWideDigitS R p := by
  intro p hp
  rw [my22_phase_two_carry_quiet R P hQ (p + 1) (by omega)]
  have hQ' : ∀ q, q ≤ P → digit3 R q ≠ 2 := by
    intro q hq
    rw [op114_pf_digit3_eq_gstDigitS]
    exact hQ q hq
  have h := op114_pf_quiet_carry_is_previous_digit R P hQ' p hp
  rw [op114_pf_carry4_eq_gstCarryS, op114_pf_digit3_eq_gstDigitS] at h
  exact h

/-- **THE QUIET-PREFIX MICRO TABLE.**  On a quiet prefix `0..P` of `R`, at every row `1 ≤ p ≤ P` the x4 cell is
`(d_{p-1}, d_p)` and the phase pair is one of three kinds:
`11` -> `(CREATE, SURVIVE)`, x4 CREATE (the digit two of `4R` is born here);
`01` -> `(CREATE, DESTROY)`, x4 NEITHER -- the HIDDEN BIG2 of phase one ("the x4 event hides the intermediate x2
BIG2 realization", DC §2);
`d_p = 0` -> `(NEITHER, NEITHER)`, x4 NEITHER. -/
-- LABEL: NEW (my22_composition + my22_phase_two_carry_is_previous_digit + my22_carry2_quiet_band)
theorem my22_quiet_prefix_micro_table (R P : Nat) (hQ : ∀ q, q ≤ P → gstWideDigitS R q ≠ 2) :
    ∀ p, 1 ≤ p → p ≤ P →
      ((gstWideDigitS R (p - 1) = 1 ∧ gstWideDigitS R p = 1) ∧
          (my22Event2 R p, my22Event2 (2 * R) p) = (GSTOmegaEvent.create, GSTOmegaEvent.survive) ∧
          pbRowEvent R p = GSTOmegaEvent.create) ∨
      ((gstWideDigitS R (p - 1) = 0 ∧ gstWideDigitS R p = 1) ∧
          (my22Event2 R p, my22Event2 (2 * R) p) = (GSTOmegaEvent.create, GSTOmegaEvent.destroy) ∧
          pbRowEvent R p = GSTOmegaEvent.neither) ∨
      (gstWideDigitS R p = 0 ∧
          (my22Event2 R p, my22Event2 (2 * R) p) = (GSTOmegaEvent.neither, GSTOmegaEvent.neither) ∧
          pbRowEvent R p = GSTOmegaEvent.neither) := by
  intro p hp1 hpP
  have hpb : gstWideCarryS 2 (2 * R) p = gstWideDigitS R (p - 1) := by
    have h := my22_phase_two_carry_is_previous_digit R P hQ (p - 1) (by omega)
    rw [show p - 1 + 1 = p from by omega] at h
    exact h
  have hpa := my22_carry2_quiet_band R P (fun q hq => hQ q (by omega)) p (by omega)
  have he := gst_wide_output_digit_exactS 2 R p
  rw [hpa] at he
  have hf := gst_wide_output_digit_exactS 2 (2 * R) p
  rw [show 2 * (2 * R) = 4 * R from by omega, hpb] at hf
  rw [my22_composition R p, my22_event2_eq_classify R p, my22_event2_eq_classify (2 * R) p,
    show 2 * (2 * R) = 4 * R from by omega]
  have hlt := my22_digit_lt_three R p
  have hlt1 := my22_digit_lt_three R (p - 1)
  have hq := hQ p (by omega)
  have hq1 := hQ (p - 1) (by omega)
  rcases (show gstWideDigitS R p = 0 ∨ gstWideDigitS R p = 1 by omega) with h0 | h1
  · rw [h0] at he ⊢
    have he0 : gstWideDigitS (2 * R) p = 0 := by rw [he] <;> decide
    rw [he0] at hf ⊢
    rcases (show gstWideDigitS R (p - 1) = 0 ∨ gstWideDigitS R (p - 1) = 1 by omega) with k0 | k1
    · have hf0 : gstWideDigitS (4 * R) p = 0 := by rw [hf, k0] <;> decide
      rw [hf0, k0]
      decide
    · have hf1 : gstWideDigitS (4 * R) p = 1 := by rw [hf, k1] <;> decide
      rw [hf1, k1]
      decide
  · rw [h1] at he ⊢
    have he2 : gstWideDigitS (2 * R) p = 2 := by rw [he] <;> decide
    rw [he2] at hf ⊢
    rcases (show gstWideDigitS R (p - 1) = 0 ∨ gstWideDigitS R (p - 1) = 1 by omega) with k0 | k1
    · have hf1 : gstWideDigitS (4 * R) p = 1 := by rw [hf, k0] <;> decide
      rw [hf1, k0]
      decide
    · have hf2 : gstWideDigitS (4 * R) p = 2 := by rw [hf, k1] <;> decide
      rw [hf2, k1]
      decide

/-- **WHERE A DIGIT TWO CAN FIRST APPEAR UNDER x4 (quiet prefix).**  On a quiet prefix `0..P` of `R`, the x4 chart
`R -> 4R` has digit two at row `1 ≤ p ≤ P` exactly at the rows where `R` reads the word `11` (rows `p-1, p`); these
are CREATE events, born as a phase-one CREATE that SURVIVES phase two.  So the first digit two of `4R` inside the
prefix sits at the second one of the first `11` of `R`, and if `R` has no `11` in the prefix then `4R` has no digit
two in rows `1..P`. -/
-- LABEL: RESTATEMENT of op114_pf_quiet_carry_is_previous_digit + op114_pf_band_create_iff, read through the
--   composition law (my22_quiet_prefix_micro_table)
theorem my22_quiet_prefix_create_iff (R P : Nat) (hQ : ∀ q, q ≤ P → gstWideDigitS R q ≠ 2) :
    ∀ p, 1 ≤ p → p ≤ P →
      (gstWideDigitS (4 * R) p = 2 ↔ (gstWideDigitS R (p - 1) = 1 ∧ gstWideDigitS R p = 1)) := by
  intro p hp1 hpP
  have hc : pbRowEvent R p = my22Classify (gstWideDigitS R p) (gstWideDigitS (4 * R) p) :=
    my22_event4_eq_classify R p
  rcases my22_quiet_prefix_micro_table R P hQ p hp1 hpP with
    ⟨⟨k1, h1⟩, _, hev⟩ | ⟨⟨k0, h1⟩, _, hev⟩ | ⟨h0, _, hev⟩
  · rw [hev, h1] at hc
    constructor
    · intro _
      exact ⟨k1, h1⟩
    · intro _
      exact (my22_classify_create_iff _ _).1 hc.symm |>.2
  · rw [hev, h1] at hc
    have hne : gstWideDigitS (4 * R) p ≠ 2 := ((my22_classify_neither_iff _ _).1 hc.symm).2
    constructor
    · intro h
      exact absurd h hne
    · intro h
      exact absurd h.1 (by omega)
  · rw [hev, h0] at hc
    have hne : gstWideDigitS (4 * R) p ≠ 2 := ((my22_classify_neither_iff _ _).1 hc.symm).2
    constructor
    · intro h
      exact absurd h hne
    · intro h
      exact absurd h.2 (by omega)

/-! ## §6 The powers: the x4 chart of `4^K` is the pair of x2 charts of `2^(2K)` and `2^(2K+1)` -/

/-- **THE x4 CHART OF `4^K` READ IN PAIRS.**  For every `K` and row `p`, the repository's x4 event of the row of
`4^K = 2^(2K)` is the composition of the x2 event of `2^(2K) -> 2^(2K+1)` with the x2 event of
`2^(2K+1) -> 2^(2K+2) = 4^(K+1)`. -/
-- LABEL: NEW (op114_qw3_four_pow_eq_two_pow + my22_composition)
theorem my22_composition_power (K p : Nat) :
    pbRowEvent (4 ^ K) p =
      my22Compose (my22Event2 (2 ^ (2 * K)) p) (my22Event2 (2 ^ (2 * K + 1)) p) := by
  have h4 : 4 ^ K = 2 ^ (2 * K) := op114_qw3_four_pow_eq_two_pow K
  have h2 : 2 ^ (2 * K + 1) = 2 * 2 ^ (2 * K) := by rw [Nat.pow_succ 2 (2 * K), Nat.mul_comm]
  rw [h4, h2]
  exact my22_composition (2 ^ (2 * K)) p

/-- The transfer law on the powers: a digit two of `4^(K+1) = 2^(2K+2)` at row `p` is a digit two of
`2^(2K+1)` at the row, or `2^(2K)` has a digit two at some row `≤ p`. -/
-- LABEL: NEW (op114_qw3_four_pow_eq_two_pow + my22_digit_two_transfer_abs)
theorem my22_digit_two_transfer_power (K p : Nat) (h : gstWideDigitS (4 ^ (K + 1)) p = 2) :
    gstWideDigitS (2 ^ (2 * K + 1)) p = 2 ∨ ∃ q, q ≤ p ∧ gstWideDigitS (2 ^ (2 * K)) q = 2 := by
  have h4 : 4 ^ K = 2 ^ (2 * K) := op114_qw3_four_pow_eq_two_pow K
  have hp : 4 ^ (K + 1) = 4 * 4 ^ K := by rw [Nat.pow_succ 4 K, Nat.mul_comm]
  have h2 : 2 ^ (2 * K + 1) = 2 * 2 ^ (2 * K) := by rw [Nat.pow_succ 2 (2 * K), Nat.mul_comm]
  rw [hp, h4] at h
  rcases my22_digit_two_transfer_abs (2 ^ (2 * K)) p h with h22 | hex
  · rw [h2]
    exact Or.inl h22
  · exact Or.inr hex

/-! ## §7 Boss's pure-power coordinate `m_(n,p) = floor(2^(n+1)/3^p) mod 6` -/

/-- **THE PURE-POWER COORDINATE IS THE x2 CELL MASS**: `floor(2^(n+1)/3^p) mod 6` is the mass
`carry2 (2^n) p + 2 * digit (2^n) p` of the x2 cell of `2^n` at row `p` -- so the x2 event of `2^n` at row `p`
is read off `m_(n,p)`: `2 = CREATE, 4 = DESTROY, 5 = SURVIVE`. -/
-- LABEL: NEW (gst_wide_quotient_decompositionS at B = 2)
theorem my22_mass_coordinate (n p : Nat) :
    2 ^ (n + 1) / 3 ^ p % 6 = gstWideCarryS 2 (2 ^ n) p + 2 * gstWideDigitS (2 ^ n) p := by
  have h := gst_wide_quotient_decompositionS 2 (2 ^ n) p
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ 2 n, Nat.mul_comm]
  rw [hpow, h]
  have hlt := my22_carry2_lt_two (2 ^ n) p
  unfold gstWideDigitS
  have e : gstWideCarryS 2 (2 ^ n) p + 2 * (2 ^ n / 3 ^ p) =
      (gstWideCarryS 2 (2 ^ n) p + 2 * ((2 ^ n / 3 ^ p) % 3)) + (2 ^ n / 3 ^ p) / 3 * 6 := by
    have hdm := Nat.div_add_mod (2 ^ n / 3 ^ p) 3
    omega
  rw [e, Nat.add_mul_mod_self_right]
  have hbound : ∀ c Q : Nat, c < 2 → Q % 3 < 3 → c + 2 * (Q % 3) < 6 := by
    intro c Q hc hQ
    omega
  exact Nat.mod_eq_of_lt (hbound _ _ hlt (Nat.mod_lt _ (show 0 < 3 by decide)))

/-- The x2 event of the pure power `2^n` at row `p` in Boss's coordinate. -/
-- LABEL: NEW (definition + my22_mass_coordinate)
theorem my22_event2_pure_power (n p : Nat) :
    my22Event2 (2 ^ n) p = my22EventOfMass (2 ^ (n + 1) / 3 ^ p % 6) := by
  unfold my22Event2
  rw [my22_mass_coordinate n p]

/-! ## §8 The origin-trit event law (move 24) -/

/-- The repository's trit-zero Navigation law, named for §8: `Nav t (3m) = 3 * Nav (t+1) m`. -/
-- LABEL: RESTATEMENT of gst_navigation_constant_mul3 (definitional)
theorem my22_nav_trit_zero (t m : Nat) (ht : 1 ≤ t) :
    gstNavigationConstant t (3 * m) = 3 * gstNavigationConstant (t + 1) m :=
  gst_navigation_constant_mul3 t m ht

/-- **THE ORIGIN-TRIT DIGIT LAW.**  The prefix-one tail `X_t(u) = c t / 3 + 4^(3^t) * Nav (t+1) u` (the repository's
`gstPrefixOneUPotentialTailS`, the tail after the prefix one of QW4's `Nav (t+1) (3u+1) = 1 + 3 X_t(u)`) has first
digit `(2 + u) mod 3`: origin trit `u mod 3 = 0, 1, 2` exposes digit `2, 0, 1`. -/
-- LABEL: NEW (c_mod9 + gst_pow4_mod3_oneS + gstNavigationConstant_mod3 + gst_navigation_constant_mul3)
theorem my22_origin_trit_digit (t u : Nat) (ht : 1 ≤ t) :
    gstDigitS (gstPrefixOneUPotentialTailS t u) 0 = (2 + u) % 3 := by
  have hc := c_mod9 t ht
  have hdm := Nat.div_add_mod (c t) 9
  have hz : c t / 3 % 3 = 2 := by omega
  have hA : 4 ^ (3 ^ t) % 3 = 1 := gst_pow4_mod3_oneS (3 ^ t)
  have hnav : gstNavigationConstant (t + 1) u % 3 = u % 3 := by
    by_cases hu3 : u % 3 = 0
    · have hd : 3 * (u / 3) + u % 3 = u := Nat.div_add_mod u 3
      have hm : u = 3 * (u / 3) := by omega
      rw [hm, my22_nav_trit_zero (t + 1) (u / 3) (by omega), Nat.mul_mod_right, Nat.mul_mod_right]
    · exact gstNavigationConstant_mod3 (t + 1) u (by omega) (by omega) hu3
  have hd0 : gstDigitS (gstPrefixOneUPotentialTailS t u) 0 = gstPrefixOneUPotentialTailS t u % 3 := by
    unfold gstDigitS gstPrefixOneUPotentialTailS
    rw [Nat.pow_zero, Nat.div_one]
  rw [hd0]
  unfold gstPrefixOneUPotentialTailS
  rw [Nat.add_mod, Nat.mul_mod, hA, hz, hnav]
  omega

/-- The seeded cell of row `p` of the seed-`z` affine trace on `X` (the repository's `GSTSeededBadTraceS z X`
cells `gstAffineMulCarryS 4 z X`): PB's physical cell with its parent carry replaced by the seeded carry. -/
def my22SeededCell (z X p : Nat) : GSTOmegaState :=
  { pbCell 1 X p with parentCarry := gstAffineMulCarryS 4 z X p }

/-- The repository's typed Ω event of a seeded cell is the classifier on the cell (S2's equation). -/
-- LABEL: RESTATEMENT of gst_omega_event_of_state_eq_if on the seeded cell (definitional)
theorem my22_seeded_event_eq_classify (z X p : Nat) :
    gstOmegaEventOfState (my22SeededCell z X p) =
      my22Classify (gstDigitS X p) (gstOutputDigit (gstAffineMulCarryS 4 z X p) (gstDigitS X p)) := by
  rw [gst_omega_event_of_state_eq_if]
  rfl

/-- **THE ORIGIN-TRIT EVENT LAW** (GST_V2_ORIGIN_TRIT_EVENT_AND_RENORMALIZATION §3), in the repository's typed event:
on the prefix-one tail with the parent seed `1` (the seed-one affine trace of QW4's trit-one origin), the Ω event of
the cell of origin trit `u mod 3` is `0 -> DESTROY`, `1 -> NEITHER (NULL)`, `2 -> CREATE`. -/
-- LABEL: NEW (my22_origin_trit_digit + my22_seeded_event_eq_classify; the trit-one origin is QW4's
--   op114_qw4_nav_trit_one, the physical cell is PB's pbCell, the event is S2's equation)
theorem my22_origin_trit_event (t u : Nat) (ht : 1 ≤ t) :
    gstOmegaEventOfState (my22SeededCell 1 (gstPrefixOneUPotentialTailS t u) 0) =
      (if u % 3 = 0 then GSTOmegaEvent.destroy
       else if u % 3 = 1 then GSTOmegaEvent.neither else GSTOmegaEvent.create) := by
  have hseed : gstAffineMulCarryS 4 1 (gstPrefixOneUPotentialTailS t u) 0 = 1 := by
    unfold gstAffineMulCarryS
    rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero, Nat.div_one]
  rw [my22_seeded_event_eq_classify, hseed]

  have hd := my22_origin_trit_digit t u ht
  have hu : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hu with h0 | h1 | h2
  · have hd2 : gstDigitS (gstPrefixOneUPotentialTailS t u) 0 = 2 := by rw [hd]; omega
    rw [hd2, if_pos h0]
    decide
  · have hd2 : gstDigitS (gstPrefixOneUPotentialTailS t u) 0 = 0 := by rw [hd]; omega
    rw [hd2, if_neg (by omega), if_pos h1]
    decide
  · have hd2 : gstDigitS (gstPrefixOneUPotentialTailS t u) 0 = 1 := by rw [hd]; omega
    rw [hd2, if_neg (by omega), if_neg (by omega)]
    decide

/-- The trit-one origin `Nav (t+1) (3u+1) = 1 + 3 * X_t(u)` (QW4): digit zero of the Navigation Constant of a
trit-one origin is the prefix one and the tail is the prefix-one tail above. -/
-- LABEL: RESTATEMENT of op114_qw4_nav_trit_one (definitional)
theorem my22_nav_trit_one (t u : Nat) :
    gstNavigationConstant (t + 1) (3 * u + 1) = 1 + 3 * gstPrefixOneUPotentialTailS (t + 1) u :=
  op114_qw4_nav_trit_one t u

/-- **THE ORIGIN-TRIT EVENT LAW, PHYSICAL FORM.**  The "parent incoming seed `1`" of the doc is the repository's own
physical carry: the Navigation Constant of a trit-one origin is `1 + 3 X` (QW4), so its digit zero is the prefix one
and its physical x4 carry into row one is exactly `1`.  Hence PB's physical event of row one is selected by the
origin trit `u mod 3`: `0 -> DESTROY`, `1 -> NEITHER (NULL)`, `2 -> CREATE`. -/
-- LABEL: NEW (op114_qw4_nav_trit_one + pb_event_cell + my22_origin_trit_digit)
theorem my22_origin_trit_event_physical (t u : Nat) (ht : 1 ≤ t) :
    pbRowEvent (gstNavigationConstant (t + 1) (3 * u + 1)) 1 =
      (if u % 3 = 0 then GSTOmegaEvent.destroy
       else if u % 3 = 1 then GSTOmegaEvent.neither else GSTOmegaEvent.create) := by
  have hnav := my22_nav_trit_one t u
  have hd := my22_origin_trit_digit (t + 1) u (by omega)
  have hN3 : gstNavigationConstant (t + 1) (3 * u + 1) % 3 = 1 := by
    rw [hnav, Nat.add_mul_mod_self_left] <;> exact Nat.mod_eq_of_lt (by decide)
  have hc : gstCarryS (gstNavigationConstant (t + 1) (3 * u + 1)) 1 = 1 := by
    unfold gstCarryS
    -- REPAIR (lane run 52946500331): under Mathlib the unfolded goal keeps `3 ^ 1`; reduce it first.
    rw [Nat.pow_one, hN3] <;> decide
  have hd1 : gstDigitS (gstNavigationConstant (t + 1) (3 * u + 1)) 1 = (2 + u) % 3 := by
    unfold gstDigitS
    rw [Nat.pow_one, hnav, Nat.add_mul_div_left _ _ (show 0 < 3 by decide)]
    have h1 : (1 : Nat) / 3 = 0 := by decide
    rw [h1, Nat.zero_add]
    unfold gstDigitS at hd
    rw [Nat.pow_zero, Nat.div_one] at hd
    exact hd
  have hev := pb_event_cell (gstNavigationConstant (t + 1) (3 * u + 1)) (gstNavigationConstant (t + 1) (3 * u + 1)) 1
  unfold pbRowEvent
  rw [hev, hc, hd1]
  have hu : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hu with h0 | h1 | h2
  · have hr : (2 + u) % 3 = 2 := by omega
    rw [hr, if_pos h0]
    decide
  · have hr : (2 + u) % 3 = 0 := by omega
    have hu0 : ¬ (u % 3 = 0) := by omega
    rw [hr, if_neg hu0, if_pos h1]
    decide
  · have hr : (2 + u) % 3 = 1 := by omega
    have hu0 : ¬ (u % 3 = 0) := by omega
    have hu1 : ¬ (u % 3 = 1) := by omega
    rw [hr, if_neg hu0, if_neg hu1]
    decide

/-! ## §9 The renormalization `F_s^3(3Y) = 3 F_(s+1)(Y)` (move 24) -/

/-- The repository's own `F_s`: the canonical one-step recurrence of the Navigation Constant
(`gst_navigation_constant_general_recurrence` at `k = 0`): `Q_s(m+1) = c_s + A_s * Q_s(m)` with `A_s = 4^(3^s)`. -/
def my22F (s Y : Nat) : Nat := c s + 4 ^ (3 ^ s) * Y

/-- The repository's one-step recurrence in `F` form: `Q_s(m+1) = F_s (Q_s m)`. -/
-- LABEL: RESTATEMENT of gst_navigation_constant_general_recurrence (k = 0)
theorem my22_nav_recurrence (s m : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (m + 1) = my22F s (gstNavigationConstant s m) := by
  have h := gst_navigation_constant_general_recurrence s 0 m hs
  unfold my22F
  simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero] at h
  rw [Nat.add_comm 1 m] at h
  exact h

-- LABEL: NEW (core arithmetic helper)
theorem my22_square (x : Nat) : (1 + x) * (1 + x) = 1 + 2 * x + x * x := by
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- `3 * c_(s+1) = c_s * (1 + A_s + A_s^2)`: the coefficient identity behind the renormalization (the doc's
`3 c_(s+1) = c_s (1 + A_s + A_s^2)`, here from the repository's `c_recursion` and `lte_identity`). -/
-- LABEL: NEW (c_recursion + lte_identity)
theorem my22_c_identity (s : Nat) (hs : 1 ≤ s) :
    3 * c (s + 1) = c s * (1 + 4 ^ (3 ^ s) + 4 ^ (3 ^ s) * 4 ^ (3 ^ s)) := by
  have hrec := c_recursion s hs
  have hA : 4 ^ (3 ^ s) = 1 + 3 ^ (s + 1) * c s := lte_identity s hs
  have hu2 : 3 ^ (s + 1) * 3 ^ (s + 1) = 3 * 3 ^ (2 * s + 1) := by
    rw [← Nat.pow_add, show s + 1 + (s + 1) = 2 * s + 1 + 1 from by omega, Nat.pow_succ, Nat.mul_comm]
  have e2 : c s ^ 2 = c s * c s := by rw [Nat.pow_succ, Nat.pow_one]
  have e3 : c s ^ 3 = c s * c s * c s := by rw [Nat.pow_succ, e2, Nat.mul_assoc]
  rw [e2, e3] at hrec
  rw [show 3 ^ (s + 1) * (c s * c s) = 3 ^ (s + 1) * c s * c s from by ac_rfl,
    show 3 ^ (2 * s + 1) * (c s * c s * c s) = 3 ^ (2 * s + 1) * c s * c s * c s from by ac_rfl] at hrec
  rw [hA, my22_square (3 ^ (s + 1) * c s)]
  have m1 : c s * (3 ^ (s + 1) * c s) = 3 ^ (s + 1) * c s * c s := by ac_rfl
  have m2 : c s * (2 * (3 ^ (s + 1) * c s)) = 2 * (3 ^ (s + 1) * c s * c s) := by ac_rfl
  have m3 : c s * ((3 ^ (s + 1) * c s) * (3 ^ (s + 1) * c s)) = 3 * (3 ^ (2 * s + 1) * c s * c s * c s) := by
    have e1 : c s * ((3 ^ (s + 1) * c s) * (3 ^ (s + 1) * c s)) = (3 ^ (s + 1) * 3 ^ (s + 1)) * (c s * c s * c s) := by
      ac_rfl
    rw [e1, hu2]
    ac_rfl
  simp only [Nat.mul_add, Nat.mul_one]
  rw [m1, m2, m3]
  omega

/-- **THE THREE-TO-ONE RENORMALIZATION** (GST_V2_ORIGIN_TRIT_EVENT_AND_RENORMALIZATION §6): `F_s^3(3Y) = 3 * F_(s+1)(Y)`
-- three level-`s` phase steps equal one level-`s+1` step after the canonical factor-three embedding. -/
-- LABEL: NEW (my22_c_identity + lte_identity)
theorem my22_renormalization (s Y : Nat) (hs : 1 ≤ s) :
    my22F s (my22F s (my22F s (3 * Y))) = 3 * my22F (s + 1) Y := by
  have hAB : 4 ^ (3 ^ (s + 1)) = 4 ^ (3 ^ s) * 4 ^ (3 ^ s) * 4 ^ (3 ^ s) := by
    rw [Nat.pow_succ 3 s, Nat.pow_mul]
    rw [show 3 = 1 + 1 + 1 from by decide, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have hkey := my22_c_identity s hs
  unfold my22F
  rw [hAB]
  simp only [Nat.mul_add]
  rw [show 4 ^ (3 ^ s) * (4 ^ (3 ^ s) * c s) = 4 ^ (3 ^ s) * 4 ^ (3 ^ s) * c s from by ac_rfl]
  rw [show 4 ^ (3 ^ s) * (4 ^ (3 ^ s) * (4 ^ (3 ^ s) * (3 * Y))) = 3 * (4 ^ (3 ^ s) * 4 ^ (3 ^ s) * 4 ^ (3 ^ s) * Y) from by
    ac_rfl]
  have hkey' : 3 * c (s + 1) = c s + (4 ^ (3 ^ s) * c s + 4 ^ (3 ^ s) * 4 ^ (3 ^ s) * c s) := by
    rw [hkey]
    simp only [Nat.mul_add, Nat.mul_one]
    ac_rfl
  rw [hkey']
  omega

#print axioms my22_bridge_objects
#print axioms my22_wide_vocabulary
#print axioms my22_classify_create_iff
#print axioms my22_classify_destroy_iff
#print axioms my22_classify_survive_iff
#print axioms my22_classify_neither_iff
#print axioms my22_classify_left_iff
#print axioms my22_classify_right_iff
#print axioms my22_compose_classify
#print axioms my22_carry2_lt_two
#print axioms my22_carry2_zero
#print axioms my22_digit_lt_three
#print axioms my22_event_of_mass_classify
#print axioms my22_event_of_mass4_classify
#print axioms my22_x4_active_iff_mass
#print axioms my22_event2_eq_classify
#print axioms my22_event4_eq_classify
#print axioms my22_micro_bridge_table
#print axioms my22_phase_one_origin
#print axioms my22_phase_two_null_gate
#print axioms my22_gst_plus_gate
#print axioms my22_mass_bridge
#print axioms my22_compose_cells
#print axioms my22_reachable_pairs
#print axioms my22_phase_one_carry
#print axioms my22_phase_two_carry
#print axioms my22_phase_one_cell
#print axioms my22_phase_two_cell
#print axioms my22_composition
#print axioms my22_composition_cell
#print axioms my22_x4_two_iff_phase_two_two
#print axioms my22_x4_active_iff_phases
#print axioms my22_x4_active_cells_iff_phases
#print axioms my22_x4_two_iff_phase_two_two_row
#print axioms my22_digit_two_transfer
#print axioms my22_carry2_zero_or_two_below
#print axioms my22_digit_two_transfer_abs
#print axioms my22_carry2_quiet_band
#print axioms my22_quiet_band_digit_two_iff
#print axioms my22_event2_quiet_band
#print axioms my22_phase_two_carry_quiet
#print axioms my22_phase_two_carry_is_previous_digit
#print axioms my22_quiet_prefix_micro_table
#print axioms my22_quiet_prefix_create_iff
#print axioms my22_composition_power
#print axioms my22_digit_two_transfer_power
#print axioms my22_mass_coordinate
#print axioms my22_event2_pure_power
#print axioms my22_origin_trit_digit
#print axioms my22_nav_trit_zero
#print axioms my22_seeded_event_eq_classify
#print axioms my22_origin_trit_event
#print axioms my22_origin_trit_event_physical
#print axioms my22_nav_trit_one
#print axioms my22_nav_recurrence
#print axioms my22_square
#print axioms my22_c_identity
#print axioms my22_renormalization
