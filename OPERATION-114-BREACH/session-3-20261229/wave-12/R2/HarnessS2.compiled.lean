-- Operation 114 / wave 12 / seat R2: LOCAL CORE-ONLY HARNESS for the repair of gst-new/S2MirrorLaw.lean.
-- NOT a deliverable and NOT part of the law file. Purpose: the sandbox has Lean 4.33.0-rc2 core but no
-- Mathlib, so the monolith (which needs `norm_num`, `rcases`, `ring`) cannot be imported here.
-- Every definition below is copied VERBATIM from erdos-clone/ErdosTernary2.lean (line number at the end
-- of the line). Repository theorems are re-proved with core tactics (`rfl` + `omega`, `simp`) so that the
-- `#print axioms` output of the file under test stays meaningful, with ONE exception:
-- `gst_happy_big2_two_digit_not_clear_is_nullS` (L15090) whose repository proof needs `norm_num`; it is
-- STUBBED WITH `sorry` HERE ONLY (statement verbatim). Any `sorryAx` printed for a theorem of the file
-- under test that uses it comes from this stub, not from the file.
-- The repaired S2MirrorLaw.lean (minus its `import` line) is appended after this header.

structure GSTOmegaState where            -- L6844 (fields verbatim)
  paradoxEnergy : Nat
  descent : Nat
  childCarry : Nat
  childDigit : Nat
  affineCarry : Nat
  parentCarry : Nat
  parentDigit : Nat
  bridgeResidue : Nat
  cascadeDepth : Nat
  deriving Repr, DecidableEq

def gstOutputDigit (C d : Nat) : Nat := (C + 4 * d) % 3            -- L4874

inductive GSTOmegaEvent                                                  -- L8023
  | create
  | destroy
  | survive
  | neither
  deriving Repr, DecidableEq

def gstOmegaParentOutputDigit (w : GSTOmegaState) : Nat :=              -- L8030
  gstOutputDigit w.parentCarry w.parentDigit

def gstOmegaEventOfState (w : GSTOmegaState) : GSTOmegaEvent :=         -- L8033
  let d := w.parentDigit
  let e := gstOmegaParentOutputDigit w
  if d = 2 then
    if e = 2 then .survive else .destroy
  else
    if e = 2 then .create else .neither

theorem gst_omega_event_survive_iff_raw (w : GSTOmegaState) :           -- L8044 (statement verbatim)
    gstOmegaEventOfState w = .survive ↔
      w.parentDigit = 2 ∧ gstOmegaParentOutputDigit w = 2 := by
  have heq : gstOmegaEventOfState w =
      (if w.parentDigit = 2 then
         (if gstOmegaParentOutputDigit w = 2 then GSTOmegaEvent.survive else GSTOmegaEvent.destroy)
       else
         (if gstOmegaParentOutputDigit w = 2 then GSTOmegaEvent.create else GSTOmegaEvent.neither)) := rfl
  rw [heq]
  constructor
  · intro h
    have hd : w.parentDigit = 2 := by
      apply Decidable.byCases (p := w.parentDigit = 2)
      · intro hp; exact hp
      · intro hn
        rw [if_neg hn] at h
        apply Decidable.byCases (p := gstOmegaParentOutputDigit w = 2)
        · intro he; rw [if_pos he] at h; exact GSTOmegaEvent.noConfusion h
        · intro he; rw [if_neg he] at h; exact GSTOmegaEvent.noConfusion h
    refine ⟨hd, ?_⟩
    apply Decidable.byCases (p := gstOmegaParentOutputDigit w = 2)
    · intro he; exact he
    · intro he
      rw [if_pos hd, if_neg he] at h
      exact GSTOmegaEvent.noConfusion h
  · intro h
    rw [if_pos h.1, if_pos h.2]

def GSTOmegaEvent.mirror : GSTOmegaEvent → GSTOmegaEvent             -- L8066
  | .create => .destroy
  | .destroy => .create
  | .survive => .survive
  | .neither => .neither

def GSTOmegaEvent.Active : GSTOmegaEvent → Prop                       -- L8072
  | .create => True
  | .destroy => True
  | .survive => True
  | .neither => False

theorem gst_omega_active_mirror_fixed_iff_survive (e : GSTOmegaEvent) :   -- L8083 (statement + proof verbatim)
    e.Active ∧ e.mirror = e ↔ e = .survive := by
  cases e <;> simp [GSTOmegaEvent.Active, GSTOmegaEvent.mirror]

theorem gst_omega_active_nonfixed_iff_create_or_destroy (e : GSTOmegaEvent) :   -- L8087 (verbatim)
    e.Active ∧ e.mirror ≠ e ↔ e = .create ∨ e = .destroy := by
  cases e <;> simp [GSTOmegaEvent.Active, GSTOmegaEvent.mirror]

def gstCellMassV2S (C d : Nat) : Nat := C + 4*d                      -- L13005
def gstCellOutputV2S (C d : Nat) : Nat := (C + 4*d) % 3              -- L13007

theorem gst_cell_survive_iff_massV2S (C d : Nat) (hC : C < 4) (hd : d < 3) :   -- L13020 (statement verbatim)
    (d = 2 ∧ gstCellOutputV2S C d = 2) ↔
      (gstCellMassV2S C d = 8 ∨ gstCellMassV2S C d = 11) := by
  have h1 : gstCellOutputV2S C d = (C + 4*d) % 3 := rfl
  have h2 : gstCellMassV2S C d = C + 4*d := rfl
  omega

theorem gst_cell_create_iff_massV2S (C d : Nat) (hC : C < 4) (hd : d < 3) :   -- L13031 (statement verbatim)
    (d ≠ 2 ∧ gstCellOutputV2S C d = 2) ↔
      (gstCellMassV2S C d = 2 ∨ gstCellMassV2S C d = 5) := by
  have h1 : gstCellOutputV2S C d = (C + 4*d) % 3 := rfl
  have h2 : gstCellMassV2S C d = C + 4*d := rfl
  omega

theorem gst_cell_destroy_iff_massV2S (C d : Nat) (hC : C < 4) (hd : d < 3) :   -- L13042 (statement verbatim)
    (d = 2 ∧ gstCellOutputV2S C d ≠ 2) ↔
      (gstCellMassV2S C d = 9 ∨ gstCellMassV2S C d = 10) := by
  have h1 : gstCellOutputV2S C d = (C + 4*d) % 3 := rfl
  have h2 : gstCellMassV2S C d = C + 4*d := rfl
  omega

def gstBinaryBridgeOutputS (a d : Nat) : Nat := (a + 2*d) % 3        -- L14266

def gstBinaryBridgeEventS (a d : Nat) : Nat :=                        -- L14278
  d + 3 * gstBinaryBridgeOutputS a d

theorem gst_binary_bridge_create_iff_event7S (a d : Nat) (ha : a < 2) (hd : d < 3) :   -- L14333 (statement verbatim)
    (d ≠ 2 ∧ gstBinaryBridgeOutputS a d = 2) ↔ gstBinaryBridgeEventS a d = 7 := by
  have h1 : gstBinaryBridgeOutputS a d = (a + 2*d) % 3 := rfl
  have h2 : gstBinaryBridgeEventS a d = d + 3 * gstBinaryBridgeOutputS a d := rfl
  omega

theorem gst_binary_bridge_destroy_iff_event5S (a d : Nat) (ha : a < 2) (hd : d < 3) :   -- L14345 (statement verbatim)
    (d = 2 ∧ gstBinaryBridgeOutputS a d ≠ 2) ↔ gstBinaryBridgeEventS a d = 5 := by
  have h1 : gstBinaryBridgeOutputS a d = (a + 2*d) % 3 := rfl
  have h2 : gstBinaryBridgeEventS a d = d + 3 * gstBinaryBridgeOutputS a d := rfl
  omega

def gstCarryS (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p             -- L8991
def gstDigitS (R p : Nat) : Nat := R / 3^p % 3                       -- L8993

def gstMicroHighBitS (C : Nat) : Nat := C / 2                        -- L14612
def gstMicroLowBitS (C : Nat) : Nat := C % 2                         -- L14613

def gstFirstMicroMassS (C d : Nat) : Nat := gstMicroHighBitS C + 2*d   -- L14616

def gstFirstMicroOutputS (C d : Nat) : Nat := gstFirstMicroMassS C d % 3   -- L14619

def gstSecondMicroMassS (C d : Nat) : Nat :=                          -- L14622
  gstMicroLowBitS C + 2*gstFirstMicroOutputS C d

def gstSecondMicroOutputS (C d : Nat) : Nat :=                        -- L14875
  gstSecondMicroMassS C d % 3

def gstPhysicalMicroPairS (R p : Nat) : Nat × Nat :=                  -- L14665
  let C := gstCarryS R p
  let d := gstDigitS R p
  (gstFirstMicroMassS C d, gstSecondMicroMassS C d)

def GSTPhysicalTwoDigitBig1ClearS (R p : Nat) : Prop :=              -- L14990
  gstDigitS R p ≠ 1 ∧
  gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p) ≠ 1 ∧
  gstSecondMicroOutputS (gstCarryS R p) (gstDigitS R p) ≠ 1

/-- Type-only stand-in for L9414 (`gstHandwrittenUJumpS (C d : Nat) : Int`); its body is never read. -/
opaque gstHandwrittenUJumpS (C d : Nat) : Int

theorem gst_happy_big2_two_digit_not_clear_is_nullS                    -- L15090: statement verbatim, STUB
    (R p : Nat)
    (hd2 : gstDigitS R p = 2)
    (hhappy : gstCarryS R p = 0 ∨ gstCarryS R p = 3)
    (hnot : ¬ GSTPhysicalTwoDigitBig1ClearS R p) :
    gstCarryS R p = 0 ∧
      gstPhysicalMicroPairS R p = (4, 2) ∧
      gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p) = 1 ∧
      gstBinaryBridgeEventS
          (gstMicroHighBitS (gstCarryS R p)) (gstDigitS R p) = 5 ∧
      gstBinaryBridgeEventS
          (gstMicroLowBitS (gstCarryS R p))
          (gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p)) = 7 ∧
      gstHandwrittenUJumpS (gstCarryS R p) (gstDigitS R p) = -8 := by
  sorry

-- ===================== FILE UNDER TEST APPENDED BELOW =====================

/-!
Operation 114, seat S2 (repair R2): the mirror law (cardinal mirror x SURVIVE / CREATE / DESTROY).
Every step uses only repository declarations (line numbers of ErdosTernary2.lean in comments)
plus Lean core (`if_pos`, `if_neg`, `Decidable.byCases`, `Iff`, `Or`, `And`, `omega`).
No Mathlib tactic, no `simp`, no tactic unfolding, no `decide`, no `sorry`.
The definition `gstOmegaEventOfState` (L8034) is read exactly once, through the equation
`gst_omega_event_of_state_eq_if` below, which holds by `rfl`; the microscopic x2 bridge is read only
through the repository laws L14345 (DESTROY = event 5) and L14333 (CREATE = event 7).
-/

/-- `gstOmegaEventOfState` (L8034) as one equation (definitional unfolding, proved by `rfl`). -/
theorem gst_omega_event_of_state_eq_if (w : GSTOmegaState) :
    gstOmegaEventOfState w =
      (if w.parentDigit = 2 then
         (if gstOmegaParentOutputDigit w = 2 then
            GSTOmegaEvent.survive else GSTOmegaEvent.destroy)
       else
         (if gstOmegaParentOutputDigit w = 2 then
            GSTOmegaEvent.create else GSTOmegaEvent.neither)) :=
  rfl

/-- Classification of CREATE straight from the definition `gstOmegaEventOfState` (L8034):
the `d ≠ 2` branch with output digit 2. (The repository only states the SURVIVE twin, L8044.) -/
theorem gst_omega_event_create_iff_raw (w : GSTOmegaState) :
    gstOmegaEventOfState w = GSTOmegaEvent.create ↔
      (w.parentDigit ≠ 2 ∧ gstOmegaParentOutputDigit w = 2) := by
  rw [gst_omega_event_of_state_eq_if]
  apply Iff.intro
  · intro h
    have hd : w.parentDigit ≠ 2 := by
      intro hd2
      rw [if_pos hd2] at h
      apply Decidable.byCases (p := gstOmegaParentOutputDigit w = 2)
      · intro he
        rw [if_pos he] at h
        exact GSTOmegaEvent.noConfusion h
      · intro he
        rw [if_neg he] at h
        exact GSTOmegaEvent.noConfusion h
    apply And.intro hd
    apply Decidable.byCases (p := gstOmegaParentOutputDigit w = 2)
    · intro he
      exact he
    · intro he
      rw [if_neg hd, if_neg he] at h
      exact GSTOmegaEvent.noConfusion h
  · intro h
    rw [if_neg h.1, if_pos h.2]

/-- Classification of DESTROY straight from the definition `gstOmegaEventOfState` (L8034):
the `d = 2` branch with output digit different from 2. -/
theorem gst_omega_event_destroy_iff_raw (w : GSTOmegaState) :
    gstOmegaEventOfState w = GSTOmegaEvent.destroy ↔
      (w.parentDigit = 2 ∧ gstOmegaParentOutputDigit w ≠ 2) := by
  rw [gst_omega_event_of_state_eq_if]
  apply Iff.intro
  · intro h
    have hd : w.parentDigit = 2 := by
      apply Decidable.byCases (p := w.parentDigit = 2)
      · intro hp
        exact hp
      · intro hn
        rw [if_neg hn] at h
        apply Decidable.byCases (p := gstOmegaParentOutputDigit w = 2)
        · intro he
          rw [if_pos he] at h
          exact GSTOmegaEvent.noConfusion h
        · intro he
          rw [if_neg he] at h
          exact GSTOmegaEvent.noConfusion h
    apply And.intro hd
    intro he
    rw [if_pos hd, if_pos he] at h
    exact GSTOmegaEvent.noConfusion h
  · intro h
    rw [if_pos h.1, if_neg h.2]

/-- The identification `hout` of LAWS 1 and 3 is not an assumption: `gstOmegaParentOutputDigit`
(L8030, through `gstOutputDigit` L4874) and `gstCellOutputV2S` (L13007) have the same body
`(C + 4*d) % 3`, so the equation holds by `rfl`. -/
theorem gst_omega_parent_output_digit_eq_cell_outputV2S (w : GSTOmegaState) :
    gstOmegaParentOutputDigit w = gstCellOutputV2S w.parentCarry w.parentDigit :=
  rfl

/-- NEW LAW 1 (mirror x SURVIVE x cell mass).  L8083 + L8044 + L13020:
an active mirror-fixed event of a state is exactly a SURVIVE state, and its cell has mass 8 or 11.
`hout` is the identification of the state's parent output digit with the V2S cell output. -/
theorem gst_mirror_fixed_event_is_survive_mass_cellV2S
    (w : GSTOmegaState)
    (hC : w.parentCarry < 4) (hd : w.parentDigit < 3)
    (hout : gstOmegaParentOutputDigit w = gstCellOutputV2S w.parentCarry w.parentDigit) :
    (gstOmegaEventOfState w).Active ∧ (gstOmegaEventOfState w).mirror = gstOmegaEventOfState w ↔
      (gstCellMassV2S w.parentCarry w.parentDigit = 8 ∨
        gstCellMassV2S w.parentCarry w.parentDigit = 11) := by
  rw [gst_omega_active_mirror_fixed_iff_survive, gst_omega_event_survive_iff_raw, hout]
  exact gst_cell_survive_iff_massV2S _ _ hC hd

/-- NEW LAW 2 (mirror exchanges CREATE and DESTROY at the level of events), from L8066. -/
theorem gst_mirror_exchanges_create_destroy (w : GSTOmegaState) :
    (gstOmegaEventOfState w = GSTOmegaEvent.create → (gstOmegaEventOfState w).mirror = GSTOmegaEvent.destroy) ∧
      (gstOmegaEventOfState w = GSTOmegaEvent.destroy → (gstOmegaEventOfState w).mirror = GSTOmegaEvent.create) :=
  ⟨fun h => Eq.trans (congrArg GSTOmegaEvent.mirror h) rfl,
   fun h => Eq.trans (congrArg GSTOmegaEvent.mirror h) rfl⟩

/-- NEW LAW 3 (mirror-moving event x cell mass).  L8087 + L13031 + L13042 (+ the two raw classifications):
an active mirror-moving event is CREATE or DESTROY, and the cell has mass 2, 5 (CREATE) or 9, 10 (DESTROY). -/
theorem gst_mirror_moving_event_iff_create_or_destroy_massV2S
    (w : GSTOmegaState)
    (hC : w.parentCarry < 4) (hd : w.parentDigit < 3)
    (hout : gstOmegaParentOutputDigit w = gstCellOutputV2S w.parentCarry w.parentDigit) :
    (gstOmegaEventOfState w).Active ∧ (gstOmegaEventOfState w).mirror ≠ gstOmegaEventOfState w ↔
      (gstCellMassV2S w.parentCarry w.parentDigit = 2 ∨ gstCellMassV2S w.parentCarry w.parentDigit = 5) ∨
      (gstCellMassV2S w.parentCarry w.parentDigit = 9 ∨ gstCellMassV2S w.parentCarry w.parentDigit = 10) := by
  have hc : gstOmegaEventOfState w = GSTOmegaEvent.create ↔
      (w.parentDigit ≠ 2 ∧ gstCellOutputV2S w.parentCarry w.parentDigit = 2) := by
    rw [gst_omega_event_create_iff_raw, hout]
  have hde : gstOmegaEventOfState w = GSTOmegaEvent.destroy ↔
      (w.parentDigit = 2 ∧ gstCellOutputV2S w.parentCarry w.parentDigit ≠ 2) := by
    rw [gst_omega_event_destroy_iff_raw, hout]
  rw [gst_omega_active_nonfixed_iff_create_or_destroy]
  apply Iff.intro
  · intro h
    exact Or.elim h
      (fun h1 => Or.inl ((gst_cell_create_iff_massV2S _ _ hC hd).mp (hc.mp h1)))
      (fun h1 => Or.inr ((gst_cell_destroy_iff_massV2S _ _ hC hd).mp (hde.mp h1)))
  · intro h
    -- a CREATE mass (2 or 5) is exactly the right-hand side of L13031, a DESTROY mass (9 or 10) of L13042
    exact Or.elim h
      (fun h1 => Or.inl (hc.mpr ((gst_cell_create_iff_massV2S _ _ hC hd).mpr h1)))
      (fun h1 => Or.inr (hde.mpr ((gst_cell_destroy_iff_massV2S _ _ hC hd).mpr h1)))

/-- NEW LAW 4 (the NULL realization is a mirror pair).  L15090 gives the event word (5, 7) and the
U jump -8. The two micro carries are binary bits (L14612, L14613) because the carry is 0, so the
repository bridge laws apply: by L14345 the first micro-event (symbol 5) is in the DESTROY class
(`d = 2`, output ≠ 2) and by L14333 the second (symbol 7) is in the CREATE class (`d ≠ 2`, output = 2);
by L8066 CREATE = mirror DESTROY. -/
theorem gst_null_realization_is_mirror_pairS
    (R p : Nat)
    (hd2 : gstDigitS R p = 2)
    (hhappy : gstCarryS R p = 0 ∨ gstCarryS R p = 3)
    (hnot : ¬ GSTPhysicalTwoDigitBig1ClearS R p) :
    (gstDigitS R p = 2 ∧
        gstBinaryBridgeOutputS (gstMicroHighBitS (gstCarryS R p)) (gstDigitS R p) ≠ 2) ∧
    (gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p) ≠ 2 ∧
        gstBinaryBridgeOutputS (gstMicroLowBitS (gstCarryS R p))
          (gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p)) = 2) ∧
    gstHandwrittenUJumpS (gstCarryS R p) (gstDigitS R p) = -8 := by
  have h := gst_happy_big2_two_digit_not_clear_is_nullS R p hd2 hhappy hnot
  have hc0 : gstCarryS R p = 0 := h.1
  have hf : gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p) = 1 := h.2.2.1
  -- the micro carries are `C / 2` and `C % 2` (L14612, L14613), read by `rfl`
  have hbh : gstMicroHighBitS (gstCarryS R p) = gstCarryS R p / 2 := rfl
  have hbl : gstMicroLowBitS (gstCarryS R p) = gstCarryS R p % 2 := rfl
  -- side conditions of the two bridge laws: binary carries and ternary digits
  have hdd : gstDigitS R p < 3 := by omega
  have hfd : gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p) < 3 := by omega
  have hbh2 : gstMicroHighBitS (gstCarryS R p) < 2 := by omega
  have hbl2 : gstMicroLowBitS (gstCarryS R p) < 2 := by omega
  -- L14345: event symbol 5 is DESTROY;  L14333: event symbol 7 is CREATE (right-to-left through the laws)
  have hdestroy :=
    (gst_binary_bridge_destroy_iff_event5S _ _ hbh2 hdd).mpr h.2.2.2.1
  have hcreate :=
    (gst_binary_bridge_create_iff_event7S _ _ hbl2 hfd).mpr h.2.2.2.2.1
  -- the goal is `(A ∧ B) ∧ ((C ∧ D) ∧ E)` with `hdestroy : A ∧ B` up to `hd2` and `hcreate : C ∧ D`
  have hA : gstDigitS R p = 2 ∧
      gstBinaryBridgeOutputS (gstMicroHighBitS (gstCarryS R p)) (gstDigitS R p) ≠ 2 :=
    ⟨hd2, hdestroy.2⟩
  have hCD : gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p) ≠ 2 ∧
      gstBinaryBridgeOutputS (gstMicroLowBitS (gstCarryS R p))
        (gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p)) = 2 := hcreate
  exact And.intro hA (And.intro hCD h.2.2.2.2.2)

#print axioms gst_omega_event_of_state_eq_if
#print axioms gst_omega_event_create_iff_raw
#print axioms gst_omega_event_destroy_iff_raw
#print axioms gst_omega_parent_output_digit_eq_cell_outputV2S
#print axioms gst_mirror_fixed_event_is_survive_mass_cellV2S
#print axioms gst_mirror_exchanges_create_destroy
#print axioms gst_mirror_moving_event_iff_create_or_destroy_massV2S
#print axioms gst_null_realization_is_mirror_pairS
