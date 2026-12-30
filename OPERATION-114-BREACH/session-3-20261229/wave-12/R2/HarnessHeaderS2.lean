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
