import ErdosTernary2

/-!
Operation 114, seat S2: the mirror law (cardinal mirror x SURVIVE / CREATE / DESTROY).
Every step uses only repository declarations (line numbers of ErdosTernary2.lean in comments)
plus Lean core (`if_pos`, `if_neg`, `Decidable.byCases`, `Nat.mod_lt`, `Iff`, `Or`, `And`).
No Mathlib tactic, no `simp` without `only`, no `decide`, no `sorry`.
-/

/-- Classification of CREATE straight from the definition `gstOmegaEventOfState` (L8034):
the `d ≠ 2` branch with output digit 2. (The repository only states the SURVIVE twin, L8044.) -/
theorem gst_omega_event_create_iff_raw (w : GSTOmegaState) :
    gstOmegaEventOfState w = GSTOmegaEvent.create ↔
      (w.parentDigit ≠ 2 ∧ gstOmegaParentOutputDigit w = 2) := by
  apply Iff.intro
  · intro h
    have h' : (if w.parentDigit = 2 then
                 (if gstOmegaParentOutputDigit w = 2 then GSTOmegaEvent.survive else GSTOmegaEvent.destroy)
               else (if gstOmegaParentOutputDigit w = 2 then GSTOmegaEvent.create else GSTOmegaEvent.neither)) =
               GSTOmegaEvent.create := h
    have hd : w.parentDigit ≠ 2 := by
      intro hd2
      rw [if_pos hd2] at h'
      exact Decidable.byCases (p := gstOmegaParentOutputDigit w = 2)
        (fun he => by rw [if_pos he] at h'; exact GSTOmegaEvent.noConfusion h')
        (fun he => by rw [if_neg he] at h'; exact GSTOmegaEvent.noConfusion h')
    apply And.intro hd
    exact Decidable.byCases (p := gstOmegaParentOutputDigit w = 2)
      (fun he => he)
      (fun he => by rw [if_neg hd, if_neg he] at h'; exact GSTOmegaEvent.noConfusion h')
  · intro h
    have hd : w.parentDigit ≠ 2 := h.1
    have he : gstOmegaParentOutputDigit w = 2 := h.2
    show (if w.parentDigit = 2 then
            (if gstOmegaParentOutputDigit w = 2 then GSTOmegaEvent.survive else GSTOmegaEvent.destroy)
          else (if gstOmegaParentOutputDigit w = 2 then GSTOmegaEvent.create else GSTOmegaEvent.neither)) =
          GSTOmegaEvent.create
    rw [if_neg hd, if_pos he]

/-- Classification of DESTROY straight from the definition `gstOmegaEventOfState` (L8034):
the `d = 2` branch with output digit different from 2. -/
theorem gst_omega_event_destroy_iff_raw (w : GSTOmegaState) :
    gstOmegaEventOfState w = GSTOmegaEvent.destroy ↔
      (w.parentDigit = 2 ∧ gstOmegaParentOutputDigit w ≠ 2) := by
  apply Iff.intro
  · intro h
    have h' : (if w.parentDigit = 2 then
                 (if gstOmegaParentOutputDigit w = 2 then GSTOmegaEvent.survive else GSTOmegaEvent.destroy)
               else (if gstOmegaParentOutputDigit w = 2 then GSTOmegaEvent.create else GSTOmegaEvent.neither)) =
               GSTOmegaEvent.destroy := h
    have hd : w.parentDigit = 2 := by
      intro hn
      rw [if_neg hn] at h'
      exact Decidable.byCases (p := gstOmegaParentOutputDigit w = 2)
        (fun he => by rw [if_pos he] at h'; exact GSTOmegaEvent.noConfusion h')
        (fun he => by rw [if_neg he] at h'; exact GSTOmegaEvent.noConfusion h')
    apply And.intro hd
    intro he
    rw [if_pos hd, if_pos he] at h'
    exact GSTOmegaEvent.noConfusion h'
  · intro h
    have hd : w.parentDigit = 2 := h.1
    have he : gstOmegaParentOutputDigit w ≠ 2 := h.2
    show (if w.parentDigit = 2 then
            (if gstOmegaParentOutputDigit w = 2 then GSTOmegaEvent.survive else GSTOmegaEvent.destroy)
          else (if gstOmegaParentOutputDigit w = 2 then GSTOmegaEvent.create else GSTOmegaEvent.neither)) =
          GSTOmegaEvent.destroy
    rw [if_pos hd, if_neg he]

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
    exact Or.elim h
      (fun h1 => Or.elim h1
        (fun hm => Or.inl (hc.mpr ((gst_cell_create_iff_massV2S _ _ hC hd).mpr hm)))
        (fun hm => Or.inl (hc.mpr ((gst_cell_create_iff_massV2S _ _ hC hd).mpr hm))))
      (fun h1 => Or.elim h1
        (fun hm => Or.inr (hde.mpr ((gst_cell_destroy_iff_massV2S _ _ hC hd).mpr hm)))
        (fun hm => Or.inr (hde.mpr ((gst_cell_destroy_iff_massV2S _ _ hC hd).mpr hm))))

/-- NEW LAW 4 (the NULL realization is a mirror pair).  L15090 gives the event word (5, 7) and the
U jump -8; unfolding `gstBinaryBridgeEventS` (L14278) shows the first micro-event is in the DESTROY
class (`d = 2`, output ≠ 2, the left side of L14345) and the second is in the CREATE class
(`d ≠ 2`, output = 2, the left side of L14333); by L8066 CREATE = mirror DESTROY. -/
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
  have hf : gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p) = 1 := h.2.2.1
  have h5 : gstBinaryBridgeEventS (gstMicroHighBitS (gstCarryS R p)) (gstDigitS R p) = 5 :=
    h.2.2.2.1
  have h7 : gstBinaryBridgeEventS (gstMicroLowBitS (gstCarryS R p))
      (gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p)) = 7 := h.2.2.2.2.1
  have hu : gstHandwrittenUJumpS (gstCarryS R p) (gstDigitS R p) = -8 := h.2.2.2.2.2
  apply And.intro
  · apply And.intro hd2
    have ho : gstBinaryBridgeOutputS (gstMicroHighBitS (gstCarryS R p)) (gstDigitS R p) < 3 :=
      Nat.mod_lt _ (Nat.succ_pos 2)
    simp only [gstBinaryBridgeEventS] at h5
    omega
  · apply And.intro
    · rw [hf]
      omega
    · have ho : gstBinaryBridgeOutputS (gstMicroLowBitS (gstCarryS R p))
          (gstFirstMicroOutputS (gstCarryS R p) (gstDigitS R p)) < 3 :=
        Nat.mod_lt _ (Nat.succ_pos 2)
      simp only [gstBinaryBridgeEventS] at h7
      omega
    · exact hu

#print axioms gst_omega_event_create_iff_raw
#print axioms gst_omega_event_destroy_iff_raw
#print axioms gst_mirror_fixed_event_is_survive_mass_cellV2S
#print axioms gst_mirror_exchanges_create_destroy
#print axioms gst_mirror_moving_event_iff_create_or_destroy_massV2S
#print axioms gst_null_realization_is_mirror_pairS
