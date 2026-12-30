-- Operation 114, seat PX (alien synthesis): THE QUIET-BAND MASTER LAW — one chain through the
-- kernel-checked modules PF → S4 → S1 → PB → S2 → S3 → S6 → PE.  Repository mathematics only: the
-- monolith ErdosTernary2.lean and the gst-new law modules imported below.  Every theorem is a
-- composition of the modules' theorems (names in the doc comments); tactics: exact, rw, refine,
-- constructor, intro, rcases/obtain, cases, omega, decide on closed numerals, rfl.
-- No sorry / admit / axiom / native_decide / set_option.
import ErdosTernary2
import S1NavigationParadox
import S2MirrorLaw
import S3ResidueNavigationLaw
import S4OdometerCutLaw
import S6GhostRayLockLaw
import PBDivisionBTransformationLaw
import PEDivisionEWorldtraceLaw
import PFDivisionFCarryGeometryLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTGraphV2CoupledUFlux (gstUJumpExact)

/-! ## 0. Vocabulary bridges (definitional: the repository's copies of the digit and carry coincide) -/

/-- `gstDigit` (ErdosTernary2.lean L4769) and `gstDigitS` (L8993) are the same function. -/
theorem op114_px_gstDigit_eq_gstDigitS (R p : Nat) : gstDigit R p = gstDigitS R p := rfl

/-- `gstCarry` (L4766) and `gstCarryS` (L8991) are the same function. -/
theorem op114_px_gstCarry_eq_gstCarryS (R p : Nat) : gstCarry R p = gstCarryS R p := rfl

/-- The output digit read on a cell in root names (L4874). -/
theorem op114_px_output_digit (C d : Nat) : gstOutputDigit C d = (C + 4 * d) % 3 := rfl

/-- The cell mass read on a cell in root names (L13005). -/
theorem op114_px_cell_mass (C d : Nat) : gstCellMassV2S C d = C + 4 * d := rfl

/-- Every Ω event is one of the four constructors. -/
theorem op114_px_event_cases (e : GSTOmegaEvent) :
    e = GSTOmegaEvent.create ∨ e = GSTOmegaEvent.destroy ∨ e = GSTOmegaEvent.survive ∨
      e = GSTOmegaEvent.neither := by
  cases e with
  | create => exact Or.inl rfl
  | destroy => exact Or.inr (Or.inl rfl)
  | survive => exact Or.inr (Or.inr (Or.inl rfl))
  | neither => exact Or.inr (Or.inr (Or.inr rfl))

/-! ## 1. STAGE PF — the quiet band and its event classes -/

/-- **STAGE PF (a) — no SURVIVE, no DESTROY in a quiet row.**  Both classes need a digit two at the row
(the raw classifications L8044 and S2 `gst_omega_event_destroy_iff_raw`), which the quietness forbids. -/
theorem op114_px_quiet_row_no_two_event (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) (p : Nat) (hp : p ≤ P) :
    pbRowEvent R p ≠ GSTOmegaEvent.survive ∧ pbRowEvent R p ≠ GSTOmegaEvent.destroy := by
  have hd2 := hQ p hp
  have hsurv : gstOmegaEventOfState (pbCell R R p) = GSTOmegaEvent.survive ↔
      ((pbCell R R p).parentDigit = 2 ∧ gstOmegaParentOutputDigit (pbCell R R p) = 2) :=
    gst_omega_event_survive_iff_raw _
  have hdest := gst_omega_event_destroy_iff_raw (pbCell R R p)
  have hd : (pbCell R R p).parentDigit = digit3 R p := rfl
  rw [pbRowEvent_eq]
  constructor
  · intro h
    have hc := (hsurv.mp h).1
    rw [hd] at hc
    exact hd2 hc
  · intro h
    have hc := (hdest.mp h).1
    rw [hd] at hc
    exact hd2 hc

/-- **STAGE PF (b) × S2 — the mirror reads the quiet row.**  In the quiet band (carry `≤ 1`, digit `≤ 1`)
the mirror-moving events are exactly the cells `(1,1)` (mass 5): the other moving masses 2, 9, 10 and
both mirror-fixed masses 8, 11 lie outside the band.  S2 laws 1 and 3 (`gst_mirror_fixed_event_is_
survive_mass_cellV2S`, `gst_mirror_moving_event_iff_create_or_destroy_massV2S`) on the physical cell. -/
theorem op114_px_band_mirror (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) (p : Nat) (hp : p ≤ P) :
    (((gstOmegaEventOfState (pbCell R R p)).Active ∧
        (gstOmegaEventOfState (pbCell R R p)).mirror ≠ gstOmegaEventOfState (pbCell R R p)) ↔
      (carry4 R p = 1 ∧ digit3 R p = 1)) ∧
    ¬ ((gstOmegaEventOfState (pbCell R R p)).Active ∧
        (gstOmegaEventOfState (pbCell R R p)).mirror = gstOmegaEventOfState (pbCell R R p)) := by
  have hb := op114_pf_quiet_band R P hQ p hp
  have hC : (pbCell R R p).parentCarry < 4 := by
    rw [pbCell_parentCarry, ← op114_pf_carry4_eq_gstCarryS]
    exact op114_pf_carry4_lt_four R p
  have hD : (pbCell R R p).parentDigit < 3 := by
    rw [pbCell_parentDigit, ← op114_pf_digit3_eq_gstDigitS]
    exact op114_pf_digit3_lt_three R p
  have hout := gst_omega_parent_output_digit_eq_cell_outputV2S (pbCell R R p)
  have h3 := gst_mirror_moving_event_iff_create_or_destroy_massV2S (pbCell R R p) hC hD hout
  have h1 := gst_mirror_fixed_event_is_survive_mass_cellV2S (pbCell R R p) hC hD hout
  have hm : gstCellMassV2S (pbCell R R p).parentCarry (pbCell R R p).parentDigit
      = carry4 R p + 4 * digit3 R p := rfl
  rw [hm] at h3 h1
  constructor
  · constructor
    · intro h
      have hm' := h3.mp h
      omega
    · intro hcell
      exact h3.mpr (by omega)
  · intro h
    have hm' := h1.mp h
    omega

/-- **Mirror of a CREATE-or-NEITHER event.**  If an event `e` is CREATE exactly under a condition `c`
and NEITHER otherwise, its cardinal mirror is DESTROY exactly under `c`, NEITHER otherwise, and never
CREATE or SURVIVE (the mirror fixes SURVIVE and NEITHER and exchanges CREATE and DESTROY, L8066). -/
theorem op114_px_mirror_of_create_or_neither (e : GSTOmegaEvent) (c : Prop)
    (hc : e = GSTOmegaEvent.create ↔ c) (hn : e = GSTOmegaEvent.neither ↔ ¬ c) :
    (e.mirror = GSTOmegaEvent.destroy ↔ c) ∧ (e.mirror = GSTOmegaEvent.neither ↔ ¬ c) ∧
    e.mirror ≠ GSTOmegaEvent.create ∧ e.mirror ≠ GSTOmegaEvent.survive ∧
    (e.mirror = GSTOmegaEvent.destroy ∨ e.mirror = GSTOmegaEvent.neither) := by
  have hcm : (GSTOmegaEvent.create).mirror = GSTOmegaEvent.destroy := rfl
  have hnm : (GSTOmegaEvent.neither).mirror = GSTOmegaEvent.neither := rfl
  have hcase : c ∨ ¬ c := Classical.em c
  have he : c → e = GSTOmegaEvent.create := hc.mpr
  have hen : ¬ c → e = GSTOmegaEvent.neither := hn.mpr
  have hdestr : c → e.mirror = GSTOmegaEvent.destroy := by
    intro hcell
    rw [he hcell, hcm]
  have hneit : ¬ c → e.mirror = GSTOmegaEvent.neither := by
    intro hnc
    rw [hen hnc, hnm]
  have hnotcreate : e.mirror ≠ GSTOmegaEvent.create := by
    intro h
    rcases hcase with hcell | hnc
    · rw [hdestr hcell] at h
      exact GSTOmegaEvent.noConfusion h
    · rw [hneit hnc] at h
      exact GSTOmegaEvent.noConfusion h
  have hnotsurvive : e.mirror ≠ GSTOmegaEvent.survive := by
    intro h
    rcases hcase with hcell | hnc
    · rw [hdestr hcell] at h
      exact GSTOmegaEvent.noConfusion h
    · rw [hneit hnc] at h
      exact GSTOmegaEvent.noConfusion h
  refine ⟨⟨?_, hdestr⟩, ⟨?_, hneit⟩, hnotcreate, hnotsurvive, ?_⟩
  · intro h
    rcases hcase with hcell | hnc
    · exact hcell
    · rw [hneit hnc] at h
      exact GSTOmegaEvent.noConfusion h
  · intro h
    rcases hcase with hcell | hnc
    · rw [hdestr hcell] at h
      exact GSTOmegaEvent.noConfusion h
    · exact hnc
  · rcases hcase with hcell | hnc
    · exact Or.inl (hdestr hcell)
    · exact Or.inr (hneit hnc)

/-- **STAGE PF × S2 — the event classification of a quiet row.**  In a quiet row the physical event
(PB's `pbRowEvent`) is CREATE exactly at the cell `(1,1)` — the row and the row below both read one —
and NEITHER otherwise; the cardinal mirror turns the CREATE rows into DESTROY and fixes the others.
CREATE is detected through the mirror alone: S2 law 2 (`gst_mirror_exchanges_create_destroy`) sends
CREATE to a mirror-moving event, and only the band cell `(1,1)` can carry one. -/
theorem op114_px_quiet_row_event (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) (p : Nat) (hp : p ≤ P) :
    (pbRowEvent R p = GSTOmegaEvent.create ↔ (carry4 R p = 1 ∧ digit3 R p = 1)) ∧
    (pbRowEvent R p = GSTOmegaEvent.neither ↔ ¬ (carry4 R p = 1 ∧ digit3 R p = 1)) ∧
    ((pbRowEvent R p).mirror = GSTOmegaEvent.destroy ↔ (carry4 R p = 1 ∧ digit3 R p = 1)) ∧
    ((pbRowEvent R p).mirror = GSTOmegaEvent.neither ↔ ¬ (carry4 R p = 1 ∧ digit3 R p = 1)) ∧
    (pbRowEvent R p).mirror ≠ GSTOmegaEvent.create ∧ (pbRowEvent R p).mirror ≠ GSTOmegaEvent.survive := by
  have hF := op114_px_quiet_row_no_two_event R P hQ p hp
  have hM := op114_px_band_mirror R P hQ p hp
  have hE : pbRowEvent R p = gstOmegaEventOfState (pbCell R R p) := (pbRowEvent_eq R p).symm
  have h2 : pbRowEvent R p = GSTOmegaEvent.create → (pbRowEvent R p).mirror = GSTOmegaEvent.destroy :=
    fun h => (gst_mirror_exchanges_create_destroy (pbCell R R p)).1 (hE.symm.trans h)
  have hcreate : pbRowEvent R p = GSTOmegaEvent.create ↔ (carry4 R p = 1 ∧ digit3 R p = 1) := by
    constructor
    · intro h
      have hact : (gstOmegaEventOfState (pbCell R R p)).Active := by
        rw [← hE, h]
        exact trivial
      have hmov : (gstOmegaEventOfState (pbCell R R p)).mirror ≠ gstOmegaEventOfState (pbCell R R p) := by
        intro hm
        rw [← hE] at hm
        have hd : (pbRowEvent R p).mirror = GSTOmegaEvent.destroy := h2 h
        rw [hd, h] at hm
        exact GSTOmegaEvent.noConfusion hm
      exact hM.1.mp ⟨hact, hmov⟩
    · intro hcell
      obtain ⟨hact, _⟩ := hM.1.mpr hcell
      rcases op114_px_event_cases (pbRowEvent R p) with h | h | h | h
      · exact h
      · exact absurd h hF.2
      · exact absurd h hF.1
      · rw [← hE, h] at hact
        exact hact.elim
  have hneither : pbRowEvent R p = GSTOmegaEvent.neither ↔ ¬ (carry4 R p = 1 ∧ digit3 R p = 1) := by
    constructor
    · intro h hcell
      have hc := hcreate.mpr hcell
      rw [h] at hc
      exact GSTOmegaEvent.noConfusion hc
    · intro hnc
      rcases op114_px_event_cases (pbRowEvent R p) with h | h | h | h
      · exact absurd (hcreate.mp h) hnc
      · exact absurd h hF.2
      · exact absurd h hF.1
      · exact h
  have hm := op114_px_mirror_of_create_or_neither (pbRowEvent R p) _ hcreate hneither
  exact ⟨hcreate, hneither, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩

/-! ## 2. STAGE S4 — the cut digit of the lifted Navigation state -/

/-- **STAGE S4 — the lifted cut digits.**  For a trit `t < 3`: digit `s+4` of the lifted power
`4^(3^s · (a + 27t))` — the cut digit 3 of the lifted Navigation state `Nav(s, a + 27t)` — is the cut
digit 3 of the base state `Nav(s, a)` rotated by `t` (the exponent-trit odometer through PB's
`pb_orbit_digit`), and digit `s+3` is the cut digit 2 of the base state (`pb_lift_digit_below`,
S4's bridge `op114_s4_navigation_digit_is_power_digit`). -/
theorem op114_px_lifted_cut_digits (s a t : Nat) (ht : t < 3) :
    digit3 (4^(3^s * (a + 3^3 * t))) (s + 4) = (gstDigitS (gstNavigationConstant s a) 3 + t) % 3 ∧
    digit3 (4^(3^s * (a + 3^3 * t))) (s + 3) = gstDigitS (gstNavigationConstant s a) 2 := by
  have h1 := pb_orbit_digit s a 3 t ht
  have h2 := pb_lift_digit_below s a 3 t (s + 3) (Nat.le_refl _)
  have h3 := op114_s4_navigation_digit_is_power_digit s a 2
  refine ⟨?_, ?_⟩
  · show gstDigitS (4^(3^s * (a + 3^3 * t))) (s + 4) = (gstDigitS (gstNavigationConstant s a) 3 + t) % 3
    exact h1
  · show gstDigitS (4^(3^s * (a + 3^3 * t))) (s + 3) = gstDigitS (gstNavigationConstant s a) 2
    rw [h2]
    exact h3.symm

/-- **STAGE S4 — quietness excludes exactly one lift.**  If the lifted power is quiet through the cut
row, the rotated cut digit is not two (it is 0 or 1): of the three lifts of the base state exactly one
— the one whose rotated digit is two — is excluded by the quiet band. -/
theorem op114_px_quiet_lift_digit (s a t : Nat) (ht : t < 3)
    (hQ : ∀ q, q ≤ s + 4 → digit3 (4^(3^s * (a + 3^3 * t))) q ≠ 2) :
    (gstDigitS (gstNavigationConstant s a) 3 + t) % 3 ≠ 2 ∧
    digit3 (4^(3^s * (a + 3^3 * t))) (s + 4) ≤ 1 := by
  have h := op114_px_lifted_cut_digits s a t ht
  have hb := op114_pf_quiet_band (4^(3^s * (a + 3^3 * t))) (s + 4) hQ (s + 4) (Nat.le_refl _)
  refine ⟨?_, hb.2⟩
  rw [← h.1]
  exact hQ (s + 4) (Nat.le_refl _)

/-! ## 3. STAGE S1 × PB — the Paradox Past sees the cut row -/

/-- **STAGE S1 — the Past packet of the lifted state.**  The Paradox Past of `Nav(s, a + 27t)` at depth 4
is the perfect-power residue of the origin prefix (S1 law, through PB's `pb_lift_past_power`); the Past
at depth 3 is the Past of the base state (`pb_lift_past`); and the signed-mirror rotation's event is the
mirror of the event of the Past packet itself at the cut row (`pbRotate_event_of_past`). -/
theorem op114_px_past_packet (s a t : Nat) (hs : 1 ≤ s) (ha : a < 3^3) (ht : t < 3) :
    1 + gstParadoxPast s (gstNavigationConstant s (a + 3^3 * t)) 4 = 4^(3^s * (a + 3^3 * t)) % 3^(s + 5) ∧
    gstParadoxPast s (gstNavigationConstant s (a + 3^3 * t)) 3 = gstParadoxPast s (gstNavigationConstant s a) 3 ∧
    gstOmegaEventOfState (pbRotate s a 3 t) =
      (pbRowEvent (1 + gstParadoxPast s (gstNavigationConstant s (a + 3^3 * t)) 4) (s + 4)).mirror := by
  refine ⟨pb_lift_past_power s a 3 t hs ha ht, pb_lift_past s a 3 t hs, ?_⟩
  exact (pbRotate_event_of_past s a 3 t hs ha ht).1

/-! ## 4. STAGE PB × S2 — the event of the rotation on the quiet band -/

/-- **THE ROTATION'S EVENT ON THE QUIET BAND.**  If the lifted power `4^(3^s · (a + 27t))` is quiet
through the cut row `s+4`, the signed-mirror rotation `Π(s, a, 3, t)` is a DESTROY event exactly when
the base state's cut digit 2 is one and the rotated cut digit 3 is one — i.e. exactly when the cut row
and the row below of the lifted power both read digit one — and it is the inactive class otherwise.
CREATE and SURVIVE never occur: the quiet band has no digit two (no SURVIVE) and the mirror of a
CREATE-or-NEITHER band is DESTROY-or-NEITHER only. -/
theorem op114_px_rotation_event (s a t : Nat) (ht : t < 3)
    (hQ : ∀ q, q ≤ s + 4 → digit3 (4^(3^s * (a + 3^3 * t))) q ≠ 2) :
    (gstOmegaEventOfState (pbRotate s a 3 t) = GSTOmegaEvent.destroy ↔
        gstDigitS (gstNavigationConstant s a) 2 = 1 ∧ (gstDigitS (gstNavigationConstant s a) 3 + t) % 3 = 1) ∧
    (gstOmegaEventOfState (pbRotate s a 3 t) = GSTOmegaEvent.neither ↔
        ¬ (gstDigitS (gstNavigationConstant s a) 2 = 1 ∧ (gstDigitS (gstNavigationConstant s a) 3 + t) % 3 = 1)) ∧
    gstOmegaEventOfState (pbRotate s a 3 t) ≠ GSTOmegaEvent.create ∧
    gstOmegaEventOfState (pbRotate s a 3 t) ≠ GSTOmegaEvent.survive := by
  have hev : gstOmegaEventOfState (pbRotate s a 3 t) =
      (pbRowEvent (4^(3^s * (a + 3^3 * t))) (s + 4)).mirror := pbRotate_event s a 3 t
  have hrow := op114_px_quiet_row_event (4^(3^s * (a + 3^3 * t))) (s + 4) hQ (s + 4) (Nat.le_refl _)
  have hcut := op114_px_lifted_cut_digits s a t ht
  have hstep : carry4 (4^(3^s * (a + 3^3 * t))) (s + 4) = gstDigitS (gstNavigationConstant s a) 2 := by
    have h := op114_pf_quiet_carry_is_previous_digit (4^(3^s * (a + 3^3 * t))) (s + 4) hQ (s + 3) (by omega)
    rw [hcut.2] at h
    exact h
  have hcell : (carry4 (4^(3^s * (a + 3^3 * t))) (s + 4) = 1 ∧ digit3 (4^(3^s * (a + 3^3 * t))) (s + 4) = 1) ↔
      (gstDigitS (gstNavigationConstant s a) 2 = 1 ∧ (gstDigitS (gstNavigationConstant s a) 3 + t) % 3 = 1) := by
    rw [hstep, hcut.1]
  rw [hev]
  refine ⟨?_, ?_, hrow.2.2.2.2.1, hrow.2.2.2.2.2⟩
  · rw [hrow.2.2.1, hcell]
  · rw [hrow.2.2.2.1, hcell]

/-! ## 5. STAGE S3 — the origin residue classes excluded by the quiet band -/

/-- **STAGE S3 — seven origin classes are forbidden.**  If the power `4^(3^s · b)` is quiet through row
`s + 3` (cut row 2 of the Navigation state), the origin `b` avoids the seven residue classes of the
Residue Navigation Law: each of them forces digit two at position 2 of `Nav(s, b)` (S3), i.e. at row
`s + 3` of the power (S4 bridge). -/
theorem op114_px_s3_classes_forbidden (s b : Nat) (hs : 2 ≤ s)
    (hQ : ∀ q, q ≤ s + 3 → digit3 (4^(3^s * b)) q ≠ 2) :
    b % 27 ≠ 3 ∧ b % 27 ≠ 25 ∧ b % 27 ≠ 8 ∧ b % 27 ≠ 13 ∧ b % 27 ≠ 18 ∧ b % 27 ≠ 15 ∧ b % 27 ≠ 20 := by
  have h := op114_s3_residue_navigation_law s hs
  have hcon : b % 27 = 3 ∨ b % 27 = 25 ∨ b % 27 = 8 ∨ b % 27 = 13 ∨ b % 27 = 18 ∨ b % 27 = 15 ∨
      b % 27 = 20 → False := by
    intro hr
    have hd : gstDigit (gstNavigationConstant s b) 2 = 2 := by
      rcases hr with h1 | h1 | h1 | h1 | h1 | h1 | h1
      · exact (h.2.1 b h1).2.1
      · exact (h.2.2.1 b h1).2.1
      · exact (h.2.2.2.1 b h1).2.1
      · exact (h.2.2.2.2.1 b h1).2.1
      · exact (h.2.2.2.2.2.1 b h1).2.1
      · exact (h.2.2.2.2.2.2.1 b h1).2.2.2.2.1
      · exact (h.2.2.2.2.2.2.2 b h1).2.2.2.2.1
    have h2 := op114_s4_navigation_digit_is_power_digit s b 2
    have h3 : digit3 (4^(3^s * b)) (s + 3) = 2 := by
      show gstDigitS (4^(3^s * b)) (s + 2 + 1) = 2
      exact h2.symm.trans hd
    exact hQ (s + 3) (by omega) h3
  exact ⟨fun h1 => hcon (Or.inl h1), fun h1 => hcon (Or.inr (Or.inl h1)),
    fun h1 => hcon (Or.inr (Or.inr (Or.inl h1))), fun h1 => hcon (Or.inr (Or.inr (Or.inr (Or.inl h1)))),
    fun h1 => hcon (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))),
    fun h1 => hcon (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))),
    fun h1 => hcon (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))))⟩

/-! ## 6. STAGE S6 — the U-jump sign on the quiet band -/

/-- **STAGE S6 (a) — the U-jump values of the band cells.**  On a quiet prefix the cell at row `p` lies
in the four-cell band, so its exact U-jump (`gstUJumpExact`, the table `gst_u_jump_exact_table`) is one
of `10, 16, 0, 6` — never the negative values `-8, -6` of the Happy cells. -/
theorem op114_px_band_jump (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) (p : Nat) (hp : p ≤ P) :
    gstUJumpExact (carry4 R p) (digit3 R p) = 10 ∨ gstUJumpExact (carry4 R p) (digit3 R p) = 16 ∨
    gstUJumpExact (carry4 R p) (digit3 R p) = 0 ∨ gstUJumpExact (carry4 R p) (digit3 R p) = 6 := by
  have hb := op114_pf_quiet_band R P hQ p hp
  have hc : carry4 R p = 0 ∨ carry4 R p = 1 := by omega
  have hd : digit3 R p = 0 ∨ digit3 R p = 1 := by omega
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · rw [hc, hd]
    exact Or.inl GSTGraphV2CoupledUFlux.gst_u_jump_exact_table.1
  · rw [hc, hd]
    exact Or.inr (Or.inl GSTGraphV2CoupledUFlux.gst_u_jump_exact_table.2.1)
  · rw [hc, hd]
    exact Or.inr (Or.inr (Or.inl GSTGraphV2CoupledUFlux.gst_u_jump_exact_table.2.2.2.1))
  · rw [hc, hd]
    exact Or.inr (Or.inr (Or.inr GSTGraphV2CoupledUFlux.gst_u_jump_exact_table.2.2.2.2.1))

/-- **STAGE S6 (b) — the quiet band forces NONNEGATIVE U-jumps**, hence (S6's flux readings, the
contrapositives of `op114_s6_mod81_negative_jump_row4`, `op114_s6_mod27_negative_jump_row3`,
`op114_s6_mod9_negative_jump_row2`) the exponent avoids the fourteen row-four classes modulo 81, the
four row-three classes modulo 27 and the two row-two classes modulo 9.  (The link "quiet ⟹ negative
U-jump" is FALSE: negativity is the signature of the digit-two Happy cells.) -/
theorem op114_px_quiet_jumps (s a t : Nat) (hs : 3 ≤ s)
    (hQ : ∀ q, q ≤ s + 4 → digit3 (4^(3^s * (a + 3^3 * t))) q ≠ 2) :
    (∀ p, p ≤ 4 → 0 ≤ GSTGraphV2CoupledUFlux.gstUJumpExact
        (GSTGraphV2InfiniteControl.graph 1 (3^s * (a + 3^3 * t)) p).seven.carry
        (GSTGraphV2InfiniteControl.graph 1 (3^s * (a + 3^3 * t)) p).seven.digit) ∧
    ¬ GSTFourPowerDirectResidue81.RowFourClass ((3^s * (a + 3^3 * t)) % 81) ∧
    ¬ ((3^s * (a + 3^3 * t)) % 27 = 14 ∨ (3^s * (a + 3^3 * t)) % 27 = 18 ∨
      (3^s * (a + 3^3 * t)) % 27 = 19 ∨ (3^s * (a + 3^3 * t)) % 27 = 25) ∧
    (3^s * (a + 3^3 * t)) % 9 ≠ 5 ∧ (3^s * (a + 3^3 * t)) % 9 ≠ 6 := by
  have hj : ∀ p, p ≤ 4 → 0 ≤ GSTGraphV2CoupledUFlux.gstUJumpExact
      (GSTGraphV2InfiniteControl.graph 1 (3^s * (a + 3^3 * t)) p).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 (3^s * (a + 3^3 * t)) p).seven.digit := by
    intro p hp
    have hb := op114_px_band_jump (4^(3^s * (a + 3^3 * t))) (s + 4) hQ p (by omega)
    have hg := op114_s6_unit_graph_carry_digit (3^s * (a + 3^3 * t)) p
    rw [hg.1, hg.2]
    rcases hb with h | h | h | h <;> rw [h] <;> omega
  refine ⟨hj, op114_s6_nonnegative_jump_row4_excludes_mod81 _ (hj 4 (by omega)),
    op114_s6_nonnegative_jump_row3_excludes_mod27 _ (hj 3 (by omega)), ?_, ?_⟩
  · intro h
    have hneg := op114_s6_mod9_negative_jump_row2 (3^s * (a + 3^3 * t)) (Or.inl h)
    have hpos := hj 2 (by omega)
    omega
  · intro h
    have hneg := op114_s6_mod9_negative_jump_row2 (3^s * (a + 3^3 * t)) (Or.inr h)
    have hpos := hj 2 (by omega)
    omega

/-- **STAGE S6 (c) — the jump-6 cell is the CREATE cell.**  On a quiet prefix at a row `p ≥ 1` the exact
U-jump is `6` exactly at the CREATE cell `(1,1)`, i.e. exactly when the physical event of the row is
CREATE — the event the mirror sends to DESTROY. -/
theorem op114_px_band_jump_six (R P : Nat) (hQ : ∀ q, q ≤ P → digit3 R q ≠ 2) (p : Nat) (hp : p ≤ P) :
    (gstUJumpExact (carry4 R p) (digit3 R p) = 6 ↔ (carry4 R p = 1 ∧ digit3 R p = 1)) ∧
    (gstUJumpExact (carry4 R p) (digit3 R p) = 6 ↔ pbRowEvent R p = GSTOmegaEvent.create) := by
  have hb := op114_pf_quiet_band R P hQ p hp
  have hc : carry4 R p = 0 ∨ carry4 R p = 1 := by omega
  have hd : digit3 R p = 0 ∨ digit3 R p = 1 := by omega
  have hj := op114_px_band_jump R P hQ p hp
  have hfirst : gstUJumpExact (carry4 R p) (digit3 R p) = 6 ↔ (carry4 R p = 1 ∧ digit3 R p = 1) := by
    rcases hc with hc | hc <;> rcases hd with hd | hd
    · rw [hc, hd, GSTGraphV2CoupledUFlux.gst_u_jump_exact_table.1]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by omega)⟩
    · rw [hc, hd, GSTGraphV2CoupledUFlux.gst_u_jump_exact_table.2.1]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by omega)⟩
    · rw [hc, hd, GSTGraphV2CoupledUFlux.gst_u_jump_exact_table.2.2.2.1]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by omega)⟩
    · rw [hc, hd, GSTGraphV2CoupledUFlux.gst_u_jump_exact_table.2.2.2.2.1]
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  exact ⟨hfirst, hfirst.trans (op114_px_quiet_row_event R P hQ p hp).1.symm⟩

/-! ## 7. STAGE PE — the Worldtrace witness precision on the quiet band -/

/-- **STAGE PE — witness precision reads the quiet rows.**  For `s ≥ 3` and a power `4^(3^s · b)` quiet
through row `s + 4`: the Worldtrace witness `W_s(b)` carries the precision `3^(s+5)` exactly when rows
`s + 3` and `s + 4` of the power both read digit one, and `3^(s+4)` exactly when row `s + 3` reads one
(PE's `op114_pe_worldtrace_witness_law` at trunk `T = 0`, depths 2 and 1). -/
theorem op114_px_witness_precision (s b : Nat) (hs : 3 ≤ s)
    (hQ : ∀ q, q ≤ s + 4 → digit3 (4^(3^s * b)) q ≠ 2) :
    ((3 : Int)^(s+5) ∣ GSTWorldtraceMahler.worldtraceWitness b s ↔
        digit3 (4^(3^s * b)) (s + 3) = 1 ∧ digit3 (4^(3^s * b)) (s + 4) = 1) ∧
    ((3 : Int)^(s+4) ∣ GSTWorldtraceMahler.worldtraceWitness b s ↔ digit3 (4^(3^s * b)) (s + 3) = 1) := by
  have hT : (4 : Nat)^0 < 3^(s+1) := by
    rw [Nat.pow_zero]
    exact Nat.lt_of_lt_of_le (by decide : (1:Nat) < 3^1) (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 := op114_pe_worldtrace_witness_law 0 b s 2 (by omega) (by omega) hT
  have h1 := op114_pe_worldtrace_witness_law 0 b s 1 (by omega) (by omega) hT
  rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at h2 h1
  constructor
  · constructor
    · intro hd
      exact ⟨(h2.mp hd) 0 (by omega), (h2.mp hd) 1 (by omega)⟩
    · intro hdl
      refine h2.mpr ?_
      intro i hi
      have hcase : i = 0 ∨ i = 1 := by omega
      rcases hcase with rfl | rfl
      · exact hdl.1
      · exact hdl.2
  · constructor
    · intro hd
      exact (h1.mp hd) 0 (by omega)
    · intro hd
      refine h1.mpr ?_
      intro i hi
      have hcase : i = 0 := by omega
      rw [hcase]
      exact hd

/-! ## 8. THE ALIEN MASTER LAW -/

/-- **THE QUIET-BAND MASTER LAW.**  Let `s ≥ 3`, let `a < 27` be the 3-trit prefix of an origin and
`t < 3` the trit lifted at cut 3; put `n = a + 27t`.  If the lifted power `4^(3^s · n)` is quiet through
its cut row `s + 4` (no ternary digit two in rows `0 … s+4`), then:

1. (PF) every cell of the power in rows `0 … s+4` lies in the four-cell quiet band, and the carry of
   each row is the digit of the row below;
2. (S4) the cut digit 3 of the lifted Navigation state `Nav(s, n)` is the cut digit 3 of the base state
   `Nav(s, a)` rotated by `t`, it is not two, and digit `s+3` is the cut digit 2 of the base state;
3. (S1, PB) the Past packet `1 + Past₄` of the lifted state is the residue of the power modulo
   `3^(s+5)`, the Past at depth 3 is that of the base state, and the rotation's event is the mirror of
   the event of the Past packet at the cut row (the Future plays no role);
4. (PB, S2) the signed-mirror rotation `Π(s, a, 3, t)` is DESTROY exactly when the base cut digit 2 is
   one and the rotated cut digit 3 is one, NEITHER otherwise, and never CREATE or SURVIVE;
5. (PE) the Worldtrace witness `W_s(n)` carries the precision `3^(s+5)` exactly in the DESTROY case —
   the witness precision of the lifted origin IS the mirror event of the rotation — and `3^(s+4)`
   exactly when row `s+3` reads one;
6. (S3) the origin class `n % 27` avoids the seven classes 3, 8, 13, 15, 18, 20, 25;
7. (S6) the exact U-jumps of the unit sheet of `4^(3^s · n)` at rows 2, 3, 4 are nonnegative (the quiet
   band forbids the negative Happy jumps), so the exponent avoids the two row-two classes modulo 9,
   the four row-three classes modulo 27 and the fourteen row-four classes modulo 81. -/
theorem op114_px_alien_master_law (s a t : Nat) (hs : 3 ≤ s) (ha : a < 3^3) (ht : t < 3)
    (hQ : ∀ q, q ≤ s + 4 → digit3 (4^(3^s * (a + 3^3 * t))) q ≠ 2) :
    (∀ p, p ≤ s + 4 → (carry4 (4^(3^s * (a + 3^3 * t))) p = 0 ∨ carry4 (4^(3^s * (a + 3^3 * t))) p = 1) ∧
      (digit3 (4^(3^s * (a + 3^3 * t))) p = 0 ∨ digit3 (4^(3^s * (a + 3^3 * t))) p = 1)) ∧
    (∀ p, p < s + 4 → carry4 (4^(3^s * (a + 3^3 * t))) (p+1) = digit3 (4^(3^s * (a + 3^3 * t))) p) ∧
    digit3 (4^(3^s * (a + 3^3 * t))) (s + 4) = (gstDigitS (gstNavigationConstant s a) 3 + t) % 3 ∧
    (gstDigitS (gstNavigationConstant s a) 3 + t) % 3 ≠ 2 ∧
    digit3 (4^(3^s * (a + 3^3 * t))) (s + 3) = gstDigitS (gstNavigationConstant s a) 2 ∧
    1 + gstParadoxPast s (gstNavigationConstant s (a + 3^3 * t)) 4 = 4^(3^s * (a + 3^3 * t)) % 3^(s + 5) ∧
    gstParadoxPast s (gstNavigationConstant s (a + 3^3 * t)) 3 = gstParadoxPast s (gstNavigationConstant s a) 3 ∧
    gstOmegaEventOfState (pbRotate s a 3 t) =
      (pbRowEvent (1 + gstParadoxPast s (gstNavigationConstant s (a + 3^3 * t)) 4) (s + 4)).mirror ∧
    (gstOmegaEventOfState (pbRotate s a 3 t) = GSTOmegaEvent.destroy ↔
        gstDigitS (gstNavigationConstant s a) 2 = 1 ∧ (gstDigitS (gstNavigationConstant s a) 3 + t) % 3 = 1) ∧
    (gstOmegaEventOfState (pbRotate s a 3 t) = GSTOmegaEvent.neither ↔
        ¬ (gstDigitS (gstNavigationConstant s a) 2 = 1 ∧ (gstDigitS (gstNavigationConstant s a) 3 + t) % 3 = 1)) ∧
    gstOmegaEventOfState (pbRotate s a 3 t) ≠ GSTOmegaEvent.create ∧
    gstOmegaEventOfState (pbRotate s a 3 t) ≠ GSTOmegaEvent.survive ∧
    ((3 : Int)^(s+5) ∣ GSTWorldtraceMahler.worldtraceWitness (a + 3^3 * t) s ↔
        gstOmegaEventOfState (pbRotate s a 3 t) = GSTOmegaEvent.destroy) ∧
    ((3 : Int)^(s+5) ∣ GSTWorldtraceMahler.worldtraceWitness (a + 3^3 * t) s ↔
        digit3 (4^(3^s * (a + 3^3 * t))) (s + 3) = 1 ∧ digit3 (4^(3^s * (a + 3^3 * t))) (s + 4) = 1) ∧
    ((3 : Int)^(s+4) ∣ GSTWorldtraceMahler.worldtraceWitness (a + 3^3 * t) s ↔
        digit3 (4^(3^s * (a + 3^3 * t))) (s + 3) = 1) ∧
    ((a + 3^3 * t) % 27 ≠ 3 ∧ (a + 3^3 * t) % 27 ≠ 25 ∧ (a + 3^3 * t) % 27 ≠ 8 ∧ (a + 3^3 * t) % 27 ≠ 13 ∧
      (a + 3^3 * t) % 27 ≠ 18 ∧ (a + 3^3 * t) % 27 ≠ 15 ∧ (a + 3^3 * t) % 27 ≠ 20) ∧
    (∀ p, p ≤ 4 → 0 ≤ gstUJumpExact
        (GSTGraphV2InfiniteControl.graph 1 (3^s * (a + 3^3 * t)) p).seven.carry
        (GSTGraphV2InfiniteControl.graph 1 (3^s * (a + 3^3 * t)) p).seven.digit) ∧
    ¬ GSTFourPowerDirectResidue81.RowFourClass ((3^s * (a + 3^3 * t)) % 81) ∧
    ¬ ((3^s * (a + 3^3 * t)) % 27 = 14 ∨ (3^s * (a + 3^3 * t)) % 27 = 18 ∨
      (3^s * (a + 3^3 * t)) % 27 = 19 ∨ (3^s * (a + 3^3 * t)) % 27 = 25) ∧
    (3^s * (a + 3^3 * t)) % 9 ≠ 5 ∧ (3^s * (a + 3^3 * t)) % 9 ≠ 6 := by
  have hband := op114_pf_power_quiet_band (3^s * (a + 3^3 * t)) (s + 4) hQ
  have hcut := op114_px_lifted_cut_digits s a t ht
  have hlift := op114_px_quiet_lift_digit s a t ht hQ
  have hpast := op114_px_past_packet s a t (by omega) ha ht
  have hrot := op114_px_rotation_event s a t ht hQ
  have hw := op114_px_witness_precision s (a + 3^3 * t) hs hQ
  have hlink : ((3 : Int)^(s+5) ∣ GSTWorldtraceMahler.worldtraceWitness (a + 3^3 * t) s ↔
      gstDigitS (gstNavigationConstant s a) 2 = 1 ∧ (gstDigitS (gstNavigationConstant s a) 3 + t) % 3 = 1) := by
    constructor
    · intro hd
      obtain ⟨h3, h4⟩ := hw.1.mp hd
      rw [hcut.2] at h3
      rw [hcut.1] at h4
      exact ⟨h3, h4⟩
    · intro ⟨h3, h4⟩
      refine hw.1.mpr ⟨?_, ?_⟩
      · rw [hcut.2]
        exact h3
      · rw [hcut.1]
        exact h4
  have hs3 := op114_px_s3_classes_forbidden s (a + 3^3 * t) (by omega) (fun q hq => hQ q (by omega))
  have hjump := op114_px_quiet_jumps s a t hs hQ
  exact ⟨hband.1, hband.2, hcut.1, hlift.1, hcut.2, hpast.1, hpast.2.1, hpast.2.2,
    hrot.1, hrot.2.1, hrot.2.2.1, hrot.2.2.2, hlink.trans hrot.1.symm, hw.1, hw.2, hs3,
    hjump.1, hjump.2.1, hjump.2.2.1, hjump.2.2.2.1, hjump.2.2.2.2⟩

/-- **THE MASTER LAW IN THE PLAIN FORM** (`t = 0`, origin `b < 27`): the witness precision of the origin is
the mirror event of the rotation of its own cut row. -/
theorem op114_px_alien_master_law_plain (s b : Nat) (hs : 3 ≤ s) (hb : b < 3^3)
    (hQ : ∀ q, q ≤ s + 4 → digit3 (4^(3^s * b)) q ≠ 2) :
    ((3 : Int)^(s+5) ∣ GSTWorldtraceMahler.worldtraceWitness b s ↔
        gstOmegaEventOfState (pbRotate s b 3 0) = GSTOmegaEvent.destroy) ∧
    (gstOmegaEventOfState (pbRotate s b 3 0) = GSTOmegaEvent.destroy ↔
        gstDigitS (gstNavigationConstant s b) 2 = 1 ∧ gstDigitS (gstNavigationConstant s b) 3 = 1) := by
  have hQ' : ∀ q, q ≤ s + 4 → digit3 (4^(3^s * (b + 3^3 * 0))) q ≠ 2 := fun q hq => hQ q hq
  obtain ⟨_, _, _, _, _, _, _, _, hd, _, _, _, hp, _, _, _, _, _, _, _, _⟩ :=
    op114_px_alien_master_law s b 0 hs hb (by omega) hQ'
  have hd3 : gstDigitS (gstNavigationConstant s b) 3 < 3 := gst_digitS_lt_three_allS _ _
  refine ⟨hp, ?_⟩
  constructor
  · intro hdes
    obtain ⟨h2, h3⟩ := hd.mp hdes
    exact ⟨h2, by omega⟩
  · intro ⟨h2, h3⟩
    exact hd.mpr ⟨h2, by omega⟩

/-! ## 9. Corollaries: the jump-6 cell is the DESTROY event; the three lifts -/

/-- **THE U-JUMP `6` IS THE DESTROY EVENT OF THE ROTATION.**  On the quiet band the exact U-jump of the unit
sheet at the cut row is `6` exactly when the signed-mirror rotation is DESTROY — the S6 observable
(the jump value) and the PB/S2 observable (the mirror event) coincide on the band. -/
theorem op114_px_jump_six_iff_destroy (s a t : Nat) (hs : 3 ≤ s) (ha : a < 3^3) (ht : t < 3)
    (hQ : ∀ q, q ≤ s + 4 → digit3 (4^(3^s * (a + 3^3 * t))) q ≠ 2) :
    gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 (3^s * (a + 3^3 * t)) (s + 4)).seven.carry
        (GSTGraphV2InfiniteControl.graph 1 (3^s * (a + 3^3 * t)) (s + 4)).seven.digit = 6 ↔
      gstOmegaEventOfState (pbRotate s a 3 t) = GSTOmegaEvent.destroy := by
  have hg := op114_s6_unit_graph_carry_digit (3^s * (a + 3^3 * t)) (s + 4)
  rw [hg.1, hg.2]
  have hsix := op114_px_band_jump_six (4^(3^s * (a + 3^3 * t))) (s + 4) hQ (s + 4) (Nat.le_refl _)
  have hev : gstOmegaEventOfState (pbRotate s a 3 t) =
      (pbRowEvent (4^(3^s * (a + 3^3 * t))) (s + 4)).mirror := pbRotate_event s a 3 t
  rw [hev, (op114_px_quiet_row_event (4^(3^s * (a + 3^3 * t))) (s + 4) hQ (s + 4) (Nat.le_refl _)).2.2.1]
  exact hsix.1

/-- **THE THREE LIFTS OF A QUIET CUT.**  If the base power `4^(3^s · a)` is quiet through the cut row
`s + 4`, its cut digit `d` is 0 or 1, and among the three lifts `a + 27t'` (`t' < 3`) exactly one — the
one with `t' = (2 − d) mod 3` — exposes a digit two at the cut row; the other two lifts keep the cut
digit below two.  (The quiet tree is binary at every quiet cut.) -/
theorem op114_px_three_lifts (s a : Nat)
    (hQ : ∀ q, q ≤ s + 4 → digit3 (4^(3^s * a)) q ≠ 2) :
    ∀ t' : Nat, t' < 3 →
      (digit3 (4^(3^s * (a + 3^3 * t'))) (s + 4) = 2 ↔ t' = (2 + 3 - gstDigitS (gstNavigationConstant s a) 3) % 3) := by
  have hb := op114_pf_quiet_band (4^(3^s * a)) (s + 4) hQ (s + 4) (Nat.le_refl _)
  have hcut := op114_s4_navigation_digit_is_power_digit s a 3
  have hd : gstDigitS (gstNavigationConstant s a) 3 ≤ 1 := by
    rw [hcut]
    exact hb.2
  intro t' ht'
  have h := op114_px_lifted_cut_digits s a t' ht'
  rw [h.1]
  omega

-- axiom blocks of every theorem of this file
#print axioms op114_px_gstDigit_eq_gstDigitS
#print axioms op114_px_gstCarry_eq_gstCarryS
#print axioms op114_px_output_digit
#print axioms op114_px_cell_mass
#print axioms op114_px_event_cases
#print axioms op114_px_quiet_row_no_two_event
#print axioms op114_px_band_mirror
#print axioms op114_px_mirror_of_create_or_neither
#print axioms op114_px_quiet_row_event
#print axioms op114_px_lifted_cut_digits
#print axioms op114_px_quiet_lift_digit
#print axioms op114_px_past_packet
#print axioms op114_px_rotation_event
#print axioms op114_px_s3_classes_forbidden
#print axioms op114_px_band_jump
#print axioms op114_px_quiet_jumps
#print axioms op114_px_band_jump_six
#print axioms op114_px_witness_precision
#print axioms op114_px_alien_master_law
#print axioms op114_px_alien_master_law_plain
#print axioms op114_px_jump_six_iff_destroy
#print axioms op114_px_three_lifts
