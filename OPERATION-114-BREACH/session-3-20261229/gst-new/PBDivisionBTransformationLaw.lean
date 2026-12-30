-- Operation 114, seat PB (Division B -- exotic space of ternary): THE PAST-MIRROR-ODOMETER ROTATION.
-- One new transformation of the repository's own objects (GSTOmegaState, gstCarryS/gstDigitS,
-- gstNavigationConstant, gstParadoxPast, the cardinal mirror GSTOmegaEvent.mirror) and its
-- conservation law, proved from repository theorems only:
--   S1NavigationParadox (Paradox Past of a Navigation state = perfect-power residue of the prefix),
--   S2MirrorLaw (raw CREATE/DESTROY classifications, the mirror), S4OdometerCutLaw (exponent-trit
--   odometer = Navigation cut law), GSTBladeWave (wave_mod, digit3_mod_pow, digit3_congr),
--   ErdosTernary2.lean (four_mul_digit_equation L4248, the mass laws L13020/L13031/L13042, the
--   carry/digit bounds L14671/L14678).  Tactics: rw, exact, omega, by_cases, obtain, decide on closed
--   numerals, rfl.  No sorry / admit / axiom / native_decide / set_option.  No Mathlib tactic.
import ErdosTernary2
import GSTBladeWave
import S1NavigationParadox
import S2MirrorLaw
import S4OdometerCutLaw

open GSTBladeWave

/-! ## 1. Physical cells: a row of an exact energy as a GST Ω state

The repository's event classifier `gstOmegaEventOfState` (L8034) reads only the parent cell
`(parentCarry, parentDigit)` of a `GSTOmegaState` (L6844).  The physical cell of an exact natural
energy `R` at row `p` is `(gstCarryS R p, gstDigitS R p)` (L8991, L8993) -- the same two coordinates
`gstOmega` (L6870) uses for its child cell.  `pbCell E R p` is that physical row carried by the
Paradox energy `E`. -/

/-- The physical row `p` of the exact energy `R`, carried by the Paradox energy `E`. -/
def pbCell (E R p : Nat) : GSTOmegaState where
  paradoxEnergy := E
  descent := R / 3^p
  childCarry := gstCarryS R p
  childDigit := gstDigitS R p
  affineCarry := 0
  parentCarry := gstCarryS R p
  parentDigit := gstDigitS R p
  bridgeResidue := 0
  cascadeDepth := 0

/-- The physical event class of row `p` of the exact energy `R`. -/
def pbRowEvent (R p : Nat) : GSTOmegaEvent := gstOmegaEventOfState (pbCell R R p)

theorem pbCell_parentDigit (E R p : Nat) : (pbCell E R p).parentDigit = gstDigitS R p := rfl
theorem pbCell_parentCarry (E R p : Nat) : (pbCell E R p).parentCarry = gstCarryS R p := rfl
theorem pbCell_paradoxEnergy (E R p : Nat) : (pbCell E R p).paradoxEnergy = E := rfl
theorem pbCell_output (E R p : Nat) :
    gstOmegaParentOutputDigit (pbCell E R p) = gstOutputDigit (gstCarryS R p) (gstDigitS R p) := rfl
theorem pbRowEvent_eq (R p : Nat) : pbRowEvent R p = gstOmegaEventOfState (pbCell R R p) := rfl

/-- The classifier read on a physical cell (S2's equation L14 of S2MirrorLaw.lean). -/
theorem pb_event_cell (E R p : Nat) :
    gstOmegaEventOfState (pbCell E R p) =
      (if gstDigitS R p = 2 then
         (if gstOutputDigit (gstCarryS R p) (gstDigitS R p) = 2 then
            GSTOmegaEvent.survive else GSTOmegaEvent.destroy)
       else
         (if gstOutputDigit (gstCarryS R p) (gstDigitS R p) = 2 then
            GSTOmegaEvent.create else GSTOmegaEvent.neither)) := by
  rw [gst_omega_event_of_state_eq_if]
  rfl

/-- The event of a physical row does not depend on the energy that carries it. -/
theorem pb_event_congr (E E' R p : Nat) :
    gstOmegaEventOfState (pbCell E R p) = gstOmegaEventOfState (pbCell E' R p) := by
  rw [pb_event_cell, pb_event_cell]

/-- **THE OUTPUT DIGIT IS THE ENERGY STEP.**  The output digit of the physical cell of `R` at
row `p >= 1` is the digit of the quadrupled energy `4 * R` at the same row
(`four_mul_digit_equation`, L4248): CREATE / DESTROY / SURVIVE are the classes of the energy
step `R ↦ 4 * R` at the row. -/
theorem pb_output_eq_digit_four_mul (R p : Nat) (hp : 1 ≤ p) :
    gstOutputDigit (gstCarryS R p) (gstDigitS R p) = gstDigitS (4 * R) p := by
  unfold gstOutputDigit gstCarryS gstDigitS
  rw [four_mul_digit_equation R p hp]
  have hd : R / 3^p % 3 < 3 := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
  omega

theorem pb_output_lt_three (C d : Nat) : gstOutputDigit C d < 3 :=
  Nat.mod_lt _ (by decide : 0 < 3)

/-! ## 2. The signed mirror cell: position and energy-step digit exchanged

`pbMirrorCell w` keeps every coordinate of the Ω state except the parent cell, where it
(i) puts the energy-step digit (the output digit `e`, i.e. the digit of `4R`) in the position
coordinate, (ii) puts a *signed* carry `-C mod 3` in the carry coordinate, so that the new output
digit is the old position digit.  The signed carry is not the physical carry of `4R`
(counterexample search in reports/PB.md), so this is a genuinely signed (complementary) world. -/

/-- The signed mirror of an Ω state: the parent cell is read backwards through the energy step. -/
def pbMirrorCell (w : GSTOmegaState) : GSTOmegaState where
  paradoxEnergy := w.paradoxEnergy
  descent := w.descent
  childCarry := w.childCarry
  childDigit := w.childDigit
  affineCarry := w.affineCarry
  parentCarry := (3 - w.parentCarry % 3) % 3
  parentDigit := gstOmegaParentOutputDigit w
  bridgeResidue := w.bridgeResidue
  cascadeDepth := w.cascadeDepth

theorem pbMirrorCell_parentCarry (w : GSTOmegaState) :
    (pbMirrorCell w).parentCarry = (3 - w.parentCarry % 3) % 3 := rfl
theorem pbMirrorCell_parentDigit (w : GSTOmegaState) :
    (pbMirrorCell w).parentDigit = gstOmegaParentOutputDigit w := rfl
theorem pbMirrorCell_paradoxEnergy (w : GSTOmegaState) :
    (pbMirrorCell w).paradoxEnergy = w.paradoxEnergy := rfl
theorem pbMirrorCell_output (w : GSTOmegaState) :
    gstOmegaParentOutputDigit (pbMirrorCell w)
      = gstOutputDigit ((3 - w.parentCarry % 3) % 3) (gstOmegaParentOutputDigit w) := rfl
theorem pb_output_digit_eq (w : GSTOmegaState) :
    gstOmegaParentOutputDigit w = (w.parentCarry + 4 * w.parentDigit) % 3 := rfl

/-- **MIRROR LAW OF THE SIGNED CELL.**  The event of the signed mirror of any Ω state whose parent
digit is a ternary digit is the cardinal mirror (L8066) of the event of the state:
CREATE ↔ DESTROY are exchanged, SURVIVE and the inactive class are fixed. -/
theorem pbMirrorCell_event (w : GSTOmegaState) (hd : w.parentDigit < 3) :
    gstOmegaEventOfState (pbMirrorCell w) = (gstOmegaEventOfState w).mirror := by
  rw [gst_omega_event_of_state_eq_if w, gst_omega_event_of_state_eq_if (pbMirrorCell w),
    pbMirrorCell_parentDigit, pbMirrorCell_output, pb_output_digit_eq]
  have hstar : gstOutputDigit ((3 - w.parentCarry % 3) % 3) ((w.parentCarry + 4 * w.parentDigit) % 3)
      = w.parentDigit := by
    unfold gstOutputDigit
    omega
  rw [hstar]
  by_cases hd2 : w.parentDigit = 2
  · rw [if_pos hd2]
    by_cases he2 : (w.parentCarry + 4 * w.parentDigit) % 3 = 2
    · rw [if_pos he2, if_pos he2]
    · rw [if_neg he2, if_neg he2]
  · rw [if_neg hd2]
    by_cases he2 : (w.parentCarry + 4 * w.parentDigit) % 3 = 2
    · rw [if_pos he2, if_pos he2]
    · rw [if_neg he2, if_neg he2]

/-- **CONSERVATION (numerology).**  The signed mirror preserves the Paradox energy of the state. -/
theorem pbMirrorCell_conserves_energy (w : GSTOmegaState) :
    (pbMirrorCell w).paradoxEnergy = w.paradoxEnergy := rfl

/-- **RETURN.**  Mirroring twice returns the original parent digit and the original carry modulo
3 (the signed reduction of the cell); in particular the event of the twice-mirrored state is the
original event. -/
theorem pbMirrorCell_mirror_carry (w : GSTOmegaState) :
    (pbMirrorCell (pbMirrorCell w)).parentCarry = w.parentCarry % 3 := by
  show (3 - ((3 - w.parentCarry % 3) % 3) % 3) % 3 = w.parentCarry % 3
  omega

theorem pbMirrorCell_mirror_digit (w : GSTOmegaState) :
    (pbMirrorCell (pbMirrorCell w)).parentDigit = w.parentDigit % 3 := by
  show gstOutputDigit ((3 - ((3 - w.parentCarry % 3) % 3) % 3) % 3)
      (gstOutputDigit ((3 - w.parentCarry % 3) % 3) ((w.parentCarry + 4 * w.parentDigit) % 3))
      = w.parentDigit % 3
  unfold gstOutputDigit
  omega

theorem pbMirrorCell_returns_event (w : GSTOmegaState) (hd : w.parentDigit < 3) :
    gstOmegaEventOfState (pbMirrorCell (pbMirrorCell w)) = gstOmegaEventOfState w := by
  have hd' : (pbMirrorCell w).parentDigit < 3 := by
    rw [pbMirrorCell_parentDigit, pb_output_digit_eq]
    exact Nat.mod_lt _ (by decide : 0 < 3)
  rw [pbMirrorCell_event _ hd', pbMirrorCell_event w hd]
  exact gst_omega_event_mirror_involutive (gstOmegaEventOfState w)

/-- **INVOLUTION.**  On a cell whose carry is a signed trit (`C < 3`) the mirror is an involution:
it returns the original state, not only its event. -/
theorem pbMirrorCell_involutive (w : GSTOmegaState) (hC : w.parentCarry < 3)
    (hd : w.parentDigit < 3) : pbMirrorCell (pbMirrorCell w) = w := by
  obtain ⟨E, des, cc, cd, ac, C, d, br, cs⟩ := w
  have h1 : (pbMirrorCell (pbMirrorCell ⟨E, des, cc, cd, ac, C, d, br, cs⟩)).parentCarry = C := by
    rw [pbMirrorCell_mirror_carry]
    omega
  have h2 : (pbMirrorCell (pbMirrorCell ⟨E, des, cc, cd, ac, C, d, br, cs⟩)).parentDigit = d := by
    rw [pbMirrorCell_mirror_digit]
    omega
  exact (GSTOmegaState.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨rfl, rfl, rfl, rfl, rfl, h1, h2, rfl, rfl⟩

/-- **MIRROR × CELL MASS** (S2's law 3 with L13031 / L13042).  A CREATE mass (2 or 5) is carried by
the signed mirror to a DESTROY mass (9 or 10). -/
theorem pbMirrorCell_mass_create_to_destroy (w : GSTOmegaState) (hC : w.parentCarry < 3)
    (hd : w.parentDigit < 3)
    (hm : gstCellMassV2S w.parentCarry w.parentDigit = 2 ∨
      gstCellMassV2S w.parentCarry w.parentDigit = 5) :
    gstCellMassV2S (pbMirrorCell w).parentCarry (pbMirrorCell w).parentDigit = 9 ∨
      gstCellMassV2S (pbMirrorCell w).parentCarry (pbMirrorCell w).parentDigit = 10 := by
  have hout : gstOmegaParentOutputDigit w = gstCellOutputV2S w.parentCarry w.parentDigit := rfl
  have hcreate : gstOmegaEventOfState w = GSTOmegaEvent.create := by
    rw [gst_omega_event_create_iff_raw, hout]
    exact (gst_cell_create_iff_massV2S _ _ (by omega) hd).mpr hm
  have hde : gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.destroy := by
    rw [pbMirrorCell_event w hd, hcreate]
    rfl
  have hout' : gstOmegaParentOutputDigit (pbMirrorCell w)
      = gstCellOutputV2S (pbMirrorCell w).parentCarry (pbMirrorCell w).parentDigit := rfl
  rw [gst_omega_event_destroy_iff_raw, hout'] at hde
  have hC' : (pbMirrorCell w).parentCarry < 4 := by
    rw [pbMirrorCell_parentCarry]
    exact Nat.mod_lt _ (by decide : 0 < 3)
  have hd' : (pbMirrorCell w).parentDigit < 3 := by
    rw [pbMirrorCell_parentDigit, pb_output_digit_eq]
    exact Nat.mod_lt _ (by decide : 0 < 3)
  exact (gst_cell_destroy_iff_massV2S _ _ hC' hd').mp hde

/-! ## 3. The odometer lift of a Navigation state and its conservation laws

A Navigation state at level `s` is `(s, b) ↦ gstNavigationConstant s b` (L5102); its digit at cut
`k` is the physical digit `s + k + 1` of the power `4^(3^s * b)` (S4 bridge L20).  The lift
`b ↦ a + 3^k * t` adds the exponent trit `t` at position `k`.  Conservation laws:
the residue of the power below the cut row, every physical digit below the cut row, the carry at
the cut row and the Paradox Past at depth `k` are preserved; the cut digit is exchanged
(rotated by `t`). -/

/-- **DIGIT ROTATION.**  Lifting the origin by the trit `t` at cut `k` rotates the physical digit
at row `s + k + 1` of the power by exactly `t` (the exponent-trit odometer, S4 L43). -/
theorem pb_lift_digit (s a k t : Nat) (ht : t < 3) :
    gstDigitS (4^(3^s * (a + 3^k * t))) (s + k + 1)
      = (gstDigitS (4^(3^s * a)) (s + k + 1) + t) % 3 := by
  rw [op114_s4_lift_exponentS s a k t, Nat.mul_comm (3^(s + k)) t]
  exact op114_s4_odometer_law (s + k) (3^s * a) t ht

/-- **RESIDUE CONSERVATION.**  The lift does not move the power below the cut row
(the wave congruence, GSTBladeWave.lean L223). -/
theorem pb_lift_residue (s a k t : Nat) :
    4^(3^s * (a + 3^k * t)) % 3^(s + k + 1) = 4^(3^s * a) % 3^(s + k + 1) :=
  wave_mod s k a t

/-- **CARRY CONSERVATION.**  The physical carry at the cut row is the same in all three worlds. -/
theorem pb_lift_carry (s a k t : Nat) :
    gstCarryS (4^(3^s * (a + 3^k * t))) (s + k + 1) = gstCarryS (4^(3^s * a)) (s + k + 1) := by
  unfold gstCarryS
  rw [pb_lift_residue]

/-- **LOW DIGITS CONSERVED.**  Every physical digit at or below row `s + k` is unchanged. -/
theorem pb_lift_digit_below (s a k t i : Nat) (hi : i + 1 ≤ s + k + 1) :
    gstDigitS (4^(3^s * (a + 3^k * t))) i = gstDigitS (4^(3^s * a)) i := by
  rw [← op114_s4_digit3_eq_gstDigitS (4^(3^s * (a + 3^k * t))) i,
    ← op114_s4_digit3_eq_gstDigitS (4^(3^s * a)) i]
  refine digit3_congr ?_
  have hdvd : 3^(i + 1) ∣ 3^(s + k + 1) := Nat.pow_dvd_pow 3 hi
  rw [← Nat.mod_mod_of_dvd hdvd, pb_lift_residue]

/-- **PAST CONSERVATION.**  The Paradox Past at depth `k` of the lifted Navigation state is the
Paradox Past of the original state (S1 L43: the Past is the perfect-power residue of the prefix,
and the lift does not change the `k`-prefix of the origin). -/
theorem pb_lift_past (s a k t : Nat) (hs : 1 ≤ s) :
    gstParadoxPast s (gstNavigationConstant s (a + 3^k * t)) k
      = gstParadoxPast s (gstNavigationConstant s a) k := by
  have h1 := op114_s1_paradox_past_navigation_power_residueS s (a + 3^k * t) k hs
  have h2 := op114_s1_paradox_past_navigation_power_residueS s a k hs
  rw [Nat.add_mul_mod_self_left] at h1
  omega

/-- **THE PAST ABSORBS THE ROTATED TRIT.**  For a genuine `k`-prefix origin `a < 3^k` the Paradox
Past at depth `k + 1` of the lifted state is the whole residue of the lifted power modulo
`3^(s+k+2)`: its digits at rows `≤ s + k` are those of the original Past and its top trit
(row `s + k + 1`) is the rotated digit. -/
theorem pb_lift_past_power (s a k t : Nat) (hs : 1 ≤ s) (ha : a < 3^k) (ht : t < 3) :
    1 + gstParadoxPast s (gstNavigationConstant s (a + 3^k * t)) (k + 1)
      = 4^(3^s * (a + 3^k * t)) % 3^(s + k + 2) := by
  have h := op114_s1_paradox_past_navigation_power_residueS s (a + 3^k * t) (k + 1) hs
  have hpow : 3^(k + 1) = 3 * 3^k := Nat.pow_succ 3 k
  rw [hpow] at h
  have hmod : (a + 3^k * t) % (3 * 3^k) = a + 3^k * t :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod] at h
  have hpow2 : s + 1 + (k + 1) = s + k + 2 := by omega
  rw [hpow2] at h
  exact h

/-- The event of a row depends only on the residue of the energy modulo `3^(p+1)`
(`digit3_mod_pow`, GSTBladeWave.lean L56). -/
theorem pb_event_residue (X p : Nat) : pbRowEvent (X % 3^(p + 1)) p = pbRowEvent X p := by
  rw [pbRowEvent_eq, pbRowEvent_eq, pb_event_cell, pb_event_cell]
  have hd : gstDigitS (X % 3^(p + 1)) p = gstDigitS X p := by
    rw [← op114_s4_digit3_eq_gstDigitS (X % 3^(p + 1)) p, ← op114_s4_digit3_eq_gstDigitS X p,
      digit3_mod_pow, digit3_mod_pow, Nat.mod_mod]
  have hc : gstCarryS (X % 3^(p + 1)) p = gstCarryS X p := by
    unfold gstCarryS
    have hdvd : 3^p ∣ 3^(p + 1) := ⟨3, by rw [Nat.pow_succ]⟩
    rw [Nat.mod_mod_of_dvd hdvd]
  rw [hd, hc]

/-- **THE PAST SEES THE EVENT.**  The event class of the cut row of the lifted power is the event
of the Paradox Past of the lifted Navigation state at depth `k + 1`: it is a function of the Past
alone (the Future plays no role). -/
theorem pb_event_of_past (s a k t : Nat) (hs : 1 ≤ s) (ha : a < 3^k) (ht : t < 3) :
    pbRowEvent (1 + gstParadoxPast s (gstNavigationConstant s (a + 3^k * t)) (k + 1)) (s + k + 1)
      = pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) := by
  rw [pb_lift_past_power s a k t hs ha ht]
  exact pb_event_residue (4^(3^s * (a + 3^k * t))) (s + k + 1)

/-! ## 4. The three worlds of a cut: event classes along the odometer orbit -/

/-- The cut digit of the lifted state, read on the Navigation Constant (S4 bridge L20 + odometer). -/
theorem pb_orbit_digit (s a k t : Nat) (ht : t < 3) :
    gstDigitS (4^(3^s * (a + 3^k * t))) (s + k + 1)
      = (gstDigitS (gstNavigationConstant s a) k + t) % 3 := by
  rw [pb_lift_digit s a k t ht, op114_s4_navigation_digit_is_power_digit]

/-- The energy-step digit of the lifted state: the conserved carry plus the rotated digit. -/
theorem pb_orbit_output (s a k t : Nat) (ht : t < 3) :
    gstOutputDigit (gstCarryS (4^(3^s * (a + 3^k * t))) (s + k + 1))
        (gstDigitS (4^(3^s * (a + 3^k * t))) (s + k + 1))
      = (gstCarryS (4^(3^s * a)) (s + k + 1) + gstDigitS (gstNavigationConstant s a) k + t) % 3 := by
  rw [pb_lift_carry, pb_orbit_digit s a k t ht]
  unfold gstOutputDigit
  have hd : gstDigitS (gstNavigationConstant s a) k < 3 := gst_digitS_lt_three_allS _ _
  omega

theorem pb_orbit_survive_iff (s a k t : Nat) (ht : t < 3) :
    pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.survive ↔
      (gstDigitS (gstNavigationConstant s a) k + t) % 3 = 2 ∧
        gstCarryS (4^(3^s * a)) (s + k + 1) % 3 = 0 := by
  rw [pbRowEvent_eq, gst_omega_event_survive_iff_raw, pbCell_parentDigit, pbCell_output,
    pb_orbit_output s a k t ht, pb_orbit_digit s a k t ht, pbCell_parentCarry]
  have hd : gstDigitS (gstNavigationConstant s a) k < 3 := gst_digitS_lt_three_allS _ _
  omega

theorem pb_orbit_create_iff (s a k t : Nat) (ht : t < 3) :
    pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.create ↔
      (gstDigitS (gstNavigationConstant s a) k + t) % 3 ≠ 2 ∧
        (gstCarryS (4^(3^s * a)) (s + k + 1) + gstDigitS (gstNavigationConstant s a) k + t) % 3 = 2 := by
  rw [pbRowEvent_eq, gst_omega_event_create_iff_raw, pbCell_parentDigit, pbCell_output,
    pb_orbit_output s a k t ht, pb_orbit_digit s a k t ht]
  exact Iff.rfl

theorem pb_orbit_destroy_iff (s a k t : Nat) (ht : t < 3) :
    pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy ↔
      (gstDigitS (gstNavigationConstant s a) k + t) % 3 = 2 ∧
        (gstCarryS (4^(3^s * a)) (s + k + 1) + gstDigitS (gstNavigationConstant s a) k + t) % 3 ≠ 2 := by
  rw [pbRowEvent_eq, gst_omega_event_destroy_iff_raw, pbCell_parentDigit, pbCell_output,
    pb_orbit_output s a k t ht, pb_orbit_digit s a k t ht]
  exact Iff.rfl

/-- **THE CARRY-0 SHEET.**  If the conserved carry is `0 mod 3`, the three worlds contain exactly
one SURVIVE and no CREATE and no DESTROY: the digit two is neither cancelled nor created. -/
theorem pb_orbit_carry_zero_sheet (s a k : Nat)
    (hc : gstCarryS (4^(3^s * a)) (s + k + 1) % 3 = 0) :
    (∃ t : Nat, t < 3 ∧
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.survive) ∧
    (∀ t : Nat, t < 3 →
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) ≠ GSTOmegaEvent.create ∧
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) ≠ GSTOmegaEvent.destroy) := by
  have hd : gstDigitS (gstNavigationConstant s a) k < 3 := gst_digitS_lt_three_allS _ _
  refine ⟨⟨(2 + 3 - gstDigitS (gstNavigationConstant s a) k) % 3,
      Nat.mod_lt _ (by decide : 0 < 3), ?_⟩, ?_⟩
  · rw [pb_orbit_survive_iff]
    omega
  · intro t ht
    rw [pb_orbit_create_iff s a k t ht, pb_orbit_destroy_iff s a k t ht]
    omega

/-- **THE SIGNED SHEETS.**  If the conserved carry is not `0 mod 3`, the three worlds contain one
CREATE and one DESTROY (a mirror pair) and no SURVIVE. -/
theorem pb_orbit_signed_sheets (s a k : Nat)
    (hc : gstCarryS (4^(3^s * a)) (s + k + 1) % 3 ≠ 0) :
    (∃ t : Nat, t < 3 ∧
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.create) ∧
    (∃ t : Nat, t < 3 ∧
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy) ∧
    (∀ t : Nat, t < 3 →
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) ≠ GSTOmegaEvent.survive) := by
  have hd : gstDigitS (gstNavigationConstant s a) k < 3 := gst_digitS_lt_three_allS _ _
  refine ⟨⟨((2 + 3 - gstCarryS (4^(3^s * a)) (s + k + 1) % 3) % 3 + 3
      - gstDigitS (gstNavigationConstant s a) k) % 3, Nat.mod_lt _ (by decide : 0 < 3), ?_⟩,
    ⟨(2 + 3 - gstDigitS (gstNavigationConstant s a) k) % 3, Nat.mod_lt _ (by decide : 0 < 3), ?_⟩, ?_⟩
  · rw [pb_orbit_create_iff]
    omega
  · rw [pb_orbit_destroy_iff]
    omega
  · intro t ht
    rw [pb_orbit_survive_iff s a k t ht]
    omega

/-- **THE MIRROR IS THE LIFT BY THE CARRY TRIT.**  In a signed sheet, the mirror partner (DESTROY)
of a CREATE world `t` is the physical world `t + C mod 3`, where `C` is the conserved carry:
the carry that cancels the digit two in one world creates it in the mirror world. -/
theorem pb_orbit_mirror_create_to_destroy (s a k t : Nat) (ht : t < 3)
    (h : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.create) :
    pbRowEvent (4^(3^s * (a + 3^k *
        ((t + gstCarryS (4^(3^s * a)) (s + k + 1)) % 3))) (s + k + 1) = GSTOmegaEvent.destroy := by
  have hc : gstCarryS (4^(3^s * a)) (s + k + 1) < 4 := gst_carryS_lt_four_allS _ _
  have hd : gstDigitS (gstNavigationConstant s a) k < 3 := gst_digitS_lt_three_allS _ _
  have ht' : (t + gstCarryS (4^(3^s * a)) (s + k + 1)) % 3 < 3 :=
    Nat.mod_lt _ (by decide : 0 < 3)
  rw [pb_orbit_destroy_iff s a k _ ht']
  rw [pb_orbit_create_iff s a k t ht] at h
  omega

/-- The mirror partner (CREATE) of a DESTROY world `t` is the physical world `t + (3 - C) mod 3`. -/
theorem pb_orbit_mirror_destroy_to_create (s a k t : Nat) (ht : t < 3)
    (h : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy) :
    pbRowEvent (4^(3^s * (a + 3^k *
        ((t + (3 - gstCarryS (4^(3^s * a)) (s + k + 1) % 3)) % 3))) (s + k + 1) =
      GSTOmegaEvent.create := by
  have hc : gstCarryS (4^(3^s * a)) (s + k + 1) < 4 := gst_carryS_lt_four_allS _ _
  have hd : gstDigitS (gstNavigationConstant s a) k < 3 := gst_digitS_lt_three_allS _ _
  have ht' : (t + (3 - gstCarryS (4^(3^s * a)) (s + k + 1) % 3)) % 3 < 3 :=
    Nat.mod_lt _ (by decide : 0 < 3)
  rw [pb_orbit_create_iff s a k _ ht']
  rw [pb_orbit_destroy_iff s a k t ht] at h
  omega

/-! ## 5. The master transformation and its conservation law -/

/-- **THE MASTER TRANSFORMATION** `Π(s, a, k, t)`: the signed mirror of the physical cell at the
cut row `s + k + 1` of the power of the lifted Navigation state, carried by that power.
Three repository maps are composed: the Navigation cut (digit `k` of `Nav(s, a + 3^k t)` is the
physical digit of row `s + k + 1`), the exponent-trit odometer (the trit `t` rotates that digit)
and the cardinal mirror (position digit and energy-step digit exchanged under a signed carry). -/
def pbRotate (s a k t : Nat) : GSTOmegaState :=
  pbMirrorCell (pbCell (4^(3^s * (a + 3^k * t))) (4^(3^s * (a + 3^k * t))) (s + k + 1))

theorem pbRotate_eq (s a k t : Nat) :
    pbRotate s a k t = pbMirrorCell (pbCell (4^(3^s * (a + 3^k * t))) (4^(3^s * (a + 3^k * t))) (s + k + 1)) :=
  rfl

/-- **CONSERVATION LAW (energy).**  The transformation preserves the Paradox energy: the transformed
state is carried by the same perfect power `4^(3^s * (a + 3^k * t))` as the physical cell. -/
theorem pbRotate_conserves_energy (s a k t : Nat) :
    (pbRotate s a k t).paradoxEnergy = 4^(3^s * (a + 3^k * t)) := rfl

/-- **CONSERVATION LAW (event).**  The event of the transformed state is the cardinal mirror of
the physical event of the cut row: CREATE ↔ DESTROY exchanged, SURVIVE fixed. -/
theorem pbRotate_event (s a k t : Nat) :
    gstOmegaEventOfState (pbRotate s a k t)
      = (pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1)).mirror :=
  pbMirrorCell_event _ (gst_digitS_lt_three_allS _ _)

/-- **CONSERVATION LAW (Past).**  Composed with the Ω Past: the transformed state's event is the
mirror of the event of the Paradox Past at depth `k + 1`, and the Paradox Past at depth `k` is the
Past of the unlifted state (S1). -/
theorem pbRotate_event_of_past (s a k t : Nat) (hs : 1 ≤ s) (ha : a < 3^k) (ht : t < 3) :
    gstOmegaEventOfState (pbRotate s a k t)
      = (pbRowEvent (1 + gstParadoxPast s (gstNavigationConstant s (a + 3^k * t)) (k + 1)) (s + k + 1)).mirror ∧
        gstParadoxPast s (gstNavigationConstant s (a + 3^k * t)) k
          = gstParadoxPast s (gstNavigationConstant s a) k := by
  refine ⟨?_, pb_lift_past s a k t hs⟩
  rw [pbRotate_event]
  rw [pb_event_of_past s a k t hs ha ht]

/-- **THE SIGNED WORLD IS PHYSICALLY REALIZED.**  In a signed sheet the mirror event produced by
the transformation on a CREATE world is the physical event of the world lifted once more by the
conserved carry trit; on a DESTROY world it is the physical event of the world lifted by the
complementary trit. -/
theorem pbRotate_realized_create (s a k t : Nat) (ht : t < 3)
    (h : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.create) :
    gstOmegaEventOfState (pbRotate s a k t)
      = pbRowEvent (4^(3^s * (a + 3^k *
          ((t + gstCarryS (4^(3^s * a)) (s + k + 1)) % 3))) (s + k + 1) := by
  rw [pbRotate_event, h]
  exact pb_orbit_mirror_create_to_destroy s a k t ht h

theorem pbRotate_realized_destroy (s a k t : Nat) (ht : t < 3)
    (h : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy) :
    gstOmegaEventOfState (pbRotate s a k t)
      = pbRowEvent (4^(3^s * (a + 3^k *
          ((t + (3 - gstCarryS (4^(3^s * a)) (s + k + 1) % 3)) % 3))) (s + k + 1) := by
  rw [pbRotate_event, h]
  exact pb_orbit_mirror_destroy_to_create s a k t ht h

/-- **RETURN.**  Applying the transformation's mirror once more returns the physical event of the
cut row: the signed world is an exact chart of the physical event. -/
theorem pbRotate_returns_event (s a k t : Nat) :
    gstOmegaEventOfState (pbMirrorCell (pbRotate s a k t))
      = pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) := by
  have hd : (pbCell (4^(3^s * (a + 3^k * t))) (4^(3^s * (a + 3^k * t))) (s + k + 1)).parentDigit < 3 :=
    gst_digitS_lt_three_allS _ _
  rw [pbRotate_eq, pbMirrorCell_returns_event _ hd]
  rfl

/-! ## 6. The dual rotation of the cut digit: inverse chart and forcing trit -/

/-- **DUAL ROTATION.**  The cut digit of any Navigation state `(s, n)` is the cut digit of its
`k`-prefix state plus the exponent trit at position `k` (S4 L138): the exponent trit is exchanged
for a rotation of the cut digit. -/
theorem pb_cut_dual_rotation (s n k : Nat) :
    gstDigitS (gstNavigationConstant s n) k
      = (gstDigitS (gstNavigationConstant s (n % 3^k)) k + n / 3^k) % 3 := by
  have h := op114_s4_navigation_cut_law_via_odometerS s (n % 3^k) k (n / 3^k)
  rw [Nat.mod_add_div n (3^k)] at h
  omega

/-- **INVERSE CHART.**  Lifting the lifted state by the complementary trit `(3 - t) mod 3` returns
the cut digit of the original state. -/
theorem pb_cut_inverse_chart (s a k t : Nat) (ht : t < 3) :
    gstDigitS (gstNavigationConstant s ((a + 3^k * t) + 3^k * ((3 - t) % 3))) k
      = gstDigitS (gstNavigationConstant s a) k := by
  have h := op114_s4_navigation_cut_law_via_odometerS s (a + 3^k * t) k ((3 - t) % 3)
  have hsplit : (a + 3^k * t) + 3^k * ((3 - t) % 3) = a + 3^k * (t + (3 - t) % 3) := by
    rw [Nat.mul_add, Nat.add_assoc]
  rw [hsplit, op114_s4_navigation_cut_law_via_odometerS s a k t] at h
  rw [hsplit]
  omega

/-- **FORCING TRIT.**  For every ternary digit `v` there is a trit that forces the cut digit of
the lifted Navigation state, i.e. the physical digit at row `s + k + 1` of the power, to be `v`. -/
theorem pb_cut_forcing_trit (s a k v : Nat) (hv : v < 3) :
    gstDigitS (gstNavigationConstant s (a + 3^k * ((v + 3 - gstDigitS (gstNavigationConstant s a) k) % 3))) k
      = v ∧
      gstDigitS (4^(3^s * (a + 3^k * ((v + 3 - gstDigitS (gstNavigationConstant s a) k) % 3)))) (s + k + 1)
        = v := by
  have h := op114_s4_navigation_cut_law_via_odometerS s a k
    ((v + 3 - gstDigitS (gstNavigationConstant s a) k) % 3)
  have hd : gstDigitS (gstNavigationConstant s a) k < 3 := gst_digitS_lt_three_allS _ _
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 3))] at h
  refine ⟨by omega, ?_⟩
  rw [op114_s4_navigation_digit_is_power_digit]
  omega

#print axioms pb_event_cell
#print axioms pb_output_eq_digit_four_mul
#print axioms pbMirrorCell_event
#print axioms pbMirrorCell_returns_event
#print axioms pbMirrorCell_involutive
#print axioms pbMirrorCell_mass_create_to_destroy
#print axioms pb_lift_digit
#print axioms pb_lift_residue
#print axioms pb_lift_carry
#print axioms pb_lift_digit_below
#print axioms pb_lift_past
#print axioms pb_lift_past_power
#print axioms pb_event_residue
#print axioms pb_event_of_past
#print axioms pb_orbit_digit
#print axioms pb_orbit_output
#print axioms pb_orbit_survive_iff
#print axioms pb_orbit_create_iff
#print axioms pb_orbit_destroy_iff
#print axioms pb_orbit_carry_zero_sheet
#print axioms pb_orbit_signed_sheets
#print axioms pb_orbit_mirror_create_to_destroy
#print axioms pb_orbit_mirror_destroy_to_create
#print axioms pbRotate_conserves_energy
#print axioms pbRotate_event
#print axioms pbRotate_event_of_past
#print axioms pbRotate_realized_create
#print axioms pbRotate_realized_destroy
#print axioms pbRotate_returns_event
#print axioms pb_cut_dual_rotation
#print axioms pb_cut_inverse_chart
#print axioms pb_cut_forcing_trit
