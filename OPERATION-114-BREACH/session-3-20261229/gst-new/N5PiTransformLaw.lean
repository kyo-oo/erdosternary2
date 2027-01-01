/-
N5PiTransformLaw.lean — THE Π-TRANSFORM ON CHARTS: ITS CONSERVATION LAWS, ITS RETURN TRANSFER, AND WHAT IT DOES
TO SURVIVE CELLS AND COMPLETE-BAD ORBITS (Operation 114, wave 20, seat N5; Boss's unexecuted moves 7 and 8).

Boss's vocabulary (BOSS-PALETTE; OPERATION-114-DIRECTIVE L22; HFTAIL_HANDOFF L18): Π-transform
Π_λ: (E,t,p,C,N,W) → (E′,t′,p′,C′,N′,W′) "with conservation laws + return transfer"; "an operation that changes the
numerology of the space itself"; exotic space of ternary; worlds; carry-0 sheet and signed sheets; radix surface;
re-coordinate `C + B·w = e + M·C′`; mass rotation `m′ ≡ 2^k·m (mod 6^k − 1)`; cell (carry, digit); Happy Gate;
CREATE / DESTROY / SURVIVE / NEITHER; Navigation Constant; paradox energy; paradox Past; cardinal mirror;
complete-bad orbit (bad space); residual termination.

Repository mathematics only: ErdosTernary2.lean (the Ω∞ block L6777-7062, the event classifier L8023-8089,
`gst_navigation_carry_shift` L6067), S2MirrorLaw (the event equation), S4OdometerCutLaw (the Navigation cut
bridge L20), PBDivisionBTransformationLaw (the lift `b ↦ a + 3^k·t`, its conservation laws, `pbMirrorCell`,
`pbRotate`), QW3DualityCriterionLaw (`gst_three_world_factor_rawS`, the six-world `6^k = 2^k·3^k`).

THE Π-TRANSFORM OF THE REPOSITORY, IN THIS FILE.  On a chart `(s,k,m)` (level `s`, cut `k`, mass `m`) the parent is the
Navigation Constant of the origin `1 + 3^k·m`; its cell at index `j` is the parent cell of the Ω∞ state `gstOmega s k m j`.
The chart rotation Π_{j,t} advances the trit `j` of the mass by `t` (`op114_n5_rot`); it is PB's lift of the parent's
origin at the cut `k+j`, read on the chart (`op114_n5_chart_exponent`, `op114_n5_chart_exponent_rot`).

RESULT (the honest verdict for the campaign): the Π-transform does NOT preserve SURVIVE cells or complete-bad orbits.
  * MIRROR component (`pbMirrorCell`, the composite `pbRotate`): SURVIVE is fixed, CREATE ↔ DESTROY exchanged, the
    event returns after two mirrors (§1).  On cells it keeps the absence of SURVIVE (§4).
  * ROTATION component (Π_{j,t}): conservation laws hold (§2) — the cells at every index below `j` and the carry at
    index `j` are conserved, the digit at index `j` is rotated by `t`, the paradox energy is carried by the rotated
    power — but the event at index `j` MOVES: on a parent carry `0 mod 3` (the NULL / GST+ gate) exactly one of the
    three charts Π_{j,0}, Π_{j,1}, Π_{j,2} has a SURVIVE parent cell at index `j` (§3); so a complete-bad orbit is
    carried to an orbit that is NOT complete-bad (`op114_n5_bad_trace_rot_exit`) and complete-bad is not Π-invariant
    (`op114_n5_bad_not_invariant`).  On a signed carry (1 or 2) none of the three charts SURVIVEs at index `j`: there
    the absence of a SURVIVE cell at that index IS Π-invariant (`op114_n5_rot_sheet_signed`).
  * Re-coordinate (§5, MY16's mixed-radix states): the mass rotation `m′ ≡ 2^k·m (mod 6^k − 1)` and the return
    transfer Rot3 ∘ Rot2 = id are restated; the repository has no lemma connecting these states to a chart's orbit.

LABELS (every theorem is RESTATEMENT of the named repository theorem or NEW).  Tactics: exact, apply, refine,
intro, rintro, obtain, rw, show, unfold (own and repository definitions), omega, rfl, cases, decide.  No sorry /
admit / axiom / native_decide / set_option.  No Mathlib tactic.  THE TARGET IS NOT PROVED; residual termination
(`GSTResidualOmegaTermination`, ErdosTernary2.lean L7058) stays open and is NOT reduced by Π to fewer charts.
-/
import ErdosTernary2
import S2MirrorLaw
import S4OdometerCutLaw
import PBDivisionBTransformationLaw
import QW3DualityCriterionLaw

/-! ## 0. The chart rotation Π_{j,t} -/

/-- **Π_{j,t} on a charts*: advance the trit `j` of the mass `m` by `t` (the trits below `j` and above `j` are kept).
This is PB's lift `b ↦ a + 3^k·t` of the parent's origin `b = 1 + 3^k·m`, read on the chart (§2). -/
def op114_n5_rot (j t m : Nat) : Nat :=
  m % 3^j + 3^j * ((m / 3^j % 3 + t) % 3) + 3^(j+1) * (m / 3^(j+1))

/-! ## 1. The mirror component of Π on a cell: SURVIVE is fixed, CREATE ↔ DESTROY, and the event returns -/

/-- **CONSERVATION (event kind SURVIVE) UNDER THE MIRROR.**  The signed mirror cell keeps SURVIVE. -/
-- LABEL: NEW (PB `pbMirrorCell_event` x the cardinal mirror `GSTOmegaEvent.mirror`, ErdosTernary2 L8066; decidable on the four event constructors)
theorem op114_n5_mirror_fixes_survive (w : GSTOmegaState) (hd : w.parentDigit < 3) :
    gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.survive ↔
      gstOmegaEventOfState w = GSTOmegaEvent.survive := by
  rw [pbMirrorCell_event w hd]
  cases gstOmegaEventOfState w <;> decide

/-- **WHAT THE MIRROR MOVES**: CREATE ↔ DESTROY; NEITHER is fixed. -/
-- LABEL: NEW (PB `pbMirrorCell_event` x the cardinal mirror; decidable on the four event constructors)
theorem op114_n5_mirror_exchanges (w : GSTOmegaState) (hd : w.parentDigit < 3) :
    (gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.create ↔
        gstOmegaEventOfState w = GSTOmegaEvent.destroy) ∧
      (gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.destroy ↔
        gstOmegaEventOfState w = GSTOmegaEvent.create) ∧
      (gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.neither ↔
        gstOmegaEventOfState w = GSTOmegaEvent.neither) := by
  rw [pbMirrorCell_event w hd]
  cases gstOmegaEventOfState w <;> decide

/-- **RETURN TRANSFER (mirror)**: mirroring twice returns the event. -/
-- LABEL: RESTATEMENT of PB `pbMirrorCell_returns_event`
theorem op114_n5_mirror_return_event (w : GSTOmegaState) (hd : w.parentDigit < 3) :
    gstOmegaEventOfState (pbMirrorCell (pbMirrorCell w)) = gstOmegaEventOfState w :=
  pbMirrorCell_returns_event w hd

/-- **CONSERVATION (paradox energy) OF THE COMPOSITE Π CELL**: `pbRotate` is carried by the rotated power. -/
-- LABEL: RESTATEMENT of PB `pbRotate_conserves_energy`
theorem op114_n5_pi_energy (s a k t : Nat) :
    (pbRotate s a k t).paradoxEnergy = 4^(3^s * (a + 3^k * t)) :=
  pbRotate_conserves_energy s a k t

/-- **RETURN TRANSFER (composite Π cell)**: one more mirror returns the physical event of the cut row. -/
-- LABEL: RESTATEMENT of PB `pbRotate_returns_event`
theorem op114_n5_pi_return (s a k t : Nat) :
    gstOmegaEventOfState (pbMirrorCell (pbRotate s a k t)) =
      pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) :=
  pbRotate_returns_event s a k t

/-- **SURVIVE IS FIXED BY THE COMPOSITE Π CELL** (its event is the cardinal mirror of the physical event). -/
-- LABEL: NEW (PB `pbRotate_event` x the cardinal mirror; decidable on the four event constructors)
theorem op114_n5_pi_fixes_survive (s a k t : Nat) :
    gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.survive ↔
      pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.survive := by
  rw [pbRotate_event]
  cases pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) <;> decide

/-! ## 2. The rotation component on charts: the conservation laws -/

/-- Arithmetic core: `3^k·(e + 3^j·q) = 3^k·e + 3^(k+j+1)·(q/3) + 3^(k+j)·(q mod 3)`. -/
-- LABEL: NEW (core Nat arithmetic only)
theorem op114_n5_rot_algebra (k j e q u d : Nat) (hq : q = u + 3 * d) :
    1 + 3^k * (e + 3^j * q) = 1 + 3^k * e + 3^(k+j+1) * d + 3^(k+j) * u := by
  have hA : 3^k * (3^j * u) = 3^(k+j) * u := by rw [← Nat.mul_assoc, ← Nat.pow_add]
  have hB : 3^k * (3^j * (3 * d)) = 3^(k+j+1) * d := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_assoc, ← Nat.pow_succ]
  rw [hq, Nat.mul_add (3^j) u (3 * d), Nat.mul_add, Nat.mul_add, hA, hB]
  omega

/-- **THE PARENT'S ORIGIN AS A PB WORLD.**  With `u` the trit `j` of `m`, the parent's origin `1 + 3^k·m` is
`a₀ + 3^(k+j)·u`: the world-fixed part `a₀` (the trits of `m` below `j` and above `j`) and the lifted trit. -/
-- LABEL: NEW (core Nat arithmetic only; PB's lift `b ↦ a + 3^k·t` read on the chart)
theorem op114_n5_chart_exponent (k j m : Nat) :
    1 + 3^k * m =
      (1 + 3^k * (m % 3^j) + 3^(k+j+1) * (m / 3^(j+1))) + 3^(k+j) * (m / 3^j % 3) := by
  have h1 : m = m % 3^j + 3^j * (m / 3^j) := (Nat.mod_add_div m (3^j)).symm
  have h3 : m / 3^j / 3 = m / 3^(j+1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have h2 : m / 3^j = m / 3^j % 3 + 3 * (m / 3^(j+1)) := by rw [← h3]; exact (Nat.mod_add_div (m / 3^j) 3).symm
  have h := op114_n5_rot_algebra k j (m % 3^j) (m / 3^j) (m / 3^j % 3) (m / 3^(j+1)) h2
  have hm : 3^k * m = 3^k * (m % 3^j + 3^j * (m / 3^j)) := congrArg (fun x : Nat => 3^k * x) h1
  have hm2 : 1 + 3^k * m = 1 + 3^k * (m % 3^j + 3^j * (m / 3^j)) := by rw [hm]
  rw [hm2]
  omega

/-- **THE ROTATED CHART IS THE LIFTED WORLD.**  The parent's origin of the chart `(s,k,Π_{j,t}m)` is the same
world-fixed part `a₀` with the trit `j` advanced by `t`. -/
-- LABEL: NEW (core Nat arithmetic only; PB's lift read on the chart)
theorem op114_n5_chart_exponent_rot (k j t m : Nat) :
    1 + 3^k * op114_n5_rot j t m =
      (1 + 3^k * (m % 3^j) + 3^(k+j+1) * (m / 3^(j+1))) + 3^(k+j) * ((m / 3^j % 3 + t) % 3) := by
  have hp : 3 ^ (j+1) * (m / 3^(j+1)) = 3 ^ j * (3 * (m / 3^(j+1))) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]
  have hm' : op114_n5_rot j t m = m % 3^j + 3^j * ((m / 3^j % 3 + t) % 3 + 3 * (m / 3^(j+1))) := by
    unfold op114_n5_rot
    rw [hp, Nat.add_assoc, Nat.mul_add]
  have h := op114_n5_rot_algebra k j (m % 3^j) ((m / 3^j % 3 + t) % 3 + 3 * (m / 3^(j+1)))
    ((m / 3^j % 3 + t) % 3) (m / 3^(j+1)) rfl
  have hm : 1 + 3^k * op114_n5_rot j t m =
      1 + 3^k * (m % 3^j + 3^j * ((m / 3^j % 3 + t) % 3 + 3 * (m / 3^(j+1)))) := by rw [hm']
  rw [hm]
  omega

/-- The parent digit at index `j` is the digit of the parent's power at row `s + (k+j) + 1` (L6925 through the S4 bridge). -/
-- LABEL: NEW (ErdosTernary2 `gst_omega_parent_projection` L6925 x S4 `op114_s4_navigation_digit_is_power_digit`)
theorem op114_n5_parent_digit_power (s k m j : Nat) (hs : 1 ≤ s) :
    (gstOmega s k m j).parentDigit = gstDigitS (4^(3^s * (1 + 3^k * m))) (s + (k + j) + 1) := by
  rw [← op114_s4_navigation_digit_is_power_digit s (1 + 3^k * m) (k + j)]
  exact ((gst_omega_parent_projection s k m j hs).1).symm

/-- The parent carry at index `j` is the carry of the parent's power at row `s + (k+j) + 1` (L6067 x L6925). -/
-- LABEL: NEW (ErdosTernary2 `gst_navigation_carry_shift` L6067 x `gst_omega_parent_projection` L6925)
theorem op114_n5_parent_carry_power (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (gstOmega s k m j).parentCarry = gstCarryS (4^(3^s * (1 + 3^k * m))) (s + (k + j) + 1) := by
  have hmod : (1 + 3^k * m) % 3 = 1 := by
    have hd : 3 ∣ 3^k := by
      have h := Nat.pow_dvd_pow 3 hk
      rw [Nat.pow_one] at h
      exact h
    obtain ⟨c, hc⟩ := hd
    have heq : 3^k * m = 3 * (c * m) := by rw [hc, Nat.mul_assoc]
    have hz : 3^k * m % 3 = 0 := by
      rw [heq]
      omega
    rw [Nat.add_mod, hz]
  have h := gst_navigation_carry_shift s (1 + 3^k * m) (k + j) hs (by omega) (by rw [hmod]; decide)
  have h2 : s + 1 + (k + j) = s + (k + j) + 1 := by omega
  rw [h2] at h
  exact (h.trans (gst_omega_parent_projection s k m j hs).2).symm

-- LABEL: NEW (ErdosTernary2 L6883 x `gst_digitS_lt_three_allS`)
theorem op114_n5_parent_digit_lt_three (s k m j : Nat) : (gstOmega s k m j).parentDigit < 3 :=
  gst_digitS_lt_three_allS (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j

-- LABEL: NEW (`op114_n5_parent_carry_power` x `gst_carryS_lt_four_allS`)
theorem op114_n5_parent_carry_lt_four (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) : (gstOmega s k m j).parentCarry < 4 := by
  rw [op114_n5_parent_carry_power s k m j hs hk]
  exact gst_carryS_lt_four_allS _ _

/-- **CONSERVATION / ROTATION OF THE PARENT DIGIT AT THE INDEX OF THE CUT.**  The parent digit at index `j` of the
rotated chart is the parent digit of the chart rotated by `t` (PB's odometer `pb_orbit_digit`). -/
-- LABEL: NEW (PB `pb_orbit_digit` x `op114_n5_chart_exponent`, `_chart_exponent_rot` x S4 bridge x L6925)
theorem op114_n5_rot_parent_digit (s k m j t : Nat) (hs : 1 ≤ s) (_ht : t < 3) :
    (gstOmega s k (op114_n5_rot j t m) j).parentDigit = ((gstOmega s k m j).parentDigit + t) % 3 := by
  rw [op114_n5_parent_digit_power s k (op114_n5_rot j t m) j hs, op114_n5_parent_digit_power s k m j hs,
    op114_n5_chart_exponent_rot k j t m, op114_n5_chart_exponent k j m]
  have ho := pb_orbit_digit s (1 + 3^k * (m % 3^j) + 3^(k+j+1) * (m / 3^(j+1))) (k + j) (m / 3^j % 3)
    (Nat.mod_lt _ (by decide))
  have hr := pb_orbit_digit s (1 + 3^k * (m % 3^j) + 3^(k+j+1) * (m / 3^(j+1))) (k + j)
    ((m / 3^j % 3 + t) % 3) (Nat.mod_lt _ (by decide))
  rw [hr, ho]
  have hd := gst_digitS_lt_three_allS
    (gstNavigationConstant s (1 + 3^k * (m % 3^j) + 3^(k+j+1) * (m / 3^(j+1)))) (k + j)
  omega

/-- **CONSERVATION LAW (the carry at the cut).**  The parent carry at index `j` is the same in all three worlds
(PB's carry conservation `pb_lift_carry`): the sheet is not moved by Π. -/
-- LABEL: NEW (PB `pb_lift_carry` x `op114_n5_chart_exponent`, `_chart_exponent_rot` x L6067 x L6925)
theorem op114_n5_rot_parent_carry (s k m j t : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (gstOmega s k (op114_n5_rot j t m) j).parentCarry = (gstOmega s k m j).parentCarry := by
  rw [op114_n5_parent_carry_power s k (op114_n5_rot j t m) j hs hk, op114_n5_parent_carry_power s k m j hs hk,
    op114_n5_chart_exponent_rot k j t m, op114_n5_chart_exponent k j m, pb_lift_carry, pb_lift_carry]

/-- The residue below the cut row determines the carry at every lower row. -/
-- LABEL: NEW (core Nat arithmetic only)
theorem op114_n5_residue_carry_below (X Y r n : Nat) (hr : X % 3^n = Y % 3^n) (hn : r ≤ n) :
    gstCarryS X r = gstCarryS Y r := by
  unfold gstCarryS
  have hdvd : 3^r ∣ 3^n := Nat.pow_dvd_pow 3 hn
  rw [← Nat.mod_mod_of_dvd X hdvd, ← Nat.mod_mod_of_dvd Y hdvd, hr]

/-- **CONSERVATION LAW (the cells below the cut).**  Π_{j,t} changes no parent cell at any index `i < j`. -/
-- LABEL: NEW (PB `pb_lift_digit_below`, `pb_lift_residue` x the chart exponent identities x S4 bridge x L6067 x L6925)
theorem op114_n5_rot_cells_below (s k m j t i : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hi : i + 1 ≤ j) :
    (gstOmega s k (op114_n5_rot j t m) i).parentDigit = (gstOmega s k m i).parentDigit ∧
      (gstOmega s k (op114_n5_rot j t m) i).parentCarry = (gstOmega s k m i).parentCarry := by
  rw [op114_n5_parent_digit_power s k (op114_n5_rot j t m) i hs, op114_n5_parent_digit_power s k m i hs,
    op114_n5_parent_carry_power s k (op114_n5_rot j t m) i hs hk, op114_n5_parent_carry_power s k m i hs hk,
    op114_n5_chart_exponent_rot k j t m, op114_n5_chart_exponent k j m]
  refine ⟨?_, ?_⟩
  · rw [pb_lift_digit_below s (1 + 3^k * (m % 3^j) + 3^(k+j+1) * (m / 3^(j+1))) (k + j) (m / 3^j % 3) (s + (k + i) + 1) (by omega),
      pb_lift_digit_below s (1 + 3^k * (m % 3^j) + 3^(k+j+1) * (m / 3^(j+1))) (k + j) ((m / 3^j % 3 + t) % 3) (s + (k + i) + 1) (by omega)]
  · exact op114_n5_residue_carry_below _ _ _ (s + (k + j) + 1)
      ((pb_lift_residue s (1 + 3^k * (m % 3^j) + 3^(k+j+1) * (m / 3^(j+1))) (k + j) ((m / 3^j % 3 + t) % 3)).trans
        (pb_lift_residue s (1 + 3^k * (m % 3^j) + 3^(k+j+1) * (m / 3^(j+1))) (k + j) (m / 3^j % 3)).symm) (by omega)

/-- **RETURN TRANSFER (rotation).**  The complementary trit returns the parent cell at the index of the cut. -/
-- LABEL: NEW (`op114_n5_rot_parent_digit`, `op114_n5_rot_parent_carry`)
theorem op114_n5_rot_return_cell (s k m j t t' : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (ht : t < 3) (ht' : t' < 3)
    (hsum : (t + t') % 3 = 0) :
    (gstOmega s k (op114_n5_rot j t' (op114_n5_rot j t m)) j).parentDigit = (gstOmega s k m j).parentDigit ∧
      (gstOmega s k (op114_n5_rot j t' (op114_n5_rot j t m)) j).parentCarry = (gstOmega s k m j).parentCarry := by
  have hd : (gstOmega s k m j).parentDigit < 3 := op114_n5_parent_digit_lt_three s k m j
  rw [op114_n5_rot_parent_digit s k (op114_n5_rot j t m) j t' hs ht',
    op114_n5_rot_parent_digit s k m j t hs ht,
    op114_n5_rot_parent_carry s k (op114_n5_rot j t m) j t' hs hk, op114_n5_rot_parent_carry s k m j t hs hk]
  exact ⟨by omega, rfl⟩

/-- **Π_{j,0} IS THE IDENTITY ON THE MASS.** -/
-- LABEL: NEW (core Nat arithmetic only)
theorem op114_n5_rot_zero (j m : Nat) : op114_n5_rot j 0 m = m := by
  have hp : 3 ^ (j+1) * (m / 3^(j+1)) = 3 ^ j * (3 * (m / 3^(j+1))) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]
  unfold op114_n5_rot
  have h3 : m / 3^j / 3 = m / 3^(j+1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have h2 : m / 3^j = m / 3^j % 3 + 3 * (m / 3^(j+1)) := by rw [← h3]; exact (Nat.mod_add_div (m / 3^j) 3).symm
  have h0 : (m / 3^j % 3 + 0) % 3 = m / 3^j % 3 := by omega
  rw [h0, hp]
  have hadd : m % 3^j + 3^j * (m / 3^j % 3) + 3^j * (3 * (m / 3^(j+1)))
      = m % 3^j + (3^j * (m / 3^j % 3) + 3^j * (3 * (m / 3^(j+1)))) := by omega
  rw [hadd, ← Nat.mul_add, ← h2]
  exact Nat.mod_add_div m (3^j)

/-! ## 3. The rotation component and SURVIVE: the sheet law on charts -/

/-- SURVIVE at index `j` of a chart, in cell terms: digit two at a carry `0 mod 3` (the Happy Gate). -/
-- LABEL: NEW (S2 `gst_omega_event_survive_iff_raw` x PB `pb_output_digit_eq`)
theorem op114_n5_omega_survive_iff (s k m j : Nat) :
    gstOmegaEvent s k m j = GSTOmegaEvent.survive ↔
      (gstOmega s k m j).parentDigit = 2 ∧ (gstOmega s k m j).parentCarry % 3 = 0 := by
  unfold gstOmegaEvent
  rw [gst_omega_event_survive_iff_raw, pb_output_digit_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩

/-- **SURVIVE IN THE ROTATED CHART.**  The parent cell at index `j` of `(s,k,Π_{j,t}m)` SURVIVEs exactly when the
rotated digit is two and the (conserved) carry is `0 mod 3` — PB's `pb_orbit_survive_iff` on charts. -/
-- LABEL: NEW (PB `pb_orbit_survive_iff` x `op114_n5_rot_parent_digit`, `op114_n5_rot_parent_carry`)
theorem op114_n5_rot_survive_iff (s k m j t : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (ht : t < 3) :
    gstOmegaEvent s k (op114_n5_rot j t m) j = GSTOmegaEvent.survive ↔
      ((gstOmega s k m j).parentDigit + t) % 3 = 2 ∧ (gstOmega s k m j).parentCarry % 3 = 0 := by
  rw [op114_n5_omega_survive_iff, op114_n5_rot_parent_digit s k m j t hs ht,
    op114_n5_rot_parent_carry s k m j t hs hk]

-- LABEL: NEW (S2 `gst_omega_event_of_state_eq_if`, ErdosTernary2 L8033; the two active classes off the digit-two gate)
theorem op114_n5_event_create_of (w : GSTOmegaState) (hd : w.parentDigit ≠ 2)
    (ho : gstOmegaParentOutputDigit w = 2) : gstOmegaEventOfState w = GSTOmegaEvent.create := by
  rw [gst_omega_event_of_state_eq_if w, if_neg hd, if_pos ho]

-- LABEL: NEW (S2 `gst_omega_event_of_state_eq_if`; the digit-two gate with a non-two output)
theorem op114_n5_event_destroy_of (w : GSTOmegaState) (hd : w.parentDigit = 2)
    (ho : gstOmegaParentOutputDigit w ≠ 2) : gstOmegaEventOfState w = GSTOmegaEvent.destroy := by
  rw [gst_omega_event_of_state_eq_if w, if_pos hd, if_neg ho]

/-- **THE CARRY-0 SHEET ON CHARTS.**  If the parent carry at index `j` is `0 mod 3` (the NULL or the GST+ gate),
exactly one of the three charts Π_{j,t}(s,k,m) has a SURVIVE parent cell at index `j`; the other two do not.
SURVIVE IS NOT Π-INVARIANT. -/
-- LABEL: NEW (PB `pb_orbit_carry_zero_sheet` x `op114_n5_rot_survive_iff`)
theorem op114_n5_rot_sheet_zero (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : (gstOmega s k m j).parentCarry % 3 = 0) :
    ∃ ts : Nat, ts < 3 ∧ gstOmegaEvent s k (op114_n5_rot j ts m) j = GSTOmegaEvent.survive ∧
      ∀ t : Nat, t < 3 → t ≠ ts → gstOmegaEvent s k (op114_n5_rot j t m) j ≠ GSTOmegaEvent.survive := by
  have hd : (gstOmega s k m j).parentDigit < 3 := op114_n5_parent_digit_lt_three s k m j
  refine ⟨(2 + 3 - (gstOmega s k m j).parentDigit) % 3, Nat.mod_lt _ (by decide), ?_, ?_⟩
  · rw [op114_n5_rot_survive_iff s k m j _ hs hk (Nat.mod_lt _ (by decide))]
    exact ⟨by omega, hc⟩
  · intro t ht hne hsurv
    have h1 := (op114_n5_rot_survive_iff s k m j t hs hk ht).1 hsurv
    have h2 : ((gstOmega s k m j).parentDigit + (2 + 3 - (gstOmega s k m j).parentDigit) % 3) % 3 = 2 := by omega
    omega

/-- **THE SIGNED SHEETS ON CHARTS.**  If the parent carry at index `j` is `1` or `2`, none of the three charts
SURVIVEs at index `j`; one CREATEs, one DESTROYs (a mirror pair), one is NEITHER.  Here the absence of a SURVIVE
cell at the index IS Π-invariant. -/
-- LABEL: NEW (PB `pb_orbit_signed_sheets` x `op114_n5_rot_survive_iff`, `op114_n5_event_create_of`, `_destroy_of`)
theorem op114_n5_rot_sheet_signed (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : (gstOmega s k m j).parentCarry % 3 ≠ 0) :
    (∀ t : Nat, t < 3 → gstOmegaEvent s k (op114_n5_rot j t m) j ≠ GSTOmegaEvent.survive) ∧
      (∃ t : Nat, t < 3 ∧ gstOmegaEvent s k (op114_n5_rot j t m) j = GSTOmegaEvent.create) ∧
      (∃ t : Nat, t < 3 ∧ gstOmegaEvent s k (op114_n5_rot j t m) j = GSTOmegaEvent.destroy) := by
  have hd : (gstOmega s k m j).parentDigit < 3 := op114_n5_parent_digit_lt_three s k m j
  have hC : (gstOmega s k m j).parentCarry % 3 < 3 := Nat.mod_lt _ (by decide)
  have hout (t : Nat) (ht : t < 3) :
      gstOmegaParentOutputDigit (gstOmega s k (op114_n5_rot j t m) j) =
        ((gstOmega s k m j).parentCarry + 4 * (((gstOmega s k m j).parentDigit + t) % 3)) % 3 := by
    rw [pb_output_digit_eq, op114_n5_rot_parent_carry s k m j t hs hk,
      op114_n5_rot_parent_digit s k m j t hs ht]
  have hdig (t : Nat) (ht : t < 3) :
      (gstOmega s k (op114_n5_rot j t m) j).parentDigit = ((gstOmega s k m j).parentDigit + t) % 3 :=
    op114_n5_rot_parent_digit s k m j t hs ht
  refine ⟨?_, ⟨(2 + 3 - (gstOmega s k m j).parentCarry % 3 + 3 - (gstOmega s k m j).parentDigit) % 3,
      Nat.mod_lt _ (by decide), ?_⟩, ⟨(2 + 3 - (gstOmega s k m j).parentDigit) % 3, Nat.mod_lt _ (by decide), ?_⟩⟩
  · intro t ht hsurvive
    exact hc ((op114_n5_rot_survive_iff s k m j t hs hk ht).1 hsurvive).2
  · show gstOmegaEventOfState (gstOmega s k (op114_n5_rot j _ m) j) = GSTOmegaEvent.create
    apply op114_n5_event_create_of
    · rw [hdig _ (Nat.mod_lt _ (by decide))]
      omega
    · rw [hout _ (Nat.mod_lt _ (by decide))]
      omega
  · show gstOmegaEventOfState (gstOmega s k (op114_n5_rot j _ m) j) = GSTOmegaEvent.destroy
    apply op114_n5_event_destroy_of
    · rw [hdig _ (Nat.mod_lt _ (by decide))]
      omega
    · rw [hout _ (Nat.mod_lt _ (by decide))]
      omega

/-! ## 4. Complete-bad orbits: what Π keeps and what it moves -/

/-- SURVIVE at an index is the zero of the Happy-Gate polynomial (the repository's bad set is its complement). -/
-- LABEL: NEW (same statement as N2SurviveCellLaw `op114_n2_omega_survive_iff_gate`; re-proved, N2 is not imported)
theorem op114_n5_survive_iff_gate (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    gstOmegaEvent s k m j = GSTOmegaEvent.survive ↔
      GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := by
  have hC : (gstOmega s k m j).parentCarry < 4 := op114_n5_parent_carry_lt_four s k m j hs hk
  rw [op114_n5_omega_survive_iff, gst_omega_gate_polynomial_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h0 | h3⟩
    · exact ⟨h1, by rw [h0]⟩
    · exact ⟨h1, by rw [h3]⟩

/-- A complete-bad Ω orbit is the absence of a SURVIVE parent cell at every index (general cut `k`). -/
-- LABEL: NEW (same statement as N2SurviveCellLaw `op114_n2_bad_trace_iff_no_survive`; re-proved, N2 is not imported)
theorem op114_n5_bad_trace_iff_no_survive (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    GSTOmegaInfiniteBadTrace s k m ↔ ∀ j, gstOmegaEvent s k m j ≠ GSTOmegaEvent.survive := by
  constructor
  · intro hbad j hsurvive
    exact hbad j ((op114_n5_survive_iff_gate s k m j hs hk).1 hsurvive)
  · intro hno j
    change GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0
    intro hzero
    exact hno j ((op114_n5_survive_iff_gate s k m j hs hk).2 hzero)

/-- **THE MIRROR KEEPS COMPLETE-BAD AT THE CELL LEVEL**: the mirror image of a complete-bad orbit has no SURVIVE
cell at any index.  (The mirror image is a cell sequence, not the orbit of a chart: N2's orbit-level failure.) -/
-- LABEL: NEW (PB `pbMirrorCell_event` x `op114_n5_bad_trace_iff_no_survive`)
theorem op114_n5_bad_trace_mirror_image (s k m : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hbad : GSTOmegaInfiniteBadTrace s k m) :
    ∀ j, gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j)) ≠ GSTOmegaEvent.survive := by
  intro j
  have hd : (gstOmega s k m j).parentDigit < 3 := op114_n5_parent_digit_lt_three s k m j
  intro hsurvive
  exact (op114_n5_bad_trace_iff_no_survive s k m hs hk).1 hbad j ((op114_n5_mirror_fixes_survive _ hd).1 hsurvive)

/-- **"SURVIVE AT INDEX j" IS NOT Π-INVARIANT.**  On every chart whose parent carry at index `j` is `0 mod 3`,
the equivalence "the rotated chart SURVIVEs at `j` iff the chart does" fails for some trit `t < 3`. -/
-- LABEL: NEW (`op114_n5_rot_sheet_zero`)
theorem op114_n5_survive_not_invariant (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : (gstOmega s k m j).parentCarry % 3 = 0) :
    ¬ (∀ t : Nat, t < 3 →
      (gstOmegaEvent s k (op114_n5_rot j t m) j = GSTOmegaEvent.survive ↔
        gstOmegaEvent s k m j = GSTOmegaEvent.survive)) := by
  obtain ⟨ts, hts, hsurv, hother⟩ := op114_n5_rot_sheet_zero s k m j hs hk hc
  intro hall
  have hm : gstOmegaEvent s k m j = GSTOmegaEvent.survive := (hall ts hts).1 hsurv
  exact hother ((ts + 1) % 3) (Nat.mod_lt _ (by decide)) (by omega)
    ((hall ((ts + 1) % 3) (Nat.mod_lt _ (by decide))).2 hm)

/-- **A COMPLETE-BAD ORBIT IS CARRIED TO AN ORBIT THAT IS NOT COMPLETE-BAD.**  If the parent carry at index `j` of a
chart is `0 mod 3`, one of its three rotations has a SURVIVE parent cell at `j`, hence no complete-bad orbit. -/
-- LABEL: NEW (`op114_n5_rot_sheet_zero` x `op114_n5_bad_trace_iff_no_survive`)
theorem op114_n5_bad_trace_rot_exit (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : (gstOmega s k m j).parentCarry % 3 = 0) :
    ∃ t : Nat, t < 3 ∧ ¬ GSTOmegaInfiniteBadTrace s k (op114_n5_rot j t m) := by
  obtain ⟨ts, hts, hsurvive, _⟩ := op114_n5_rot_sheet_zero s k m j hs hk hc
  refine ⟨ts, hts, fun hbad => ?_⟩
  exact (op114_n5_bad_trace_iff_no_survive s k (op114_n5_rot j ts m) hs hk).1 hbad j hsurvive

/-- **COMPLETE-BAD IS NOT Π-INVARIANT.**  On a chart with parent carry `0 mod 3` at index `j`, "the rotated chart
is complete-bad iff the chart is" fails whenever the chart is complete-bad: the Π-transform does not carry a
complete-bad orbit to a complete-bad orbit. -/
-- LABEL: NEW (`op114_n5_bad_trace_rot_exit`)
theorem op114_n5_bad_not_invariant (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : (gstOmega s k m j).parentCarry % 3 = 0) (hbad : GSTOmegaInfiniteBadTrace s k m) :
    ¬ (∀ t : Nat, t < 3 →
      (GSTOmegaInfiniteBadTrace s k (op114_n5_rot j t m) ↔ GSTOmegaInfiniteBadTrace s k m)) := by
  intro hall
  obtain ⟨t, ht, hnb⟩ := op114_n5_bad_trace_rot_exit s k m j hs hk hc
  exact hnb ((hall t ht).2 hbad)

/-- **THE DIRECTION THAT HOLDS.**  On a signed carry at index `j`, no rotation of the trit `j` creates a SURVIVE
parent cell at `j`; a complete-bad orbit stays complete-bad at the index `j` under every Π_{j,t}. -/
-- LABEL: NEW (`op114_n5_rot_sheet_signed`)
theorem op114_n5_signed_index_stays_bad (s k m j : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : (gstOmega s k m j).parentCarry % 3 ≠ 0) :
    ∀ t : Nat, t < 3 → gstOmegaEvent s k (op114_n5_rot j t m) j ≠ GSTOmegaEvent.survive :=
  (op114_n5_rot_sheet_signed s k m j hs hk hc).1

/-! ## 5. The re-coordinate `C + B·w = e + M·C′` and the mass rotation (MY16's mixed-radix states) -/

-- Verbatim copies of the definitions of MY16AlignmentLaw (L35-38, L40, L116-121, L124-127) and of its core helpers
-- (L44-49, L53-73, L83-111, L160-172); re-proved here because this file does not import MY16.
/-- A mixed-radix state at scale `k`: a 2-world coordinate `C < 2^k` and a 3-world coordinate `w < 3^k`. -/
structure My16State (k : Nat) : Type where
  C : Nat
  w : Nat
  hC : C < 2 ^ k
  hw : w < 3 ^ k

/-- The information mass of a state. -/
def My16State.mass (k : Nat) (s : My16State k) : Nat := s.C + 2 ^ k * s.w

-- LABEL: RESTATEMENT of QW3 `gst_three_world_factor_rawS`
theorem my16_six_eq_product (k : Nat) : 6 ^ k = 2 ^ k * 3 ^ k := gst_three_world_factor_rawS k

-- LABEL: NEW (core Lean arithmetic only; verbatim copy of MY16 `my16_bound_aux`)
theorem my16_bound_aux (c x m X : Nat) (hc : c < x) (hm : x * m ≤ X - x) (hx : 0 < x) (hX : x ≤ X) :
    c + x * m < X := by
  have h : c + x * m ≤ x - 1 + (X - x) := Nat.add_le_add (Nat.le_sub_one_of_lt hc) hm
  omega

-- LABEL: NEW (verbatim copy of MY16 `my16_mass_lt`)
theorem my16_mass_lt (k : Nat) (s : My16State k) : s.mass k < 6 ^ k := by
  have h6 := my16_six_eq_product k
  have hw : s.w ≤ 3 ^ k - 1 := Nat.le_sub_one_of_lt s.hw
  have h1 : 2 ^ k * s.w ≤ 2 ^ k * (3 ^ k - 1) := Nat.mul_le_mul_left (2 ^ k) hw
  have h2 : 2 ^ k * (3 ^ k - 1) = 2 ^ k * 3 ^ k - 2 ^ k := by rw [Nat.mul_sub, Nat.mul_one]
  have hX : 2 ^ k ≤ 2 ^ k * 3 ^ k := Nat.le_mul_of_pos_right (2 ^ k) (Nat.pow_pos (by decide : 0 < 3))
  have hlt := my16_bound_aux s.C (2 ^ k) s.w (2 ^ k * 3 ^ k) s.hC (Nat.le_trans h1 (Nat.le_of_eq h2))
    (Nat.pow_pos (by decide : 0 < 2)) hX
  rw [h6]
  exact hlt

-- LABEL: NEW (verbatim copy of MY16 `my16_recoordinate_raw`)
theorem my16_recoordinate_raw (k n : Nat) (hn : n < 6 ^ k) :
    n = (n % 3 ^ k) + 3 ^ k * (n / 3 ^ k) ∧ n % 3 ^ k < 3 ^ k ∧ n / 3 ^ k < 2 ^ k := by
  refine ⟨?_, Nat.mod_lt n (Nat.pow_pos (by decide)), ?_⟩
  · exact (Nat.mod_add_div n (3 ^ k)).symm
  · have h6 := my16_six_eq_product k
    rw [h6] at hn
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2 hn

/-- The 2-world rotation (the re-coordinate `C + 2^k·w = e + 3^k·C′`): the output block `e` becomes the new
3-world coordinate, the outgoing carry the new 2-world coordinate. -/
def my16Rot2 (k : Nat) (s : My16State k) : My16State k :=
  ⟨s.mass k / 3 ^ k, s.mass k % 3 ^ k,
    (my16_recoordinate_raw k (s.mass k) (my16_mass_lt k s)).2.2,
    (my16_recoordinate_raw k (s.mass k) (my16_mass_lt k s)).2.1⟩

/-- The 3-world rotation: the inverse re-coordinate. -/
def my16Rot3 (k : Nat) (s : My16State k) : My16State k :=
  ⟨(s.w + 3 ^ k * s.C) % 2 ^ k, (s.w + 3 ^ k * s.C) / 2 ^ k,
    Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)), by
      have h1 : 3 ^ k * s.C ≤ 3 ^ k * 2 ^ k - 3 ^ k := by
        have hc : s.C ≤ 2 ^ k - 1 := Nat.le_sub_one_of_lt s.hC
        have h2 : 3 ^ k * (2 ^ k - 1) = 3 ^ k * 2 ^ k - 3 ^ k := by rw [Nat.mul_sub, Nat.mul_one]
        exact Nat.le_trans (Nat.mul_le_mul_left (3 ^ k) hc) (Nat.le_of_eq h2)
      have hX : 3 ^ k ≤ 3 ^ k * 2 ^ k := Nat.le_mul_of_pos_right (3 ^ k) (Nat.pow_pos (by decide : 0 < 2))
      have hlt := my16_bound_aux s.w (3 ^ k) s.C (3 ^ k * 2 ^ k) s.hw h1 (Nat.pow_pos (by decide : 0 < 3)) hX
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).2 hlt⟩

-- LABEL: RESTATEMENT of MY16 `my16_mass_eq` (definitional)
theorem my16_mass_eq (k : Nat) (s : My16State k) : s.mass k = s.C + 2 ^ k * s.w := rfl

-- LABEL: RESTATEMENT of MY16 `my16Rot2_C`, `my16Rot2_w` (definitional)
theorem my16Rot2_C (k : Nat) (s : My16State k) : (my16Rot2 k s).C = s.mass k / 3 ^ k := rfl
-- LABEL: RESTATEMENT of MY16 `my16Rot2_C`, `my16Rot2_w` (definitional)
theorem my16Rot2_w (k : Nat) (s : My16State k) : (my16Rot2 k s).w = s.mass k % 3 ^ k := rfl
-- LABEL: RESTATEMENT of MY16 `my16Rot3_C`, `my16Rot3_w` (definitional)
theorem my16Rot3_C (k : Nat) (s : My16State k) : (my16Rot3 k s).C = (s.w + 3 ^ k * s.C) % 2 ^ k := rfl
-- LABEL: RESTATEMENT of MY16 `my16Rot3_C`, `my16Rot3_w` (definitional)
theorem my16Rot3_w (k : Nat) (s : My16State k) : (my16Rot3 k s).w = (s.w + 3 ^ k * s.C) / 2 ^ k := rfl

/-- **THE RE-COORDINATE LAW** `C + B·w = e + M·C′` at every scale. -/
-- LABEL: RESTATEMENT of MY16 `my16_recoordinate` (same proof)
theorem op114_n5_recoordinate (k : Nat) (s : My16State k) :
    s.C + 2 ^ k * s.w = (my16Rot2 k s).w + 3 ^ k * (my16Rot2 k s).C := by
  rw [my16Rot2_w, my16Rot2_C, my16_mass_eq]
  exact (Nat.mod_add_div _ _).symm

-- LABEL: NEW (verbatim copy of MY16 `my16_shift_aux`)
theorem my16_shift_aux (x y e c : Nat) (hxy : 0 < x * y) :
    x * (e + y * c) = (c + x * e) + (x * y - 1) * c := by
  rw [Nat.mul_add, Nat.sub_mul, Nat.one_mul, ← Nat.mul_assoc]
  have hc : c ≤ x * y * c := Nat.le_mul_of_pos_left c hxy
  obtain ⟨F, hF⟩ : ∃ F, x * y * c = F := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, x * e = D := ⟨_, rfl⟩
  rw [hF] at hc
  rw [hF, hD]
  omega

/-- **CONSERVATION (mass rotation)**: the re-coordinate multiplies the mass by `2^k` up to a multiple of `6^k − 1`:
`m′ ≡ 2^k·m (mod 6^k − 1)`.  The mass is NOT an invariant of the re-coordinate. -/
-- LABEL: RESTATEMENT of MY16 `my16_rot2_mass` (same proof)
theorem op114_n5_rot2_mass (k : Nat) (s : My16State k) :
    2 ^ k * s.mass k = (my16Rot2 k s).mass k + (6 ^ k - 1) * (s.mass k / 3 ^ k) := by
  have h := my16_shift_aux (2 ^ k) (3 ^ k) (s.mass k % 3 ^ k) (s.mass k / 3 ^ k)
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 3)))
  rw [Nat.mod_add_div] at h
  have hm : (my16Rot2 k s).mass k = s.mass k / 3 ^ k + 2 ^ k * (s.mass k % 3 ^ k) := rfl
  rw [gst_three_world_factor_rawS k, hm]
  exact h

/-- **RETURN TRANSFER (re-coordinate)**: the inverse re-coordinate after the re-coordinate returns the mass. -/
-- LABEL: NEW (MY16 `my16Rot2`, `my16Rot3`; core Nat arithmetic only)
theorem op114_n5_rot3_return (k : Nat) (s : My16State k) :
    (my16Rot3 k (my16Rot2 k s)).mass k = s.mass k := by
  have h1 : (my16Rot3 k (my16Rot2 k s)).mass k
      = ((my16Rot2 k s).w + 3 ^ k * (my16Rot2 k s).C) % 2 ^ k
          + 2 ^ k * (((my16Rot2 k s).w + 3 ^ k * (my16Rot2 k s).C) / 2 ^ k) := rfl
  have h2 : (my16Rot2 k s).w + 3 ^ k * (my16Rot2 k s).C = s.mass k := by
    show s.mass k % 3 ^ k + 3 ^ k * (s.mass k / 3 ^ k) = s.mass k
    exact Nat.mod_add_div _ _
  rw [h1, h2, Nat.mod_add_div]

#print axioms op114_n5_mirror_fixes_survive
#print axioms op114_n5_mirror_exchanges
#print axioms op114_n5_mirror_return_event
#print axioms op114_n5_pi_energy
#print axioms op114_n5_pi_return
#print axioms op114_n5_pi_fixes_survive
#print axioms op114_n5_rot_algebra
#print axioms op114_n5_chart_exponent
#print axioms op114_n5_chart_exponent_rot
#print axioms op114_n5_parent_digit_power
#print axioms op114_n5_parent_carry_power
#print axioms op114_n5_parent_digit_lt_three
#print axioms op114_n5_parent_carry_lt_four
#print axioms op114_n5_rot_parent_digit
#print axioms op114_n5_rot_parent_carry
#print axioms op114_n5_residue_carry_below
#print axioms op114_n5_rot_cells_below
#print axioms op114_n5_rot_return_cell
#print axioms op114_n5_rot_zero
#print axioms op114_n5_omega_survive_iff
#print axioms op114_n5_rot_survive_iff
#print axioms op114_n5_event_create_of
#print axioms op114_n5_event_destroy_of
#print axioms op114_n5_rot_sheet_zero
#print axioms op114_n5_rot_sheet_signed
#print axioms op114_n5_survive_iff_gate
#print axioms op114_n5_bad_trace_iff_no_survive
#print axioms op114_n5_bad_trace_mirror_image
#print axioms op114_n5_survive_not_invariant
#print axioms op114_n5_bad_trace_rot_exit
#print axioms op114_n5_bad_not_invariant
#print axioms op114_n5_signed_index_stays_bad
#print axioms my16_six_eq_product
#print axioms my16_bound_aux
#print axioms my16_mass_lt
#print axioms my16_recoordinate_raw
#print axioms my16_mass_eq
#print axioms my16Rot2_C
#print axioms my16Rot2_w
#print axioms my16Rot3_C
#print axioms my16Rot3_w
#print axioms op114_n5_recoordinate
#print axioms my16_shift_aux
#print axioms op114_n5_rot2_mass
#print axioms op114_n5_rot3_return
