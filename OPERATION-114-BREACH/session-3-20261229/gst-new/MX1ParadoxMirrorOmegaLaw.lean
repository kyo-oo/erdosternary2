import ErdosTernary2
import S1NavigationParadox
import S2MirrorLaw
import PBDivisionBTransformationLaw
import PGDivisionGNavigationLaw
import PHDivisionHDeterminantLaw
import PADivisionAForcingLaw

/-!
# Operation 114, seat MX1 (alien builder): THE PARADOX–MIRROR Ω∞ LAW (Boss's unexecuted move 1)

modules/0037_docs_GST_OMEGA_PARADOX_MIRROR_LEAN_SURGERY_PLAN.md L506-512 ("paradox space + mirror alternative space
+ Ω∞ wave recurrence → active mirror-fixed intersection"; the proposed name `gst_paradox_active_fixed`, never built) and
modules/0038_docs_GST_PARADOX_MIRROR_OMEGA_CLOSURE.md L163-167 (the mirror alternative edge is the inverse edge),
L220-225 (ACTIVE ∧ mirror-fixed ↔ SURVIVE).  Repository mathematics only: the monolith ErdosTernary2.lean (GSTOmegaState,
gstOmegaStep, gstOmega, GSTOmegaEvent, gstOmegaEventOfState, the cardinal mirror, GSTOmegaGatePolynomial, the Paradox
energy / future / past / transfer, line numbers below) and the kernel-checked law modules S1, S2, PB, PG, PH, PA.
Line numbers of the ingredients are in operation-114/reports/MX1.md.

The three "spaces" of the plan are NOT new data here: on the canonical Ω∞ orbit `gstOmega s k m` they are theorems --
the paradox space (conserved energy `1 + FUTURE + PAST`, the quantum moving FUTURE → PAST), the mirror alternative
space (PB's signed mirror cell, the inverse edge) and the wave recurrence (the universal equation).  What is NOT a
theorem is the INTERSECTION with the active mirror-fixed sector: it is the hypothesis `hMeet` of the law below
(§8), and §7 shows why (a Cantorian exponent forces an orbit that never meets it).  Nothing is baked into a
definition: every `mx1_` name below is a theorem, except the explicit sum `mx1_orbitQuantumSum`.
Tactics: exact, intro, rw (projection / lemma instances only), unfold (repository definitions), cases, omega, decide
on closed numerals, rfl.  No sorry / admit / axiom / native_decide / set_option.  No Mathlib tactic.
-/

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
open GSTClimbInfiniteFamily (CantorianPower)

/-! ## 0. The 12-cell lattice: the forward edge and its inverse (core `Nat` arithmetic) -/

/-- On the lattice `C < 4`, `d < 3` the output digit of a digit-two cell is two exactly for the NULL carry `0` and the
GST+ carry `3` (the Happy cells). -/
theorem mx1_output_two_iff_carry_zero_or_three (C d : Nat) (hC : C < 4) (hd : d = 2) :
    gstOutputDigit C d = 2 ↔ C = 0 ∨ C = 3 := by
  unfold gstOutputDigit
  omega

/-- **INVERSE EDGE, injectivity.**  The forward edge `(C, d) ↦ (gstOutputDigit, gstStepCarry)` is injective on the
12 cells: the output state `(e, C')` determines the input cell (P38 L163-165). -/
theorem mx1_edge_injective (C d C' d' : Nat) (hC : C < 4) (hd : d < 3) (hC' : C' < 4) (hd' : d' < 3)
    (h1 : gstStepCarry C d = gstStepCarry C' d') (h2 : gstOutputDigit C d = gstOutputDigit C' d') :
    C = C' ∧ d = d' := by
  unfold gstStepCarry at h1
  unfold gstOutputDigit at h2
  omega

/-- **INVERSE EDGE, surjectivity.**  Every output state `(e, C')` of the lattice (`e < 3`, `C' < 4`) is reached by
exactly one cell, `((3·C' + e) % 4, (3·C' + e) / 4)`, so the 12 cells map bijectively onto the 12 output states. -/
theorem mx1_edge_surjective (e C' : Nat) (he : e < 3) (hC' : C' < 4) :
    (3 * C' + e) % 4 < 4 ∧ (3 * C' + e) / 4 < 3 ∧
      gstOutputDigit ((3 * C' + e) % 4) ((3 * C' + e) / 4) = e ∧
      gstStepCarry ((3 * C' + e) % 4) ((3 * C' + e) / 4) = C' := by
  unfold gstStepCarry gstOutputDigit
  omega

/-! ## 1. The sector identity: active mirror-fixed = SURVIVE = Happy Gate = gate polynomial zero -/

/-- **SECTOR IDENTITY, Happy Gate form.**  On any Ω state inside the lattice, SURVIVE is exactly the repository's
Happy cell `HappyCell (parentCarry, parentDigit)` (GSTU2DEventTransport.lean L10). -/
theorem mx1_survive_iff_happy_cell (w : GSTOmegaState) (hC : w.parentCarry < 4) :
    gstOmegaEventOfState w = GSTOmegaEvent.survive ↔ HappyCell w.parentCarry w.parentDigit := by
  rw [gst_omega_event_survive_iff_raw]
  unfold HappyCell
  constructor
  · intro h
    exact ⟨h.1, (mx1_output_two_iff_carry_zero_or_three w.parentCarry w.parentDigit hC h.1).mp h.2⟩
  · intro h
    exact ⟨h.1, (mx1_output_two_iff_carry_zero_or_three w.parentCarry w.parentDigit hC h.1).mpr h.2⟩

/-- **SECTOR IDENTITY (the law's first part, state form): the active mirror-fixed sector of an Ω state is exactly its
Happy Gate sector.**  L8083 (ACTIVE ∧ mirror-fixed ↔ SURVIVE) × the identity above. -/
theorem mx1_active_fixed_iff_happy_cell (w : GSTOmegaState) (hC : w.parentCarry < 4) :
    (gstOmegaEventOfState w).Active ∧ (gstOmegaEventOfState w).mirror = gstOmegaEventOfState w ↔
      HappyCell w.parentCarry w.parentDigit :=
  Iff.trans (gst_omega_active_mirror_fixed_iff_survive (gstOmegaEventOfState w))
    (mx1_survive_iff_happy_cell w hC)

/-- **SECTOR IDENTITY, gate-polynomial form:** the active mirror-fixed sector is the zero set of the repository's Ω∞
collision polynomial (L6939), i.e. the orbit's `GSTOmegaZeroSet`. -/
theorem mx1_active_fixed_iff_gate_zero (w : GSTOmegaState) (hC : w.parentCarry < 4) :
    (gstOmegaEventOfState w).Active ∧ (gstOmegaEventOfState w).mirror = gstOmegaEventOfState w ↔
      GSTOmegaGatePolynomial w = 0 :=
  Iff.trans (mx1_active_fixed_iff_happy_cell w hC) (Iff.symm (gst_omega_gate_polynomial_zero_iff w))

/-- **SECTOR IDENTITY, cell-mass form (S2 law 1 × the above):** the active mirror-fixed sector is the set of cells of
mass 8 or 11. -/
theorem mx1_active_fixed_iff_mass (w : GSTOmegaState) (hC : w.parentCarry < 4) (hd : w.parentDigit < 3) :
    (gstOmegaEventOfState w).Active ∧ (gstOmegaEventOfState w).mirror = gstOmegaEventOfState w ↔
      (gstCellMassV2S w.parentCarry w.parentDigit = 8 ∨ gstCellMassV2S w.parentCarry w.parentDigit = 11) :=
  gst_mirror_fixed_event_is_survive_mass_cellV2S w hC hd (gst_omega_parent_output_digit_eq_cell_outputV2S w)

/-- **THE FREE SECTOR in digits:** an active mirror-moving event is a CREATE (digit ≠ 2, energy step 2) or a DESTROY
(digit 2, energy step ≠ 2) -- the mirror pair CREATE ↔ DESTROY (L8087 × S2's raw classifications). -/
theorem mx1_free_iff_raw (w : GSTOmegaState) :
    (gstOmegaEventOfState w).Active ∧ (gstOmegaEventOfState w).mirror ≠ gstOmegaEventOfState w ↔
      ((w.parentDigit ≠ 2 ∧ gstOmegaParentOutputDigit w = 2) ∨
        (w.parentDigit = 2 ∧ gstOmegaParentOutputDigit w ≠ 2)) := by
  rw [gst_omega_active_nonfixed_iff_create_or_destroy, gst_omega_event_create_iff_raw,
    gst_omega_event_destroy_iff_raw]

/-- A digit-two cell is SURVIVE or DESTROY (the `d = 2` branch of the classifier L8034). -/
theorem mx1_digit_two_event (w : GSTOmegaState) (hd : w.parentDigit = 2) :
    gstOmegaEventOfState w = GSTOmegaEvent.survive ∨ gstOmegaEventOfState w = GSTOmegaEvent.destroy := by
  rw [gst_omega_event_of_state_eq_if, if_pos hd]
  apply Decidable.byCases (p := gstOmegaParentOutputDigit w = 2)
  · intro he
    rw [if_pos he]
    exact Or.inl rfl
  · intro he
    rw [if_neg he]
    exact Or.inr rfl

/-- The event of a state depends on its parent cell only. -/
theorem mx1_event_congr (w v : GSTOmegaState) (hd : w.parentDigit = v.parentDigit)
    (hC : w.parentCarry = v.parentCarry) : gstOmegaEventOfState w = gstOmegaEventOfState v := by
  rw [gst_omega_event_of_state_eq_if, gst_omega_event_of_state_eq_if]
  unfold gstOmegaParentOutputDigit
  rw [hd, hC]

/-! ## 2. The law's first part on the Ω∞ orbit -/

/-- The orbit's parent digit is a ternary digit. -/
theorem mx1_orbit_digit_lt_three (s k m j : Nat) : (gstOmega s k m j).parentDigit < 3 :=
  gstDigit_lt_three _ _

/-- `gstAffineMulCarry` at depth 0 is the injected carry. -/
theorem mx1_affine_carry_zero (A z T : Nat) : gstAffineMulCarry A z T 0 = z := by
  unfold gstAffineMulCarry
  rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero, Nat.div_one]

/-- The orbit's parent carry lies in the 12-cell lattice: at rows `k + j ≥ 1` through the repository's parent
projection (L6925) and the carry bound (L4889); at `k = j = 0` by computation (the injected carry is 0). -/
theorem mx1_orbit_carry_lt_four (s k m j : Nat) (hs : 1 ≤ s) : (gstOmega s k m j).parentCarry < 4 := by
  cases Nat.eq_zero_or_pos (k + j) with
  | inl h0 =>
    have hk0 : k = 0 := by omega
    have hj0 : j = 0 := by omega
    rw [hk0, hj0]
    have hzero : (gstOmega s 0 m 0).parentCarry = 0 := by
      rw [show (gstOmega s 0 m 0).parentCarry =
          gstAffineMulCarry 4 (4 * (c s % 3^0) / 3^0) (c s / 3^0 + 4^(3^s) * gstNavigationConstant (s + 0) m) 0 from rfl,
        mx1_affine_carry_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.zero_div]
    omega
  | inr h1 =>
    rw [← (gst_omega_parent_projection s k m j hs).2]
    exact gstCarry_lt_four _ _ h1

/-- **FIRST PART OF THE LAW (orbit form): on the Ω∞ orbit the active mirror-fixed sector is exactly the Happy Gate
sector.** -/
theorem mx1_orbit_active_fixed_iff_happy_cell (s k m j : Nat) (hs : 1 ≤ s) :
    (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j ↔
      HappyCell (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit :=
  mx1_active_fixed_iff_happy_cell (gstOmega s k m j) (mx1_orbit_carry_lt_four s k m j hs)

/-- **Orbit form, gate polynomial:** the active mirror-fixed sector is the zero set of the Ω∞ collision polynomial. -/
theorem mx1_orbit_active_fixed_iff_gate_zero (s k m j : Nat) (hs : 1 ≤ s) :
    (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j ↔
      GSTOmegaGatePolynomial (gstOmega s k m j) = 0 :=
  mx1_active_fixed_iff_gate_zero (gstOmega s k m j) (mx1_orbit_carry_lt_four s k m j hs)

/-- **The bad space in event language:** the repository's infinite bad Ω∞ trace (L7035) is exactly the orbit with no
SURVIVE row; by the sector identity it is also exactly the orbit that never meets its active mirror-fixed sector. -/
theorem mx1_bad_trace_iff_no_survive (s k m : Nat) (hs : 1 ≤ s) :
    GSTOmegaInfiniteBadTrace s k m ↔ ∀ j, gstOmegaEvent s k m j ≠ GSTOmegaEvent.survive := by
  constructor
  · intro hBad j hsurv
    exact hBad j ((mx1_orbit_active_fixed_iff_gate_zero s k m j hs).mp
      ((gst_omega_active_mirror_fixed_iff_survive _).mpr hsurv))
  · intro h j
    have hne : GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0 := fun h0 =>
      h j ((gst_omega_active_mirror_fixed_iff_survive _).mp
        ((mx1_orbit_active_fixed_iff_gate_zero s k m j hs).mpr h0))
    exact hne

/-- **The bad space in mirror language (constructive):** on a bad orbit every active event is a free mirror pair
(CREATE or DESTROY); nothing active is mirror-fixed. -/
theorem mx1_bad_trace_active_is_free (s k m : Nat) (hs : 1 ≤ s)
    (hBad : GSTOmegaInfiniteBadTrace s k m) (j : Nat) (hAct : (gstOmegaEvent s k m j).Active) :
    gstOmegaEvent s k m j = GSTOmegaEvent.create ∨ gstOmegaEvent s k m j = GSTOmegaEvent.destroy := by
  have hne : GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0 := hBad j
  have hfree : (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror ≠ gstOmegaEvent s k m j :=
    ⟨hAct, fun hfix => hne ((mx1_orbit_active_fixed_iff_gate_zero s k m j hs).mp ⟨hAct, hfix⟩)⟩
  exact (gst_omega_active_nonfixed_iff_create_or_destroy _).mp hfree

/-- The monolith's two spellings of the digit and of the carry (L4769/L8993, L4766/L8991) are the same functions. -/
theorem mx1_gstDigit_eq_gstDigitS (R p : Nat) : gstDigit R p = gstDigitS R p := rfl
theorem mx1_gstCarry_eq_gstCarryS (R p : Nat) : gstCarry R p = gstCarryS R p := rfl

/-- The forward carry law at every row, including row 0 (the monolith's L4882 needs `1 ≤ p`). -/
theorem mx1_carry_forward_zero (R : Nat) : gstCarry R (0+1) = gstStepCarry (gstCarry R 0) (gstDigit R 0) := by
  unfold gstCarry gstStepCarry gstDigit
  rw [Nat.pow_zero]
  omega

theorem mx1_carry_forward (R p : Nat) : gstCarry R (p+1) = gstStepCarry (gstCarry R p) (gstDigit R p) := by
  cases p with
  | zero => exact mx1_carry_forward_zero R
  | succ p => exact gstCarry_forward_exact R (p+1) (by omega)

/-- **CARRY BRIDGE (every origin).**  The carry of the Navigation Constant `Nav(s,b)` at row `j` is the carry of the
power `4^(3^s·b)` at row `s + 1 + j`.  (The monolith's `gst_navigation_carry_shift` L6067 carries the hypothesis
`b % 3 ≠ 0`; here the base case is read off the decomposition `4^(3^s·b) = 1 + 3^(s+1)·Nav(s,b)`, which needs only
`s ≥ 1`, and the step is the forward carry law on both sides.) -/
theorem mx1_navigation_carry_bridge (s b j : Nat) (hs : 1 ≤ s) :
    gstCarry (4^(3^s * b)) (s + 1 + j) = gstCarry (gstNavigationConstant s b) j := by
  induction j with
  | zero =>
    unfold gstCarry
    rw [Nat.add_zero, gst_navigation_decomposition s b hs, Nat.add_mul_mod_self_left]
    have hpow : 3^(s+1) = 3^s * 3 := Nat.pow_succ 3 s
    have h3 : 0 < 3^s := Nat.pow_pos (by decide : 0 < 3)
    have hlt : 1 < 3^(s+1) := by
      rw [hpow]
      exact Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_mul_of_pos_left 3 h3)
    have h3s : 3 ≤ 3^s := by
      rw [← Nat.pow_one 3]
      exact Nat.pow_le_pow_right (by decide : 0 < 3) hs
    have h4 : 4 < 3^(s+1) := by
      rw [hpow]
      exact Nat.lt_of_lt_of_le (by decide : 4 < 3 * 3) (Nat.mul_le_mul_right 3 h3s)
    rw [Nat.mod_eq_of_lt hlt, Nat.mul_one, Nat.div_eq_of_lt h4, Nat.pow_zero, Nat.mod_one, Nat.mul_zero,
      Nat.zero_div]
  | succ j ih =>
    show gstCarry (4^(3^s * b)) (s + 1 + j + 1) = gstCarry (gstNavigationConstant s b) (j + 1)
    have hP := mx1_carry_forward (4^(3^s * b)) (s + 1 + j)
    have hN := mx1_carry_forward (gstNavigationConstant s b) j
    have hd : gstDigit (4^(3^s * b)) (s + 1 + j) = gstDigit (gstNavigationConstant s b) j := by
      rw [mx1_gstDigit_eq_gstDigitS, mx1_gstDigit_eq_gstDigitS, op114_s4_navigation_digit_is_power_digit s b j]
      congr 1
      omega
    rw [hP, hN, hd, ih]

/-- **The orbit's parent wave is the physical wave of the power** `4^(3^s·(1 + 3^k·m))` at the rows
`s + (k + j) + 1` (the parent projection L6925 × the digit bridge S4 L20 × the carry bridge above). -/
theorem mx1_orbit_parent_is_physical_cell (s k m j : Nat) (hs : 1 ≤ s) :
    (gstOmega s k m j).parentDigit = gstDigitS (4^(3^s * (1 + 3^k * m))) (s + (k + j) + 1) ∧
      (gstOmega s k m j).parentCarry = gstCarryS (4^(3^s * (1 + 3^k * m))) (s + (k + j) + 1) := by
  have hrow : s + 1 + (k + j) = s + (k + j) + 1 := by omega
  constructor
  · calc (gstOmega s k m j).parentDigit = gstDigit (gstNavigationConstant s (1 + 3^k * m)) (k + j) :=
          (gst_omega_parent_projection s k m j hs).1.symm
      _ = gstDigitS (gstNavigationConstant s (1 + 3^k * m)) (k + j) := mx1_gstDigit_eq_gstDigitS _ _
      _ = gstDigitS (4^(3^s * (1 + 3^k * m))) (s + (k + j) + 1) :=
          op114_s4_navigation_digit_is_power_digit s (1 + 3^k * m) (k + j)
  · calc (gstOmega s k m j).parentCarry = gstCarry (gstNavigationConstant s (1 + 3^k * m)) (k + j) :=
          (gst_omega_parent_projection s k m j hs).2.symm
      _ = gstCarry (4^(3^s * (1 + 3^k * m))) (s + 1 + (k + j)) :=
          (mx1_navigation_carry_bridge s (1 + 3^k * m) (k + j) hs).symm
      _ = gstCarryS (4^(3^s * (1 + 3^k * m))) (s + (k + j) + 1) :=
          (congrArg (gstCarry (4^(3^s * (1 + 3^k * m)))) hrow).trans (mx1_gstCarry_eq_gstCarryS _ _)

/-! ## 3. The mirror is the inverse edge (CREATE ↔ DESTROY, SURVIVE fixed) -/

/-- **INVERSE EDGE, mirror form:** the signed mirror cell (PB L90) reads the edge backwards -- its position digit is
the energy-step digit of the cell and its energy-step digit is the cell's position digit. -/
theorem mx1_mirror_cell_inverse_edge (w : GSTOmegaState) :
    (pbMirrorCell w).parentDigit = gstOmegaParentOutputDigit w ∧
      gstOmegaParentOutputDigit (pbMirrorCell w) = w.parentDigit % 3 := by
  refine ⟨pbMirrorCell_parentDigit w, ?_⟩
  rw [pbMirrorCell_output, pb_output_digit_eq]
  unfold gstOutputDigit
  omega

/-- **INVERSE EDGE on the orbit:** the mirror image of an orbit state carries the mirrored event (CREATE ↔ DESTROY,
SURVIVE fixed) and mirroring twice returns the original event (PB L116, L185). -/
theorem mx1_orbit_mirror_inverse_edge (s k m j : Nat) :
    gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j)) = (gstOmegaEvent s k m j).mirror ∧
      gstOmegaEventOfState (pbMirrorCell (pbMirrorCell (gstOmega s k m j))) = gstOmegaEvent s k m j :=
  ⟨pbMirrorCell_event (gstOmega s k m j) (mx1_orbit_digit_lt_three s k m j),
    pbMirrorCell_returns_event (gstOmega s k m j) (mx1_orbit_digit_lt_three s k m j)⟩

/-- The mirror of a CREATE state is a DESTROY state and conversely; SURVIVE and the inactive class are fixed (S2 × PB,
PG L243). -/
theorem mx1_mirror_exchange_iff (w : GSTOmegaState) (hd : w.parentDigit < 3) :
    (gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.destroy ↔
        gstOmegaEventOfState w = GSTOmegaEvent.create) ∧
      (gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.create ↔
        gstOmegaEventOfState w = GSTOmegaEvent.destroy) ∧
      (gstOmegaEventOfState (pbMirrorCell w) = GSTOmegaEvent.survive ↔
        gstOmegaEventOfState w = GSTOmegaEvent.survive) :=
  let h := pg_signed_mirror_return_iff w hd
  ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The mirror cell depends on the parent cell only. -/
theorem mx1_mirror_cell_congr (w v : GSTOmegaState) (hd : w.parentDigit = v.parentDigit)
    (hC : w.parentCarry = v.parentCarry) :
    (pbMirrorCell w).parentCarry = (pbMirrorCell v).parentCarry ∧
      (pbMirrorCell w).parentDigit = (pbMirrorCell v).parentDigit := by
  rw [pbMirrorCell_parentCarry, pbMirrorCell_parentCarry, hC, pbMirrorCell_parentDigit,
    pbMirrorCell_parentDigit, gst_omega_parent_output_digit_eq_cell_outputV2S,
    gst_omega_parent_output_digit_eq_cell_outputV2S, hC, hd]
  exact ⟨rfl, rfl⟩

/-! ## 4. The Paradox space: the quantum moves FUTURE → PAST by one transfer per Ω step, without loss -/

/-- The orbit carries the child Navigation state's Paradox energy, split into origin, future and past (L8283). -/
theorem mx1_orbit_energy_split (s k m j : Nat) :
    (gstOmega s k m j).paradoxEnergy =
      gstParadoxOrigin + gstParadoxFuture (s+k) (gstNavigationConstant (s+k) m) j +
        gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) j :=
  gst_infinite_paradox_energy_split (s+k) (gstNavigationConstant (s+k) m) j

/-- **CONSERVATION ALONG THE ORBIT:** the Ω step keeps the Paradox energy (the universal equation L6887 × the step
L6857). -/
theorem mx1_orbit_energy_conserved (s k m j : Nat) :
    (gstOmega s k m (j+1)).paradoxEnergy = (gstOmega s k m j).paradoxEnergy := by
  rw [gst_omega_universal_equation s k m j]
  rfl

/-- **THE QUANTUM OF STEP j** is `3^(s+k+1+j)` times the child digit of the orbit state. -/
theorem mx1_orbit_transfer_eq (s k m j : Nat) :
    gstParadoxTransfer (s+k) (gstNavigationConstant (s+k) m) j =
      3^(s+k+1+j) * (gstOmega s k m j).childDigit :=
  rfl

/-- **THE QUANTUM MOVES FUTURE → PAST (one Ω step):** the same quantum `gstParadoxTransfer` leaves FUTURE and enters
PAST (L8359, read on the orbit). -/
theorem mx1_orbit_quantum_step (s k m j : Nat) :
    gstParadoxFuture (s+k) (gstNavigationConstant (s+k) m) j =
        gstParadoxFuture (s+k) (gstNavigationConstant (s+k) m) (j+1) +
          gstParadoxTransfer (s+k) (gstNavigationConstant (s+k) m) j ∧
      gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) (j+1) =
        gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) j +
          gstParadoxTransfer (s+k) (gstNavigationConstant (s+k) m) j :=
  gst_paradox_transfer_exact (s+k) (gstNavigationConstant (s+k) m) j

/-- **NO LOSS:** FUTURE + PAST is unchanged by the step (the origin is untouched). -/
theorem mx1_orbit_no_loss (s k m j : Nat) :
    gstParadoxFuture (s+k) (gstNavigationConstant (s+k) m) j +
        gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) j =
      gstParadoxFuture (s+k) (gstNavigationConstant (s+k) m) (j+1) +
        gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) (j+1) := by
  have h := mx1_orbit_quantum_step s k m j
  omega

/-- The quantum moved over `N` consecutive Ω steps starting at step `j` (an explicit sum, not a conclusion). -/
def mx1_orbitQuantumSum (s k m j N : Nat) : Nat :=
  match N with
  | 0 => 0
  | N+1 => mx1_orbitQuantumSum s k m j N + gstParadoxTransfer (s+k) (gstNavigationConstant (s+k) m) (j + N)

/-- **ACCUMULATION:** after `N` Ω steps FUTURE has lost, and PAST has gained, exactly the sum of the N quanta. -/
theorem mx1_orbit_quantum_sum (s k m j N : Nat) :
    gstParadoxFuture (s+k) (gstNavigationConstant (s+k) m) j =
        gstParadoxFuture (s+k) (gstNavigationConstant (s+k) m) (j+N) + mx1_orbitQuantumSum s k m j N ∧
      gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) (j+N) =
        gstParadoxPast (s+k) (gstNavigationConstant (s+k) m) j + mx1_orbitQuantumSum s k m j N := by
  induction N with
  | zero => exact ⟨rfl, rfl⟩
  | succ N ih =>
    have hstep := mx1_orbit_quantum_step s k m (j + N)
    have hsum : mx1_orbitQuantumSum s k m j (N+1) =
        mx1_orbitQuantumSum s k m j N +
          gstParadoxTransfer (s+k) (gstNavigationConstant (s+k) m) (j + N) := rfl
    have hrow : j + (N + 1) = j + N + 1 := rfl
    rw [hsum, hrow]
    have h1 := ih.1
    have h2 := ih.2
    have h3 := hstep.1
    have h4 := hstep.2
    omega

/-- The quantum in units of `3^(t+1+j)`: it is the ternary digit of the Navigation state. -/
theorem mx1_transfer_units (t T j : Nat) : gstParadoxTransfer t T j = 3^(t+1+j) * gstDigit T j := rfl

/-- The quantum is positive exactly at the rows whose digit is not zero. -/
theorem mx1_transfer_pos_iff (t T j : Nat) : 0 < gstParadoxTransfer t T j ↔ gstDigit T j ≠ 0 := by
  rw [mx1_transfer_units]
  constructor
  · intro h hd0
    rw [hd0, Nat.mul_zero] at h
    exact absurd h (Nat.not_lt_zero _)
  · intro hd
    exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) (Nat.pos_of_ne_zero hd)

/-- At a digit-two row the quantum is exactly two units. -/
theorem mx1_transfer_two_units (t T j : Nat) (hd : gstDigit T j = 2) :
    gstParadoxTransfer t T j = 2 * 3^(t+1+j) := by
  rw [mx1_transfer_units, hd]
  exact Nat.mul_comm _ _

/-- **S1 × TRANSFER: the quantum entering PAST is the increment of the perfect-power residue of the exponent prefix.**
With `R_j := 4^(3^t·(m % 3^j)) % 3^(t+1+j)` (S1's Paradox-Past law): `R_(j+1) = R_j + quantum_j`. -/
theorem mx1_quantum_is_residue_increment (t m j : Nat) (ht : 1 ≤ t) :
    4^(3^t * (m % 3^(j+1))) % 3^(t+1+(j+1)) =
      4^(3^t * (m % 3^j)) % 3^(t+1+j) +
        gstParadoxTransfer t (gstNavigationConstant t m) j := by
  have h1 := op114_s1_paradox_past_navigation_power_residueS t m j ht
  have h2 := op114_s1_paradox_past_navigation_power_residueS t m (j+1) ht
  have h3 := gst_paradox_past_transfer t (gstNavigationConstant t m) j
  omega

/-- **PG × ORBIT: the parent origin energy is the block `4^(3^s)` times the orbit's Paradox energy** (the orbit carries
the child origin `4^(3^(s+k)·m)`), at every depth `K` (PG L189). -/
theorem mx1_orbit_energy_transport (s k m K j : Nat) (hs : 1 ≤ s) :
    gstInfiniteParadoxEnergy s (gstNavigationConstant s (1 + 3^k * m)) K =
      4^(3^s) * (gstOmega s k m j).paradoxEnergy :=
  pg_energy_transport s k m K j hs

/-- **MIRROR × PARADOX:** the signed mirror alternative edge carries the same Paradox energy and the same child cell,
hence the same quantum `3^(t+1+j) · childDigit` moves FUTURE → PAST on the mirror image. -/
theorem mx1_mirror_keeps_energy_and_quantum (w : GSTOmegaState) :
    (pbMirrorCell w).paradoxEnergy = w.paradoxEnergy ∧ (pbMirrorCell w).childDigit = w.childDigit ∧
      (pbMirrorCell w).childCarry = w.childCarry :=
  ⟨rfl, rfl, rfl⟩

/-! ## 5. PH × the mirror at the exit row: the determinant parity reads the event of the mirror image -/

/-- The seven-axis bridge and the monolith read the same physical cell. -/
theorem mx1_digit3_eq_gstDigitS (R p : Nat) : digit3 R p = gstDigitS R p := rfl
theorem mx1_carry4_eq_gstCarryS (R p : Nat) : carry4 R p = gstCarryS R p := rfl

/-- The determinant of a cell against itself is zero (PH's cell determinant L25). -/
theorem mx1_cellDet_self (C d : Nat) : op114_ph_cellDet C d C d = 0 :=
  (congrArg (fun x => ((C:Int) * (d:Int)) - x) (Int.mul_comm (d:Int) (C:Int))).trans (Int.sub_self _)

/-- The determinant of the DESTROY exit cell `(1, 2)` against its mirror image, the CREATE cell `(2, 0)`, is `-4`. -/
theorem mx1_cellDet_one_two_two_zero : op114_ph_cellDet 1 2 2 0 = -4 := by
  unfold op114_ph_cellDet
  decide

/-- **PH LAW 5 × THE SECTOR IDENTITY (physical exit row).**  If the first digit two of `R` is at row `p + 2`, the
parity of the row determinant of the last quiet pair decides the event of the physical exit cell: even (`0` or `2`)
is SURVIVE, odd (`-1` or `1`) is DESTROY; the exit row is never CREATE and never inactive. -/
theorem mx1_exit_event_of_det (R p E : Nat) (hf : digit3 R (p+2) = 2)
    (hbelow : ∀ q, q < p+2 → digit3 R q ≠ 2) :
    ((op114_ph_rowDet R (p+1) = 0 ∨ op114_ph_rowDet R (p+1) = 2) ↔
        gstOmegaEventOfState (pbCell E R (p+2)) = GSTOmegaEvent.survive) ∧
      ((op114_ph_rowDet R (p+1) = -1 ∨ op114_ph_rowDet R (p+1) = 1) ↔
        gstOmegaEventOfState (pbCell E R (p+2)) = GSTOmegaEvent.destroy) ∧
      gstOmegaEventOfState (pbCell E R (p+2)) ≠ GSTOmegaEvent.create ∧
      gstOmegaEventOfState (pbCell E R (p+2)) ≠ GSTOmegaEvent.neither := by
  have hph := op114_ph_exit_det R p hf hbelow
  have hC : gstCarryS R (p+2) < 4 := gst_carryS_lt_four_allS _ _
  have hd : gstDigitS R (p+2) = 2 := hf
  have hcell : gstOmegaEventOfState (pbCell E R (p+2)) = GSTOmegaEvent.survive ↔
      HappyCell (gstCarryS R (p+2)) (gstDigitS R (p+2)) :=
    mx1_survive_iff_happy_cell (pbCell E R (p+2)) (by rw [pbCell_parentCarry]; exact hC)
  have hHappy : HappyCell (gstCarryS R (p+2)) (gstDigitS R (p+2)) ↔
      (op114_ph_rowDet R (p+1) = 0 ∨ op114_ph_rowDet R (p+1) = 2) := hph.2.2.2.1
  have hone : gstCarryS R (p+2) = 1 ↔
      (op114_ph_rowDet R (p+1) = -1 ∨ op114_ph_rowDet R (p+1) = 1) := hph.2.2.2.2
  have hne : gstOutputDigit (gstCarryS R (p+2)) (gstDigitS R (p+2)) ≠ 2 ↔
      gstCarryS R (p+2) ≠ 0 ∧ gstCarryS R (p+2) ≠ 3 := by
    unfold gstOutputDigit
    omega
  have hdes : gstOmegaEventOfState (pbCell E R (p+2)) = GSTOmegaEvent.destroy ↔
      gstCarryS R (p+2) ≠ 0 ∧ gstCarryS R (p+2) ≠ 3 := by
    rw [gst_omega_event_destroy_iff_raw, pbCell_parentDigit, pbCell_output, hne]
    exact Iff.intro (fun h => h.2) (fun h => ⟨hd, h⟩)
  refine ⟨Iff.trans (Iff.symm hHappy) (Iff.symm hcell), ?_, ?_, ?_⟩
  · constructor
    · intro hodd
      have h1 : gstCarryS R (p+2) = 1 := hone.mpr hodd
      exact hdes.mpr ⟨by omega, by omega⟩
    · intro hdestroy
      have hc := hdes.mp hdestroy
      have hnotH : ¬ HappyCell (gstCarryS R (p+2)) (gstDigitS R (p+2)) := by
        intro h
        unfold HappyCell at h
        cases h.2 with
        | inl h0 => exact hc.1 h0
        | inr h3 => exact hc.2 h3
      have hnotE : ¬ (op114_ph_rowDet R (p+1) = 0 ∨ op114_ph_rowDet R (p+1) = 2) := fun h => hnotH (hHappy.mpr h)
      cases hph.2.1 with
      | inl h => exact Or.inl h
      | inr h =>
        cases h with
        | inl h0 => exact absurd (Or.inl h0) hnotE
        | inr h =>
          cases h with
          | inl h1 => exact Or.inr h1
          | inr h2 => exact absurd (Or.inr h2) hnotE
  · intro hcreate
    have h := (gst_omega_event_create_iff_raw (pbCell E R (p+2))).mp hcreate
    rw [pbCell_parentDigit] at h
    exact h.1 hd
  · intro hneither
    have h := mx1_digit_two_event (pbCell E R (p+2)) (by rw [pbCell_parentDigit]; exact hd)
    cases h with
    | inl hsurv =>
      rw [hneither] at hsurv
      exact GSTOmegaEvent.noConfusion hsurv
    | inr hdes' =>
      rw [hneither] at hdes'
      exact GSTOmegaEvent.noConfusion hdes'

/-- **THE MIRROR IMAGE OFF THE DETERMINANT.**  At the physical exit row: if the determinant is even the exit cell is
the NULL Happy cell (carry 0), so its mirror image is itself and the event SURVIVE (mirror-fixed); if the determinant
is odd the exit carry is 1, so the event is DESTROY and its mirror image is the CREATE cell `(2, 0)`, the determinant
of the pair being `-4` (against `0` for the fixed SURVIVE pair). -/
theorem mx1_exit_mirror_event_of_det (R p E : Nat) (hf : digit3 R (p+2) = 2)
    (hbelow : ∀ q, q < p+2 → digit3 R q ≠ 2) :
    ((op114_ph_rowDet R (p+1) = 0 ∨ op114_ph_rowDet R (p+1) = 2) →
        gstCarryS R (p+2) = 0 ∧
        gstOmegaEventOfState (pbMirrorCell (pbCell E R (p+2))) = GSTOmegaEvent.survive ∧
        pbMirrorCell (pbCell E R (p+2)) = pbCell E R (p+2) ∧
        op114_ph_cellDet (pbCell E R (p+2)).parentCarry (pbCell E R (p+2)).parentDigit
          (pbMirrorCell (pbCell E R (p+2))).parentCarry (pbMirrorCell (pbCell E R (p+2))).parentDigit = 0) ∧
      ((op114_ph_rowDet R (p+1) = -1 ∨ op114_ph_rowDet R (p+1) = 1) →
        gstCarryS R (p+2) = 1 ∧
        gstOmegaEventOfState (pbMirrorCell (pbCell E R (p+2))) = GSTOmegaEvent.create ∧
        (pbMirrorCell (pbCell E R (p+2))).parentCarry = 2 ∧ (pbMirrorCell (pbCell E R (p+2))).parentDigit = 0 ∧
        op114_ph_cellDet (pbCell E R (p+2)).parentCarry (pbCell E R (p+2)).parentDigit
          (pbMirrorCell (pbCell E R (p+2))).parentCarry (pbMirrorCell (pbCell E R (p+2))).parentDigit = -4) := by
  have hph := op114_ph_exit_det R p hf hbelow
  have hC : gstCarryS R (p+2) < 4 := gst_carryS_lt_four_allS _ _
  have hC1 : carry4 R (p+2) ≤ 1 := (op114_pf_first_two_carry R (p+2) hf hbelow).1
  have hd : gstDigitS R (p+2) = 2 := hf
  have hev := (mx1_exit_event_of_det R p E hf hbelow).1
  have hodd := (mx1_exit_event_of_det R p E hf hbelow).2.1
  constructor
  · intro heven
    have hHappy : HappyCell (gstCarryS R (p+2)) (gstDigitS R (p+2)) := hph.2.2.2.1.mpr heven
    have h0 : gstCarryS R (p+2) = 0 := by
      unfold HappyCell at hHappy
      cases hHappy.2 with
      | inl h0 => exact h0
      | inr h3 => rw [mx1_carry4_eq_gstCarryS] at hC1; omega
    have hsurv : gstOmegaEventOfState (pbCell E R (p+2)) = GSTOmegaEvent.survive := hev.mp heven
    have hcell : (pbCell E R (p+2)).parentCarry = gstCarryS R (p+2) := pbCell_parentCarry E R (p+2)
    have hdig' : (pbCell E R (p+2)).parentDigit = 2 := by rw [pbCell_parentDigit]; exact hd
    have hdig : (pbCell E R (p+2)).parentDigit < 3 := by omega
    have hmC : (pbMirrorCell (pbCell E R (p+2))).parentCarry = (pbCell E R (p+2)).parentCarry := by
      rw [pbMirrorCell_parentCarry, hcell, h0]
    have hmD : (pbMirrorCell (pbCell E R (p+2))).parentDigit = (pbCell E R (p+2)).parentDigit := by
      rw [pbMirrorCell_parentDigit, pb_output_digit_eq, hcell, h0, hdig']
    have hinv : pbMirrorCell (pbCell E R (p+2)) = pbCell E R (p+2) :=
      pbState_eq _ _ rfl rfl rfl rfl rfl hmC hmD rfl rfl
    refine ⟨h0, ?_, hinv, ?_⟩
    · rw [pbMirrorCell_event (pbCell E R (p+2)) hdig, hsurv]
      rfl
    · rw [hinv]
      exact mx1_cellDet_self _ _
  · intro hoddo
    have h1 : gstCarryS R (p+2) = 1 := by
      rw [← mx1_carry4_eq_gstCarryS]
      exact (hph.2.2.2.2).mpr hoddo
    have hcell : (pbCell E R (p+2)).parentCarry = gstCarryS R (p+2) := pbCell_parentCarry E R (p+2)
    have hdig' : (pbCell E R (p+2)).parentDigit = 2 := by rw [pbCell_parentDigit]; exact hd
    have hdig : (pbCell E R (p+2)).parentDigit < 3 := by omega
    have hmC : (pbMirrorCell (pbCell E R (p+2))).parentCarry = 2 := by
      rw [pbMirrorCell_parentCarry, hcell, h1]
    have hmD : (pbMirrorCell (pbCell E R (p+2))).parentDigit = 0 := by
      rw [pbMirrorCell_parentDigit, pbCell_output, h1, hd]
      unfold gstOutputDigit
      decide
    have hcreate : gstOmegaEventOfState (pbMirrorCell (pbCell E R (p+2))) = GSTOmegaEvent.create := by
      rw [gst_omega_event_create_iff_raw, hmD]
      refine ⟨by decide, ?_⟩
      rw [gst_omega_parent_output_digit_eq_cell_outputV2S, hmC, hmD]
      rfl
    refine ⟨h1, hcreate, hmC, hmD, ?_⟩
    rw [hcell, h1, hdig', hmC, hmD]
    exact mx1_cellDet_one_two_two_zero

/-- **On the Ω∞ orbit.**  If the first digit two of the parent power `4^(3^s·(1+3^k·m))` lies at the orbit's row
`s + (k + j0) + 1`, the row determinant of the preceding pair decides the orbit's event at step `j0` and the event
of its mirror image: even → SURVIVE, mirror image SURVIVE (the state is its own mirror image); odd → DESTROY, mirror
image the CREATE cell `(2, 0)`. -/
theorem mx1_orbit_exit_event_of_det (s k m j0 : Nat) (hs : 1 ≤ s)
    (hf : digit3 (4^(3^s * (1 + 3^k * m))) (s + (k + j0) + 1) = 2)
    (hbelow : ∀ q, q < s + (k + j0) + 1 → digit3 (4^(3^s * (1 + 3^k * m))) q ≠ 2) :
    ((op114_ph_rowDet (4^(3^s * (1 + 3^k * m))) (s + (k + j0)) = 0 ∨
        op114_ph_rowDet (4^(3^s * (1 + 3^k * m))) (s + (k + j0)) = 2) ↔
        gstOmegaEvent s k m j0 = GSTOmegaEvent.survive) ∧
      ((op114_ph_rowDet (4^(3^s * (1 + 3^k * m))) (s + (k + j0)) = -1 ∨
        op114_ph_rowDet (4^(3^s * (1 + 3^k * m))) (s + (k + j0)) = 1) ↔
        gstOmegaEvent s k m j0 = GSTOmegaEvent.destroy) ∧
      ((op114_ph_rowDet (4^(3^s * (1 + 3^k * m))) (s + (k + j0)) = 0 ∨
        op114_ph_rowDet (4^(3^s * (1 + 3^k * m))) (s + (k + j0)) = 2) →
        pbMirrorCell (gstOmega s k m j0) = gstOmega s k m j0 ∧
        gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j0)) = GSTOmegaEvent.survive) ∧
      ((op114_ph_rowDet (4^(3^s * (1 + 3^k * m))) (s + (k + j0)) = -1 ∨
        op114_ph_rowDet (4^(3^s * (1 + 3^k * m))) (s + (k + j0)) = 1) →
        gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j0)) = GSTOmegaEvent.create ∧
        (pbMirrorCell (gstOmega s k m j0)).parentCarry = 2 ∧ (pbMirrorCell (gstOmega s k m j0)).parentDigit = 0) := by
  have hcell := mx1_orbit_parent_is_physical_cell s k m j0 hs
  have hD : (gstOmega s k m j0).parentDigit = 2 := by rw [hcell.1]; exact hf
  have hD' : (gstOmega s k m j0).parentDigit =
      (pbCell (gstOmega s k m j0).paradoxEnergy (4^(3^s * (1 + 3^k * m))) (s + (k + j0) + 1)).parentDigit := by
    rw [pbCell_parentDigit, hD]
    exact hf.symm
  have hf2 : 2 ≤ s + (k + j0) + 1 := by omega
  -- the physical theorem at `p := s + (k + j0) - 1`, whose exit row `p + 2` is the orbit's row
  have hp : s + (k + j0) - 1 + 2 = s + (k + j0) + 1 := by omega
  have hphys := mx1_exit_event_of_det (4^(3^s * (1 + 3^k * m))) (s + (k + j0) - 1) (gstOmega s k m j0).paradoxEnergy
    (by rw [hp]; exact hf) (fun q hq => by rw [hp] at hq; exact hbelow q hq)
  have hphysm := mx1_exit_mirror_event_of_det (4^(3^s * (1 + 3^k * m))) (s + (k + j0) - 1)
    (gstOmega s k m j0).paradoxEnergy (by rw [hp]; exact hf) (fun q hq => by rw [hp] at hq; exact hbelow q hq)
  have hDet : op114_ph_rowDet (4^(3^s * (1 + 3^k * m))) (s + (k + j0) - 1 + 1) =
      op114_ph_rowDet (4^(3^s * (1 + 3^k * m))) (s + (k + j0)) := by congr 1; omega
  rw [hp, hDet] at hphys hphysm
  have hpc : (pbCell (gstOmega s k m j0).paradoxEnergy (4^(3^s * (1 + 3^k * m))) (s + (k + j0) + 1)).parentCarry =
      gstCarryS (4^(3^s * (1 + 3^k * m))) (s + (k + j0) + 1) :=
    pbCell_parentCarry (gstOmega s k m j0).paradoxEnergy (4^(3^s * (1 + 3^k * m))) (s + (k + j0) + 1)
  have hC : (gstOmega s k m j0).parentCarry =
      (pbCell (gstOmega s k m j0).paradoxEnergy (4^(3^s * (1 + 3^k * m))) (s + (k + j0) + 1)).parentCarry :=
    hcell.2.trans hpc.symm
  have hcong : gstOmegaEventOfState (gstOmega s k m j0) =
      gstOmegaEventOfState (pbCell (gstOmega s k m j0).paradoxEnergy (4^(3^s * (1 + 3^k * m)))
        (s + (k + j0) + 1)) :=
    mx1_event_congr _ _ hD' hC
  have hev : gstOmegaEvent s k m j0 = GSTOmegaEvent.survive ↔
      gstOmegaEventOfState (pbCell (gstOmega s k m j0).paradoxEnergy (4^(3^s * (1 + 3^k * m)))
        (s + (k + j0) + 1)) = GSTOmegaEvent.survive := by
    constructor
    · intro h
      rw [← hcong]
      exact h
    · intro h
      show gstOmegaEventOfState (gstOmega s k m j0) = GSTOmegaEvent.survive
      rw [hcong]
      exact h
  have hdes : gstOmegaEvent s k m j0 = GSTOmegaEvent.destroy ↔
      gstOmegaEventOfState (pbCell (gstOmega s k m j0).paradoxEnergy (4^(3^s * (1 + 3^k * m)))
        (s + (k + j0) + 1)) = GSTOmegaEvent.destroy := by
    constructor
    · intro h
      rw [← hcong]
      exact h
    · intro h
      show gstOmegaEventOfState (gstOmega s k m j0) = GSTOmegaEvent.destroy
      rw [hcong]
      exact h
  refine ⟨Iff.trans hphys.1 (Iff.symm hev), Iff.trans hphys.2.1 (Iff.symm hdes), ?_, ?_⟩
  · intro heven
    have h0 := (hphysm.1 heven).1
    have hsurv : gstOmegaEvent s k m j0 = GSTOmegaEvent.survive := (Iff.trans hphys.1 (Iff.symm hev)).mp heven
    have hmC : (pbMirrorCell (gstOmega s k m j0)).parentCarry = (gstOmega s k m j0).parentCarry := by
      rw [pbMirrorCell_parentCarry, hC, hpc, h0]
    have hmD : (pbMirrorCell (gstOmega s k m j0)).parentDigit = (gstOmega s k m j0).parentDigit := by
      rw [pbMirrorCell_parentDigit, pb_output_digit_eq, hD, hC, hpc, h0]
    have hinv : pbMirrorCell (gstOmega s k m j0) = gstOmega s k m j0 :=
      pbState_eq _ _ rfl rfl rfl rfl rfl hmC hmD rfl rfl
    refine ⟨hinv, ?_⟩
    rw [hinv]
    exact hsurv
  · intro hoddo
    have hmc := mx1_mirror_cell_congr (gstOmega s k m j0)
      (pbCell (gstOmega s k m j0).paradoxEnergy (4^(3^s * (1 + 3^k * m))) (s + (k + j0) + 1)) hD' hC
    have hcreate := (hphysm.2 hoddo).2.1
    have hmC := (hphysm.2 hoddo).2.2.1
    have hmD := (hphysm.2 hoddo).2.2.2.1
    have hevm : gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j0)) =
        gstOmegaEventOfState (pbMirrorCell (pbCell (gstOmega s k m j0).paradoxEnergy
          (4^(3^s * (1 + 3^k * m))) (s + (k + j0) + 1))) :=
      mx1_event_congr _ _ hmc.2 hmc.1
    exact ⟨hevm.trans hcreate, hmc.1.trans hmC, hmc.2.trans hmD⟩

/-! ## 6. PA × the mirror: what a Cantorian power's Ω∞ orbit looks like under the mirror -/

/-- **CANTORIAN ORBIT, parent side:** under `CantorianPower (3^s·(1 + 3^k·m))` no parent digit of the orbit is two
(PA's Navigation-quietness L113 × the parent projection L6925). -/
theorem mx1_cantorian_orbit_digit_ne_two (s k m j : Nat) (hs : 1 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) : (gstOmega s k m j).parentDigit ≠ 2 := by
  rw [← (gst_omega_parent_projection s k m j hs).1]
  exact op114_pa_navigation_quiet_of_cantorian s (1 + 3^k * m) hC (k + j)

/-- **CANTORIAN ORBIT, events:** every orbit event is CREATE or NEITHER -- no DESTROY (no digit two) and no SURVIVE. -/
theorem mx1_cantorian_orbit_events (s k m j : Nat) (hs : 1 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) :
    gstOmegaEvent s k m j = GSTOmegaEvent.create ∨ gstOmegaEvent s k m j = GSTOmegaEvent.neither := by
  show gstOmegaEventOfState (gstOmega s k m j) = GSTOmegaEvent.create ∨
    gstOmegaEventOfState (gstOmega s k m j) = GSTOmegaEvent.neither
  rw [gst_omega_event_of_state_eq_if, if_neg (mx1_cantorian_orbit_digit_ne_two s k m j hs hC)]
  apply Decidable.byCases (p := gstOmegaParentOutputDigit (gstOmega s k m j) = 2)
  · intro he
    rw [if_pos he]
    exact Or.inl rfl
  · intro he
    rw [if_neg he]
    exact Or.inr rfl

/-- **CANTORIAN ORBIT IS BAD FOREVER** (PA's forcing law 2, L143): a Cantorian exponent forces the infinite bad Ω∞
trace of its orbit. -/
theorem mx1_cantorian_orbit_bad (s k m : Nat) (hs : 1 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) : GSTOmegaInfiniteBadTrace s k m :=
  op114_pa_cantorian_omega_bad s k m hs hC

/-- **CANTORIAN ORBIT NEVER MEETS THE ACTIVE MIRROR-FIXED SECTOR.** -/
theorem mx1_cantorian_orbit_never_fixed (s k m j : Nat) (hs : 1 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) :
    ¬ ((gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j) := by
  intro h
  have hsurv : gstOmegaEvent s k m j = GSTOmegaEvent.survive :=
    (gst_omega_active_mirror_fixed_iff_survive _).mp h
  cases mx1_cantorian_orbit_events s k m j hs hC with
  | inl hcreate => exact GSTOmegaEvent.noConfusion (hcreate.symm.trans hsurv)
  | inr hneither => exact GSTOmegaEvent.noConfusion (hneither.symm.trans hsurv)

/-- **The active rows of a Cantorian orbit are exactly its CREATE rows** (free mirror pairs). -/
theorem mx1_cantorian_active_is_create (s k m j : Nat) (hs : 1 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) (hAct : (gstOmegaEvent s k m j).Active) :
    gstOmegaEvent s k m j = GSTOmegaEvent.create := by
  cases mx1_cantorian_orbit_events s k m j hs hC with
  | inl hcreate => exact hcreate
  | inr hneither =>
    rw [hneither] at hAct
    exact False.elim hAct

/-- **CANTORIAN ORBIT UNDER THE MIRROR:** the mirror-alternative wave of a Cantorian orbit consists of DESTROY and
inactive rows only -- CREATE exists on the original side only, DESTROY on the mirror side only, SURVIVE on neither. -/
theorem mx1_cantorian_mirror_wave (s k m j : Nat) (hs : 1 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) :
    gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j)) = GSTOmegaEvent.destroy ∨
      gstOmegaEventOfState (pbMirrorCell (gstOmega s k m j)) = GSTOmegaEvent.neither := by
  rw [pbMirrorCell_event (gstOmega s k m j) (mx1_orbit_digit_lt_three s k m j)]
  cases mx1_cantorian_orbit_events s k m j hs hC with
  | inl hcreate =>
    have hcreate' : gstOmegaEventOfState (gstOmega s k m j) = GSTOmegaEvent.create := hcreate
    rw [hcreate']
    exact Or.inl rfl
  | inr hneither =>
    have hneither' : gstOmegaEventOfState (gstOmega s k m j) = GSTOmegaEvent.neither := hneither
    rw [hneither']
    exact Or.inr rfl

/-- **On a Cantorian orbit the quantum is at most one unit per step on the parent power:** the physical rows of a
Cantorian power move `0` or `3^(t+1+p)`, never the two-unit quantum of a digit-two row. -/
theorem mx1_quiet_power_quantum_le_one (t K p : Nat) (hC : CantorianPower K) :
    gstParadoxTransfer t (4^K) p ≤ 3^(t+1+p) := by
  rw [mx1_transfer_units]
  have hd : gstDigit (4^K) p ≠ 2 := op114_pa_cantorian_power_quiet K hC p
  have hd3 : gstDigit (4^K) p < 3 := gstDigit_lt_three _ _
  have hle : 3^(t+1+p) * gstDigit (4^K) p ≤ 3^(t+1+p) * 1 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_one] at hle
  exact hle

/-- **Contrapositive of the forcing law:** an orbit that meets its active mirror-fixed sector has a non-Cantorian
exponent. -/
theorem mx1_fixed_sector_forbids_cantorian (s k m : Nat) (hs : 1 ≤ s)
    (hMeet : ∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j) :
    ¬ CantorianPower (3^s * (1 + 3^k * m)) := by
  intro hC
  cases hMeet with
  | intro j hj => exact mx1_cantorian_orbit_never_fixed s k m j hs hC hj

/-! ## 7. Infinity controlled: the active sector of a natural-parameter orbit is finite -/

/-- Both ceilings lie below the row (core arithmetic, kept abstract so that `omega` sees atoms only). -/
theorem mx1_eventually_bound (X Y j : Nat) (hj : X + 1 + Y ≤ j) : X + 1 ≤ j ∧ Y + 1 ≤ j := by
  omega

/-- **Every Ω∞ orbit with natural parameters is eventually inactive.**  The parent wave of `gstOmega s k m` is the
digit word of the natural number `c s / 3^k + 4^(3^s) · Nav(s+k, m)`, so beyond its ceiling every parent digit is 0
(L8435) and the injected carry vanishes: the event is NEITHER from some row on.  Hence an *infinite active* canonical
wave (the premise `GSTInfiniteWave` of P38 L296-306) is not an orbit `gstOmega s k m` with natural `s, k, m`. -/
theorem mx1_orbit_eventually_neither (s k m : Nat) :
    ∃ J, ∀ j, J ≤ j → gstOmegaEvent s k m j = GSTOmegaEvent.neither := by
  refine ⟨(c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) + 1 +
    (4 * (c s % 3^k) / 3^k + 4 * (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m)), fun j hj => ?_⟩
  have hb := mx1_eventually_bound (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m)
    (4 * (c s % 3^k) / 3^k + 4 * (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m)) j hj
  have hdigit : (gstOmega s k m j).parentDigit = 0 :=
    gstDigit_eq_zero_above_nat_ceiling (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j hb.1
  have hXj : (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^j =
      c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (gst_nat_lt_three_pow_succ _)
      (Nat.pow_le_pow_right (by decide : 0 < 3) hb.1))
  have hcarry : (gstOmega s k m j).parentCarry = 0 := by
    show (4 * (c s % 3^k) / 3^k +
        4 * ((c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^j)) / 3^j = 0
    rw [hXj]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (gst_nat_lt_three_pow_succ _)
      (Nat.pow_le_pow_right (by decide : 0 < 3) hb.2))
  show gstOmegaEventOfState (gstOmega s k m j) = GSTOmegaEvent.neither
  rw [gst_omega_event_of_state_eq_if, if_neg (by rw [hdigit]; decide),
    if_neg (by unfold gstOmegaParentOutputDigit gstOutputDigit; rw [hcarry, hdigit]; decide)]

/-- The active sector of a natural-parameter orbit is finite. -/
theorem mx1_orbit_active_finitely_often (s k m : Nat) :
    ∃ J, ∀ j, J ≤ j → ¬ (gstOmegaEvent s k m j).Active := by
  cases mx1_orbit_eventually_neither s k m with
  | intro J hJ =>
    refine ⟨J, fun j hj => ?_⟩
    rw [hJ j hj]
    exact fun h => h

/-! ## 8. The law, assembled -/

/-- **THE SEPARATION (P38 §7-§8):** an orbit that meets its active mirror-fixed sector has a Happy Gate row, is not a
bad trace, and its Navigation Constant has a witness (`gst_omega_gate_zero_closes_parent`, L6973). -/
theorem mx1_paradox_mirror_separation (s k m : Nat) (hs : 1 ≤ s)
    (hMeet : ∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j) :
    (∃ j, HappyCell (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit) ∧
      ¬ GSTOmegaInfiniteBadTrace s k m ∧
      GSTNavigationWitness (gstNavigationConstant s (1 + 3^k * m)) := by
  cases hMeet with
  | intro j hj =>
    have hgate : GSTOmegaGatePolynomial (gstOmega s k m j) = 0 :=
      (mx1_orbit_active_fixed_iff_gate_zero s k m j hs).mp hj
    refine ⟨⟨j, (mx1_orbit_active_fixed_iff_happy_cell s k m j hs).mp hj⟩, fun hBad => hBad j hgate,
      gst_omega_gate_zero_closes_parent s k m hs ⟨j, hgate⟩⟩

/-- **The intersection is equivalent to leaving the bad space** (classical in the `←` direction only). -/
theorem mx1_meets_fixed_sector_iff_not_bad (s k m : Nat) (hs : 1 ≤ s) :
    (∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j) ↔
      ¬ GSTOmegaInfiniteBadTrace s k m := by
  refine ⟨fun h => (mx1_paradox_mirror_separation s k m hs h).2.1, ?_⟩
  intro hnb
  apply Classical.byContradiction
  intro h
  apply hnb
  intro j
  have hne : GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0 := fun h0 =>
    h ⟨j, (mx1_orbit_active_fixed_iff_gate_zero s k m j hs).mpr h0⟩
  exact hne

/-- **The unpaid premise in the repository's own words:** the orbit meets its active mirror-fixed sector exactly when
its Navigation Constant `Nav(s, 1 + 3^k·m)` has a Navigation witness (digit two with carry 0 or 3) at a row `≥ k`
(the rows `k + j` of the orbit). -/
theorem mx1_fixed_sector_iff_witness_rows (s k m : Nat) (hs : 1 ≤ s) :
    (∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j) ↔
      ∃ i, k ≤ i ∧ gstDigit (gstNavigationConstant s (1 + 3^k * m)) i = 2 ∧
        (gstCarry (gstNavigationConstant s (1 + 3^k * m)) i = 0 ∨
          gstCarry (gstNavigationConstant s (1 + 3^k * m)) i = 3) := by
  constructor
  · intro hMeet
    cases hMeet with
    | intro j hj =>
      have hhappy := (mx1_orbit_active_fixed_iff_happy_cell s k m j hs).mp hj
      have hp := gst_omega_parent_projection s k m j hs
      refine ⟨k + j, by omega, hp.1.trans hhappy.1, ?_⟩
      unfold HappyCell at hhappy
      rw [hp.2]
      exact hhappy.2
  · intro h
    cases h with
    | intro i hi =>
      have hk : k + (i - k) = i := Nat.add_sub_cancel' hi.1
      have hp := gst_omega_parent_projection s k m (i - k) hs
      rw [hk] at hp
      have hd : (gstOmega s k m (i - k)).parentDigit = 2 := hp.1.symm.trans hi.2.1
      have hc : (gstOmega s k m (i - k)).parentCarry = 0 ∨ (gstOmega s k m (i - k)).parentCarry = 3 := by
        rw [← hp.2]
        exact hi.2.2
      exact ⟨i - k, (mx1_orbit_active_fixed_iff_happy_cell s k m (i - k) hs).mpr ⟨hd, hc⟩⟩

/-- **THE PARADOX–MIRROR Ω∞ LAW** (Boss's move 1; P37 L506-512, P38 L163-167 and L220-225), conditional form.
On the canonical Ω∞ orbit `gstOmega s k m`, `s ≥ 1`:
* the paradox space, the mirror alternative space (the inverse edge) and the wave recurrence are theorems
  (§3, §4: `mx1_orbit_mirror_inverse_edge`, `mx1_orbit_energy_conserved`, `mx1_orbit_quantum_sum`);
* the active mirror-fixed sector is exactly the Happy Gate sector (§2: `mx1_orbit_active_fixed_iff_happy_cell`);
* the INTERSECTION `hMeet` is a hypothesis, not a theorem: by §6 a Cantorian exponent forces an orbit that never
  meets it.  Under `hMeet` the orbit has a SURVIVE row (a Happy Gate), leaves the bad space, has a non-Cantorian
  exponent, and its Navigation Constant has a witness. -/
theorem mx1_paradox_mirror_omega_law (s k m : Nat) (hs : 1 ≤ s)
    (hMeet : ∃ j, (gstOmegaEvent s k m j).Active ∧ (gstOmegaEvent s k m j).mirror = gstOmegaEvent s k m j) :
    (∃ j, gstOmegaEvent s k m j = GSTOmegaEvent.survive) ∧
      (∃ j, HappyCell (gstOmega s k m j).parentCarry (gstOmega s k m j).parentDigit) ∧
      ¬ GSTOmegaInfiniteBadTrace s k m ∧
      ¬ CantorianPower (3^s * (1 + 3^k * m)) ∧
      GSTNavigationWitness (gstNavigationConstant s (1 + 3^k * m)) := by
  cases hMeet with
  | intro j hj =>
    have hsurv : gstOmegaEvent s k m j = GSTOmegaEvent.survive :=
      (gst_omega_active_mirror_fixed_iff_survive _).mp hj
    exact ⟨⟨j, hsurv⟩, (mx1_paradox_mirror_separation s k m hs ⟨j, hj⟩).1,
      (mx1_paradox_mirror_separation s k m hs ⟨j, hj⟩).2.1,
      mx1_fixed_sector_forbids_cantorian s k m hs ⟨j, hj⟩,
      (mx1_paradox_mirror_separation s k m hs ⟨j, hj⟩).2.2⟩

#print axioms mx1_output_two_iff_carry_zero_or_three
#print axioms mx1_edge_injective
#print axioms mx1_edge_surjective
#print axioms mx1_survive_iff_happy_cell
#print axioms mx1_active_fixed_iff_happy_cell
#print axioms mx1_active_fixed_iff_gate_zero
#print axioms mx1_active_fixed_iff_mass
#print axioms mx1_free_iff_raw
#print axioms mx1_digit_two_event
#print axioms mx1_event_congr
#print axioms mx1_orbit_digit_lt_three
#print axioms mx1_affine_carry_zero
#print axioms mx1_orbit_carry_lt_four
#print axioms mx1_orbit_active_fixed_iff_happy_cell
#print axioms mx1_orbit_active_fixed_iff_gate_zero
#print axioms mx1_bad_trace_iff_no_survive
#print axioms mx1_bad_trace_active_is_free
#print axioms mx1_gstDigit_eq_gstDigitS
#print axioms mx1_gstCarry_eq_gstCarryS
#print axioms mx1_carry_forward_zero
#print axioms mx1_carry_forward
#print axioms mx1_navigation_carry_bridge
#print axioms mx1_orbit_parent_is_physical_cell
#print axioms mx1_mirror_cell_inverse_edge
#print axioms mx1_orbit_mirror_inverse_edge
#print axioms mx1_mirror_exchange_iff
#print axioms mx1_mirror_cell_congr
#print axioms mx1_orbit_energy_split
#print axioms mx1_orbit_energy_conserved
#print axioms mx1_orbit_transfer_eq
#print axioms mx1_orbit_quantum_step
#print axioms mx1_orbit_no_loss
#print axioms mx1_orbit_quantum_sum
#print axioms mx1_transfer_units
#print axioms mx1_transfer_pos_iff
#print axioms mx1_transfer_two_units
#print axioms mx1_quantum_is_residue_increment
#print axioms mx1_orbit_energy_transport
#print axioms mx1_mirror_keeps_energy_and_quantum
#print axioms mx1_digit3_eq_gstDigitS
#print axioms mx1_carry4_eq_gstCarryS
#print axioms mx1_cellDet_self
#print axioms mx1_cellDet_one_two_two_zero
#print axioms mx1_exit_event_of_det
#print axioms mx1_exit_mirror_event_of_det
#print axioms mx1_orbit_exit_event_of_det
#print axioms mx1_cantorian_orbit_digit_ne_two
#print axioms mx1_cantorian_orbit_events
#print axioms mx1_cantorian_orbit_bad
#print axioms mx1_cantorian_orbit_never_fixed
#print axioms mx1_cantorian_active_is_create
#print axioms mx1_cantorian_mirror_wave
#print axioms mx1_quiet_power_quantum_le_one
#print axioms mx1_fixed_sector_forbids_cantorian
#print axioms mx1_eventually_bound
#print axioms mx1_orbit_eventually_neither
#print axioms mx1_orbit_active_finitely_often
#print axioms mx1_paradox_mirror_separation
#print axioms mx1_meets_fixed_sector_iff_not_bad
#print axioms mx1_fixed_sector_iff_witness_rows
#print axioms mx1_paradox_mirror_omega_law
