-- Operation 114, seat MY7 (wave 19): THE Π-TRANSFORM AS ONE TYPED OBJECT, ITS CONSERVATION AND RETURN LAWS,
-- AND ITS ACTION ON THE BAD SPACE (Boss's unexecuted moves 7 and 8 of BOSS-PALETTE §5).
--   DIR:22  "external ternary Π-transform Π_λ: (E,t,p,C,N,W)→(E′,t′,p′,C′,N′,W′) with conservation laws + return transfer"
--   HH:18   "Define an operation that changes the numerology of the space itself, with a unified equation fixing what it
--           moves and what it preserves. Compose Π, Navigation, and GST+/ALT−/NULL wave dynamics on authentic states.
--           The proposed equation must carry the original core and true roof and physically force CREATE or SURVIVE."
-- One typed object `PiTransform λ` whose four components are the repository's maps (ROTATE = the exponent-trit
-- odometer of S4/PB, the signed MIRROR CELL of PB, the composite `pbRotate` of PB, the Past-transport depth shift of
-- PG), acting on the six-component world tuple `(E, t, p, C, N, W)` typed by the repository's definitions.
-- Repository mathematics only: ErdosTernary2.lean, S1NavigationParadox, S2MirrorLaw, S4OdometerCutLaw,
-- PBDivisionBTransformationLaw, PGDivisionGNavigationLaw, QW3DualityCriterionLaw, MX3BadSpaceFixedPointLaw
-- (QW1InverseChartLaw, QW2 and S7 are outside this seat's import list and are not used).
-- RESULT ON THE BAD SPACE (the honest correction): Π does NOT preserve MX3's greatest fixed point -- neither the
-- signed mirror (§2, decidable witness) nor the rotation (§4, decidable witnesses on the quiet powers 4^1 and 4^4).
-- It is Π-equivariant on the single cell it acts on (§2), and the exact largest Π-invariant subset of the bad space
-- is the intersection of three pullbacks of MX3's greatest fixed point (§3).  Boss's forcing holds exactly on the
-- digit-forcing lift, with its premise named: it is a digit-two readout at a named row (§4).
-- Every theorem carries a `-- LABEL:` line: RESTATEMENT (of which theorem) or NEW (which modules it combines).
-- Tactics: exact, apply, refine, intro, rintro, obtain, rcases, cases, induction, by_cases, rw, show, unfold (own and
-- repository definitions), omega, `by decide` on closed numerals, rfl.  No sorry / admit / axiom / native_decide /
-- set_option.  No Mathlib tactic.  Harness: operation-114/wave-19/MY7 (core Lean 4.33.0-rc2).
import ErdosTernary2
import S1NavigationParadox
import S2MirrorLaw
import S4OdometerCutLaw
import PBDivisionBTransformationLaw
import PGDivisionGNavigationLaw
import QW3DualityCriterionLaw
import MX3BadSpaceFixedPointLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)


/-! ## 1. The Π-transform as one typed object (DIR:22; HH:18) -/


/-- The numerology parameter λ of the Π-transform: the cut (the position) and the trit (what moves). -/
structure PiLambda where
  cut : Nat
  trit : Nat

/-- Boss's world tuple `(E, t, p, C, N, W)` (DIR:22): the Paradox energy, the time (level), the position
(row), the carry at the row, the Navigation constant and the cut word. -/
structure PiWorld where
  E : Nat
  t : Nat
  p : Nat
  C : Nat
  N : Nat
  W : Nat

/-- The world of the Navigation state `(s, b)` read at the cut `k`: the six components typed by the
repository's definitions (`W` is the Navigation constant, which is the cut word `omegaCutWord s b` for
`1 ≤ s` by PG's `pg_cut_word_is_navigation_constant`). -/
def piWorld (s b k : Nat) : PiWorld where
  E := gstInfiniteParadoxEnergy s (gstNavigationConstant s b) k
  t := s
  p := s + k + 1
  C := gstCarryS (4^(3^s * b)) (s + k + 1)
  N := gstNavigationConstant s b
  W := gstNavigationConstant s b

/-- **ROTATE**, the numerology change: the exponent class `b` with its trit at position `k` advanced by `t`. -/
def my7Rot (k t b : Nat) : Nat :=
  b % 3^k + 3^k * ((b / 3^k % 3 + t) % 3) + 3^(k+1) * (b / 3^(k+1))

/-- **THE Π-TRANSFORM AS ONE TYPED OBJECT** (DIR:22; HH:18 "an operation that changes the numerology of the
space itself, with a unified equation fixing what it moves and what it preserves").  Its components are the
repository's maps: ROTATE (the exponent-trit odometer at the cut, S4/PB), the signed MIRROR CELL (PB §2),
the composite `Π = mirror ∘ rotate` on the physical cell of the rotated world (`pbRotate`, PB §5), and the
depth shift of the Past transport (PG §2). -/
structure PiTransform (lam : PiLambda) : Type where
  /-- what Π moves: the numerology (the exponent class at the cut). -/
  rotate : Nat → Nat
  /-- the signed mirror of an Ω state (PB `pbMirrorCell`). -/
  mirrorCell : GSTOmegaState → GSTOmegaState
  /-- `Π_λ` on the physical cell of the rotated world at level `s` with prefix `a`: `pbRotate s a k t`. -/
  onCell : Nat → Nat → GSTOmegaState
  /-- the Past transport reads the depth `K` of the lifted state at the depth `K - k` of the next level (PG). -/
  pastDepth : Nat → Nat

/-- **The Π-transform of the repository.** -/
def my7Pi (lam : PiLambda) : PiTransform lam where
  rotate := my7Rot lam.cut lam.trit
  mirrorCell := pbMirrorCell
  onCell := fun s a => pbRotate s a lam.cut lam.trit
  pastDepth := fun K => K - lam.cut

-- LABEL: RESTATEMENT (definitional: the components of `my7Pi` are PB's maps)
theorem my7Pi_rotate (lam : PiLambda) : (my7Pi lam).rotate = my7Rot lam.cut lam.trit := rfl
-- LABEL: RESTATEMENT (definitional: the components of `my7Pi` are PB's maps)
theorem my7Pi_mirrorCell (lam : PiLambda) : (my7Pi lam).mirrorCell = pbMirrorCell := rfl
-- LABEL: RESTATEMENT (definitional: the components of `my7Pi` are PB's maps)
theorem my7Pi_onCell (lam : PiLambda) (s a : Nat) : (my7Pi lam).onCell s a = pbRotate s a lam.cut lam.trit := rfl
-- LABEL: RESTATEMENT (definitional: the components of `my7Pi` are PB's maps)
theorem my7Pi_pastDepth (lam : PiLambda) (K : Nat) : (my7Pi lam).pastDepth K = K - lam.cut := rfl

/-- **CONSERVATION UNDER THE MIRROR.**  The signed mirror keeps the Paradox energy (PB). -/
-- LABEL: RESTATEMENT of PB `pbMirrorCell_conserves_energy`
theorem my7_pi_conserves_mirror (lam : PiLambda) (w : GSTOmegaState) :
    ((my7Pi lam).mirrorCell w).paradoxEnergy = w.paradoxEnergy := pbMirrorCell_conserves_energy w

/-- **CONSERVATION UNDER THE ROTATION.**  The transformed cell is carried by the rotated power itself (PB). -/
-- LABEL: RESTATEMENT of PB `pbRotate_conserves_energy`
theorem my7_pi_conserves_rotate (lam : PiLambda) (s a : Nat) :
    ((my7Pi lam).onCell s a).paradoxEnergy = 4^(3^s * (a + 3^lam.cut * lam.trit)) :=
  pbRotate_conserves_energy s a lam.cut lam.trit

/-- **CONSERVATION UNDER THE COMPOSITION** `mirror ∘ rotate`: the energy of Π's image is the rotated power. -/
-- LABEL: NEW (composition of PB `pbRotate_conserves_energy` x `pbMirrorCell_conserves_energy`)
theorem my7_pi_conserves_composition (lam : PiLambda) (s a : Nat) :
    ((my7Pi lam).mirrorCell ((my7Pi lam).onCell s a)).paradoxEnergy = 4^(3^s * (a + 3^lam.cut * lam.trit)) :=
  pbMirrorCell_conserves_energy _

/-- **WHAT Π PRESERVES: TIME, POSITION, CARRY, THE PAST BELOW THE CUT.**  On the world `(s, a)` at the cut
`k = λ.cut`: the rotated world has the same time `t`, the same position `p`, the same carry `C` at the cut
row, and (for `1 ≤ s`) the same Paradox Past at depth `k`. -/
-- LABEL: RESTATEMENT of PB `pb_lift_carry` (read on the tuple components t, p, C)
theorem my7_pi_preserves (lam : PiLambda) (s a : Nat) :
    (piWorld s (a + 3^lam.cut * lam.trit) lam.cut).t = (piWorld s a lam.cut).t ∧
      (piWorld s (a + 3^lam.cut * lam.trit) lam.cut).p = (piWorld s a lam.cut).p ∧
      (piWorld s (a + 3^lam.cut * lam.trit) lam.cut).C = (piWorld s a lam.cut).C := by
  refine ⟨rfl, rfl, ?_⟩
  show gstCarryS (4^(3^s * (a + 3^lam.cut * lam.trit))) (s + lam.cut + 1) = gstCarryS (4^(3^s * a)) (s + lam.cut + 1)
  exact pb_lift_carry s a lam.cut lam.trit

-- LABEL: RESTATEMENT of PB `pb_lift_past`
theorem my7_pi_preserves_past (lam : PiLambda) (s a : Nat) (hs : 1 ≤ s) :
    gstParadoxPast s (gstNavigationConstant s (a + 3^lam.cut * lam.trit)) lam.cut
      = gstParadoxPast s (gstNavigationConstant s a) lam.cut :=
  pb_lift_past s a lam.cut lam.trit hs

/-- The energy of the Paradox is `1 + 3^(s+1)·N` (the repository's conservation identity), so the energy
component of the rotated world is that of its own Navigation constant. -/
-- LABEL: RESTATEMENT of ErdosTernary2 `gst_infinite_paradox_energy_conservation`
theorem my7_piworld_energy (s b k : Nat) : (piWorld s b k).E = 1 + 3^(s+1) * (piWorld s b k).N :=
  gst_infinite_paradox_energy_conservation s (gstNavigationConstant s b) k

/-- The cut-word component: for `1 ≤ s` it is the repository's cut word (PG). -/
-- LABEL: RESTATEMENT of PG `pg_cut_word_is_navigation_constant`
theorem my7_piworld_cut_word (s b k : Nat) (hs : 1 ≤ s) :
    (piWorld s b k).W = GSTGraphV2OmegaWaveLaw.omegaCutWord s b :=
  (pg_cut_word_is_navigation_constant s b hs).symm

/-- **RETURN OF THE MIRROR ON EVENTS** (PB): mirroring a signed cell twice returns its event. -/
-- LABEL: RESTATEMENT of PB `pbMirrorCell_returns_event`
theorem my7_pi_return_mirror (lam : PiLambda) (w : GSTOmegaState) (hd : w.parentDigit < 3) :
    gstOmegaEventOfState ((my7Pi lam).mirrorCell ((my7Pi lam).mirrorCell w)) = gstOmegaEventOfState w :=
  pbMirrorCell_returns_event w hd

/-- **RETURN OF Π ON THE CUT-ROW EVENT** (PB §5): mirroring Π's cell once more returns the physical event
of the cut row of the rotated world. -/
-- LABEL: RESTATEMENT of PB `pbRotate_returns_event`
theorem my7_pi_return_event (lam : PiLambda) (s a : Nat) :
    gstOmegaEventOfState ((my7Pi lam).mirrorCell ((my7Pi lam).onCell s a))
      = pbRowEvent (4^(3^s * (a + 3^lam.cut * lam.trit))) (s + lam.cut + 1) :=
  pbRotate_returns_event s a lam.cut lam.trit

/-- **RETURN OF THE ROTATION: THE COMPLEMENTARY TRIT IS THE INVERSE.**  `my7Rot k t` is a bijection of the
exponent classes with inverse `my7Rot k ((3 - t) % 3)`. -/
-- LABEL: NEW (core Nat arithmetic only; no ingredient module): ROTATE is a bijection of the exponent classes
theorem my7Rot_involutive (k t t' b : Nat) (ht : t < 3) (ht' : t' < 3) (hsum : (t + t') % 3 = 0) :
    my7Rot k t' (my7Rot k t b) = b := by
  have hP : 0 < 3^k := Nat.pow_pos (n := k) (by decide : 0 < 3)
  have hpow : 3^(k+1) = 3^k * 3 := Nat.pow_succ 3 k
  have hb : b % 3^k + 3^k * (b / 3^k) = b := Nat.mod_add_div b (3^k)
  have hu : b / 3^k = b / 3^k % 3 + 3 * (b / 3^k / 3) := (Nat.mod_add_div (b / 3^k) 3).symm
  have hzz : b / 3^k / 3 = b / 3^(k+1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have hcanon : my7Rot k t b = b % 3^k + 3^k * (((b / 3^k % 3 + t) % 3) + 3 * (b / 3^(k+1))) := by
    unfold my7Rot
    rw [hpow, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
  -- the rotation of a number in canonical form `x + 3^k (u + 3 z)`, `x < 3^k`, `u < 3`
  have hform (x u z : Nat) (hx : x < 3^k) (hu3 : u < 3) :
      my7Rot k t' (x + 3^k * (u + 3 * z)) = x + 3^k * (((u + t') % 3) + 3 * z) := by
    have e1 : (x + 3^k * (u + 3 * z)) % 3^k = x := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hx
    have e2 : (x + 3^k * (u + 3 * z)) / 3^k = u + 3 * z := by
      rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hx, Nat.zero_add]
    have e3 : (x + 3^k * (u + 3 * z)) / 3^(k+1) = z := by
      rw [hpow, ← Nat.div_div_eq_div_mul, e2, Nat.mul_comm 3 z, Nat.add_mul_div_right _ _ (by decide : 0 < 3),
        Nat.div_eq_of_lt hu3, Nat.zero_add]
    unfold my7Rot
    rw [e1, e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu3, e3, hpow, Nat.mul_assoc, Nat.add_assoc,
      ← Nat.mul_add]
  have hu3 : (b / 3^k % 3 + t) % 3 < 3 := Nat.mod_lt _ (by decide : 0 < 3)
  have hx : b % 3^k < 3^k := Nat.mod_lt _ hP
  rw [hcanon, hform (b % 3^k) ((b / 3^k % 3 + t) % 3) (b / 3^(k+1)) hx hu3]
  have hbcanon : b % 3^k + 3^k * (b / 3^k % 3 + 3 * (b / 3^(k+1))) = b := by
    rw [← hzz, ← hu, hb]
  have hkey : (((b / 3^k % 3 + t) % 3 + t') % 3) + 3 * (b / 3^(k+1))
      = b / 3^k % 3 + 3 * (b / 3^(k+1)) := by
    have : b / 3^k % 3 < 3 := Nat.mod_lt _ (by decide : 0 < 3)
    omega
  rw [hkey, hbcanon]

/-- The rotation on origins is injective and surjective (a bijection on worlds). -/
-- LABEL: NEW (core Nat arithmetic only; no ingredient module): ROTATE is a bijection of the exponent classes
theorem my7Rot_bijection (k t : Nat) (ht : t < 3) :
    (∀ b b', my7Rot k t b = my7Rot k t b' → b = b') ∧
      ∀ c, ∃ b, my7Rot k t b = c := by
  constructor
  · intro b b' h
    have h1 := my7Rot_involutive k t ((3 - t) % 3) b ht (by omega) (by omega)
    have h2 := my7Rot_involutive k t ((3 - t) % 3) b' ht (by omega) (by omega)
    rw [h] at h1
    rw [← h1, h2]
  · intro c
    exact ⟨my7Rot k ((3 - t) % 3) c,
      my7Rot_involutive k ((3 - t) % 3) t c (by omega) ht (by omega)⟩

/-- **Π IS A BIJECTION ON WORLDS, AND ON EVENTS IT IS THE MIRROR.**  The composite on the physical cell of
the rotated world: the physical event returns under the mirror (PB) and the event of Π is the cardinal mirror
of the physical event; the active mirror-fixed class is exactly SURVIVE (the repository's law). -/
-- LABEL: RESTATEMENT of ErdosTernary2 `gst_omega_active_mirror_fixed_iff_survive` on Π's cell
theorem my7_pi_event_mirror_fixed (lam : PiLambda) (s a : Nat) :
    ((gstOmegaEventOfState ((my7Pi lam).onCell s a)).Active ∧
        (gstOmegaEventOfState ((my7Pi lam).onCell s a)).mirror
          = gstOmegaEventOfState ((my7Pi lam).onCell s a))
      ↔ gstOmegaEventOfState ((my7Pi lam).onCell s a) = GSTOmegaEvent.survive :=
  gst_omega_active_mirror_fixed_iff_survive _

/-! ## 2. Cells: the bad space is Π-equivariant on the single cell -/


/-- **BAD = NOT SURVIVE.**  On a signed cell (`C < 4`, `d < 3`) MX3's bad cell (the repository's `GSTBadPair`)
is exactly the negation of the SURVIVE class. -/
-- LABEL: NEW (MX3 `mx3BadCell`/`GSTBadPair` x S2 `gst_omega_event_survive_iff_raw` x PB `pb_output_digit_eq`)
theorem my7_bad_iff_not_survive (w : GSTOmegaState) (hC : w.parentCarry < 4) (hd : w.parentDigit < 3) :
    mx3BadCell w ↔ gstOmegaEventOfState w ≠ GSTOmegaEvent.survive := by
  unfold mx3BadCell GSTBadPair
  constructor
  · intro h hs
    obtain ⟨h1, h2⟩ := (gst_omega_event_survive_iff_raw w).1 hs
    rw [pb_output_digit_eq] at h2
    exact h ⟨h1, by omega⟩
  · intro h ⟨h1, h2⟩
    apply h
    refine (gst_omega_event_survive_iff_raw w).2 ⟨h1, ?_⟩
    rw [pb_output_digit_eq]
    omega

/-- **CELL-LEVEL Π-EQUIVARIANCE.**  The signed mirror of a signed cell is bad exactly when the cell is bad:
on the single cell it acts on, Π preserves the bad space (`mx3BadCell`), exchanging CREATE and DESTROY. -/
-- LABEL: NEW (PB `pbMirrorCell_event` x MX3 bad cell x S2 raw survive law): cell-level Π-equivariance of the bad cell
theorem my7_mirror_bad_cell (w : GSTOmegaState) (hC : w.parentCarry < 4) (hd : w.parentDigit < 3) :
    mx3BadCell (pbMirrorCell w) ↔ mx3BadCell w := by
  have hC' : (pbMirrorCell w).parentCarry < 4 := by
    rw [pbMirrorCell_parentCarry]
    omega
  have hd' : (pbMirrorCell w).parentDigit < 3 := by
    rw [pbMirrorCell_parentDigit, pb_output_digit_eq]
    exact Nat.mod_lt _ (by decide : 0 < 3)
  rw [my7_bad_iff_not_survive _ hC' hd', my7_bad_iff_not_survive w hC hd, pbMirrorCell_event w hd]
  cases gstOmegaEventOfState w <;> decide

/-- The gate polynomial of the mirrored state is nonzero exactly when that of the state is. -/
-- LABEL: NEW (PB mirror x MX3 `mx3_gate_ne_zero_iff_bad_cell` x §2 cell law)
theorem my7_mirror_gate (w : GSTOmegaState) (hC : w.parentCarry < 4) (hd : w.parentDigit < 3) :
    GSTOmegaGatePolynomial (pbMirrorCell w) ≠ 0 ↔ GSTOmegaGatePolynomial w ≠ 0 := by
  rw [mx3_gate_ne_zero_iff_bad_cell, mx3_gate_ne_zero_iff_bad_cell]
  exact my7_mirror_bad_cell w hC hd

/-- The zero Ω state (every coordinate zero) is fixed by every Ω step. -/
def my7Zero : GSTOmegaState where
  paradoxEnergy := 0
  descent := 0
  childCarry := 0
  childDigit := 0
  affineCarry := 0
  parentCarry := 0
  parentDigit := 0
  bridgeResidue := 0
  cascadeDepth := 0

-- LABEL: NEW (MX3 definitions `mx3Orbit`; core Lean only)
theorem my7_step_zero (A : Nat) : gstOmegaStep A my7Zero = my7Zero := by
  have h5 : (gstOmegaStep A my7Zero).affineCarry = my7Zero.affineCarry := by
    show (0 + A * 0) / 3 = 0
    rw [Nat.mul_zero]
  have h7 : (gstOmegaStep A my7Zero).parentDigit = my7Zero.parentDigit := by
    show ((0 + A * 0) / 3 + A * ((0 / 3) % 3)) % 3 = 0
    rw [Nat.mul_zero]
  exact pbState_eq _ _ rfl rfl rfl rfl h5 rfl h7 rfl rfl

/-- **THE WITNESS STATE.**  Its parent stream (under the ×4 carry rule) is the cell sequence
`(2,1), (2,2), (3,0), (1,0), (0,0), …` -- every cell bad. -/
def my7w0 : GSTOmegaState where
  paradoxEnergy := 0
  descent := 2
  childCarry := 0
  childDigit := 2
  affineCarry := 0
  parentCarry := 2
  parentDigit := 1
  bridgeResidue := 0
  cascadeDepth := 0

-- LABEL: NEW (MX3 definitions `mx3Orbit`; core Lean only)
theorem my7_orbit_shiftN (A : Nat) : ∀ N (w : GSTOmegaState) j,
    mx3Orbit A w (N + j) = mx3Orbit A (mx3Orbit A w N) j := by
  intro N
  induction N with
  | zero => intro w j; rw [Nat.zero_add]; rfl
  | succ N ih =>
    intro w j
    have h1 : mx3Orbit A w (N + 1 + j) = mx3Orbit A (gstOmegaStep A w) (N + j) := by
      rw [show N + 1 + j = (N + j) + 1 from by omega, mx3Orbit_shift]
    rw [h1, ih (gstOmegaStep A w) j, ← mx3Orbit_shift A w N]

-- LABEL: NEW (MX3 definitions `mx3Orbit`; core Lean only)
theorem my7_orbit_fixed (A : Nat) (v : GSTOmegaState) (hfix : gstOmegaStep A v = v) : ∀ j, mx3Orbit A v j = v := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [mx3Orbit_succ, ih, hfix]

/-- **BAD SPACE MEMBERSHIP WITHOUT A FINITE SEARCH ON THE TAIL.**  If the orbit is bad through step `N` and at
step `N` it has reached a bad step-fixed state, the state is in the infinite bad space. -/
-- LABEL: NEW (MX3 definitions `mx3Orbit`; core Lean only)
theorem my7_bad_space_of_eventually_fixed (A : Nat) (w v : GSTOmegaState) (N : Nat)
    (hN : mx3Orbit A w N = v) (hfix : gstOmegaStep A v = v) (hv : mx3BadCell v)
    (h : ∀ j, j < N → mx3BadCell (mx3Orbit A w j)) : mx3BadSpace A w := by
  intro j
  rcases Nat.lt_or_ge j N with hj | hj
  · exact h j hj
  · obtain ⟨j', rfl⟩ : ∃ j', j = N + j' := ⟨j - N, by omega⟩
    rw [my7_orbit_shiftN, hN, my7_orbit_fixed A v hfix]
    exact hv

-- LABEL: NEW (MX3 `mx3Orbit_shift`,`mx3Orbit_succ` x PB `pbState_eq`; decidable witness through four steps)
theorem my7_bad_space_w0 : mx3BadSpace 4 my7w0 :=
  my7_bad_space_of_eventually_fixed 4 my7w0 my7Zero 4 (by decide) (my7_step_zero 4)
    (by unfold mx3BadCell GSTBadPair; decide) (by unfold mx3BadCell GSTBadPair; decide)

/-- The decidable heart of the witness: one Ω step after the mirror of `my7w0` the parent cell is `(0, 2)`. -/
-- LABEL: NEW (PB `pbMirrorCell` x MX3 `mx3BadCell` definitions; decidable witness, no ingredient theorem)
theorem my7_happy_cell_w0_mirror_1 : ¬ mx3BadCell (mx3Orbit 4 (pbMirrorCell my7w0) 1) := by
  unfold mx3BadCell GSTBadPair
  decide

/-- **Π DOES NOT PRESERVE THE BAD SPACE** (decidable witness).  `my7w0` is in the infinite bad space of the
graph `A = 4`; its signed mirror is not: one Ω step later its parent cell is `(0, 2)`, a Happy cell. -/
-- LABEL: NEW (PB `pbMirrorCell` x MX3 `mx3BadSpace`; decidable witness, no ingredient theorem)
theorem my7_mirror_exits_w0 : ¬ mx3BadSpace 4 (pbMirrorCell my7w0) := by
  intro h
  have h1 : mx3BadCell (mx3Orbit 4 (pbMirrorCell my7w0) 1) := h 1
  exact my7_happy_cell_w0_mirror_1 h1

-- LABEL: NEW (PB `pbMirrorCell` x MX3 `mx3BadSpace`; decidable witness)
theorem my7_mirror_not_invariant : mx3BadSpace 4 my7w0 ∧ ¬ mx3BadSpace 4 (pbMirrorCell my7w0) :=
  ⟨my7_bad_space_w0, my7_mirror_exits_w0⟩

/-! ## 3. What Π moves, and the largest Π-invariant subset of the bad space -/


/-- The signed sector: cells with a signed carry (PB's involutive sector) and a ternary digit. -/
def my7Signed (w : GSTOmegaState) : Prop := w.parentCarry < 3 ∧ w.parentDigit < 3

-- LABEL: NEW (PB `pbMirrorCell_parentCarry/parentDigit`)
theorem my7_mirror_signed (w : GSTOmegaState) : my7Signed (pbMirrorCell w) := by
  refine ⟨?_, ?_⟩
  · rw [pbMirrorCell_parentCarry]
    omega
  · rw [pbMirrorCell_parentDigit, pb_output_digit_eq]
    exact Nat.mod_lt _ (by decide : 0 < 3)

/-- **Π MOVES THE CARRY, NOT THE DIGIT.**  The next position digit of the Ω step is read off the affine,
child and descent coordinates, which the mirror does not touch: it is the same for `w` and `Π w`. -/
-- LABEL: NEW (ErdosTernary2 `gstOmegaStep` x PB `pbMirrorCell`; by rfl)
theorem my7_step_digit_invariant (A : Nat) (w : GSTOmegaState) :
    (gstOmegaStep A (pbMirrorCell w)).parentDigit = (gstOmegaStep A w).parentDigit := rfl

/-- The next carry of the mirrored state: the signed carry advanced by the energy-step digit. -/
-- LABEL: NEW (ErdosTernary2 `gstOmegaStep` x PB `pbMirrorCell`; by rfl)
theorem my7_step_carry_mirror (A : Nat) (w : GSTOmegaState) :
    (gstOmegaStep A (pbMirrorCell w)).parentCarry
      = ((3 - w.parentCarry % 3) % 3 + 4 * ((w.parentCarry + 4 * w.parentDigit) % 3)) / 3 := rfl

/-- **THE STEP IS NOT Π-EQUIVARIANT** (decidable witness): on `my7w0` the mirrored state steps to the
carry `0` where the state itself steps to the carry `2`. -/
-- LABEL: NEW (decidable witness on `gstOmegaStep` x `pbMirrorCell`; no ingredient theorem)
theorem my7_step_not_equivariant :
    gstOmegaStep 4 (pbMirrorCell my7w0) ≠ pbMirrorCell (gstOmegaStep 4 my7w0) := by
  intro h
  have h1 : (gstOmegaStep 4 (pbMirrorCell my7w0)).parentCarry = 0 := by decide
  have h2 : (pbMirrorCell (gstOmegaStep 4 my7w0)).parentCarry = 1 := by decide
  rw [h, h2] at h1
  exact Nat.noConfusion h1

/-- The n-th iterate of the signed mirror. -/
def my7MirrorPow : Nat → GSTOmegaState → GSTOmegaState
  | 0, w => w
  | n+1, w => pbMirrorCell (my7MirrorPow n w)

-- LABEL: NEW (definitional)
theorem my7MirrorPow_succ (n : Nat) (w : GSTOmegaState) :
    my7MirrorPow (n+1) w = pbMirrorCell (my7MirrorPow n w) := rfl

-- LABEL: NEW (core Lean only)
theorem my7MirrorPow_add (m : Nat) : ∀ n (w : GSTOmegaState),
    my7MirrorPow m (my7MirrorPow n w) = my7MirrorPow (m + n) w := by
  induction m with
  | zero => intro n w; rw [Nat.zero_add]; rfl
  | succ m ih =>
    intro n w
    rw [show m + 1 + n = m + n + 1 from by omega, my7MirrorPow_succ, ih n w, my7MirrorPow_succ]

/-- **THE Π-ORBIT IS 2-PERIODIC AFTER ONE STEP.**  Every mirror image is signed, and on signed cells the
mirror is an involution (PB); hence `Π³ w = Π w`: from its first term on the Π-orbit alternates between
`Π w` and `Π² w`. -/
-- LABEL: NEW (PB `pbMirrorCell_involutive` x PB mirror is signed)
theorem my7MirrorPow_three (w : GSTOmegaState) : my7MirrorPow 3 w = my7MirrorPow 1 w := by
  have hv : my7Signed (pbMirrorCell w) := my7_mirror_signed w
  exact pbMirrorCell_involutive _ hv.1 hv.2

-- LABEL: NEW (PB `pbMirrorCell_involutive` x PB mirror is signed)
theorem my7MirrorPow_period (n : Nat) (w : GSTOmegaState) :
    my7MirrorPow (n+3) w = my7MirrorPow (n+1) w := by
  rw [← my7MirrorPow_add n 3 w, my7MirrorPow_three w, my7MirrorPow_add n 1 w]

/-- **THE Π-STABLE CORE OF THE BAD SPACE**: the states whose whole Π-orbit stays in the bad space. -/
def my7Stable (A : Nat) (w : GSTOmegaState) : Prop := ∀ n, mx3BadSpace A (my7MirrorPow n w)

-- LABEL: NEW (own definition x `my7MirrorPow_add`)
theorem my7_stable_subset (A : Nat) (w : GSTOmegaState) (h : my7Stable A w) : mx3BadSpace A w := h 0

-- LABEL: NEW (own definition x `my7MirrorPow_add`)
theorem my7_stable_pi (A : Nat) (w : GSTOmegaState) (h : my7Stable A w) :
    my7Stable A (pbMirrorCell w) := by
  intro n
  rw [show pbMirrorCell w = my7MirrorPow 1 w from rfl, my7MirrorPow_add n 1 w]
  exact h (n + 1)

/-- **EXACT FORM OF THE CORE (THREE CONDITIONS).**  By the periodicity of the Π-orbit, stability is
membership of `w`, `Π w` and `Π² w` in the bad space. -/
-- LABEL: NEW (PB `pbMirrorCell_involutive` x MX3 `mx3BadSpace` = greatest fixed point): the largest Π-invariant subset
theorem my7_stable_iff_three (A : Nat) (w : GSTOmegaState) :
    my7Stable A w ↔ (mx3BadSpace A w ∧ mx3BadSpace A (pbMirrorCell w) ∧
      mx3BadSpace A (pbMirrorCell (pbMirrorCell w))) := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ n
    have hall : ∀ m, mx3BadSpace A (my7MirrorPow m w) ∧ mx3BadSpace A (my7MirrorPow (m+1) w) ∧
        mx3BadSpace A (my7MirrorPow (m+2) w) := by
      intro m
      induction m with
      | zero => exact ⟨h0, h1, h2⟩
      | succ m ih =>
        refine ⟨ih.2.1, ih.2.2, ?_⟩
        show mx3BadSpace A (my7MirrorPow (m + 3) w)
        rw [my7MirrorPow_period m w]
        exact ih.2.1
    exact (hall n).1

/-- On the signed sector the core is `Bad ∩ Π⁻¹(Bad)`. -/
-- LABEL: NEW (PB `pbMirrorCell_involutive` x MX3 `mx3BadSpace` = greatest fixed point): the largest Π-invariant subset
theorem my7_stable_signed (A : Nat) (w : GSTOmegaState) (hs : my7Signed w) :
    my7Stable A w ↔ (mx3BadSpace A w ∧ mx3BadSpace A (pbMirrorCell w)) := by
  rw [my7_stable_iff_three]
  rw [pbMirrorCell_involutive w hs.1 hs.2]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1⟩⟩

/-- **THE CORE IS THE LARGEST Π-INVARIANT SUBSET OF THE BAD SPACE.**  Every set inside the bad space that
Π maps into itself lies in the core; the core itself has both properties. -/
-- LABEL: NEW (PB `pbMirrorCell_involutive` x MX3 `mx3BadSpace` = greatest fixed point): the largest Π-invariant subset
theorem my7_stable_largest (A : Nat) (S : GSTOmegaState → Prop)
    (hS : ∀ w, S w → mx3BadSpace A w) (hpi : ∀ w, S w → S (pbMirrorCell w)) (w : GSTOmegaState)
    (hw : S w) : my7Stable A w := by
  have hall : ∀ n, S (my7MirrorPow n w) := by
    intro n
    induction n with
    | zero => exact hw
    | succ n ih => rw [my7MirrorPow_succ]; exact hpi _ ih
  intro n
  exact hS _ (hall n)

/-- **THE FIXED-POINT FORM OF THE CORE**: the largest Π-invariant subset of the bad space is the
intersection of three pullbacks of MX3's greatest fixed point (by `id`, `Π`, `Π²`). -/
-- LABEL: NEW (PB `pbMirrorCell_involutive` x MX3 `mx3BadSpace` = greatest fixed point): the largest Π-invariant subset
theorem my7_stable_eq (A : Nat) :
    my7Stable A = fun w => mx3BadSpace A w ∧ mx3BadSpace A (pbMirrorCell w) ∧
      mx3BadSpace A (pbMirrorCell (pbMirrorCell w)) := by
  funext w
  exact propext (my7_stable_iff_three A w)

/-- The witness of §2 read in the core: `my7w0` is in the bad space but not in its Π-stable core. -/
-- LABEL: NEW (decidable witness x §2)
theorem my7_w0_not_stable : mx3BadSpace 4 my7w0 ∧ ¬ my7Stable 4 my7w0 :=
  ⟨my7_bad_space_w0, fun h => my7_mirror_exits_w0 (h 1)⟩

/-! ## 4. ROTATE and the stream bad space; Boss's forcing corollary (move 8) -/


/-- A finite number whose first `N` cells are bad is in the infinite bad stream space: beyond its digits
every cell has digit `0`, and a cell with digit `0` is never Happy. -/
-- LABEL: NEW (MX3 `mx3SeedApprox`/`GSTSeededAffineBadTrace`; core Lean only)
theorem my7_in_space_of_bounded (X N : Nat) (hX : X < 3^N) (h : mx3SeedApprox 0 X N) :
    GSTSeededAffineBadTrace 0 X := by
  intro j
  rcases Nat.lt_or_ge j N with hj | hj
  · exact h j hj
  · have hlt : X < 3^j := by
      have hpow := Nat.pow_le_pow_right (n := 3) (by decide : 0 < 3) hj
      omega
    have hd : gstDigit X j = 0 := by
      unfold gstDigit
      rw [Nat.div_eq_of_lt hlt]
    unfold GSTBadPair
    intro hc
    rw [hd] at hc
    exact Nat.noConfusion hc.1

-- LABEL: NEW (PB/S4 rotation applied to MX3's stream bad space; decidable witness)
theorem my7_four_in_space : GSTSeededAffineBadTrace 0 (4^1) := by
  rw [show 4^1 = 4 from by decide]
  refine my7_in_space_of_bounded 4 4 (by decide) ?_
  unfold mx3SeedApprox GSTBadPair
  decide

-- LABEL: NEW (MX3 `mx3SeedApprox`/`GSTSeededAffineBadTrace`; core Lean only)
theorem my7_not_in_space_of_exit (X p : Nat)
    (h : ¬ GSTBadPair (gstAffineMulCarry 4 0 X p) (gstDigit X p)) : ¬ GSTSeededAffineBadTrace 0 X :=
  fun hs => h (hs p)

/-- **ROTATION IS NOT A SYMMETRY OF THE BAD SPACE (decidable witness).**  The quiet power `4^1 = 4 = 11₃`
is in the stream bad space `B₀`; the lift of its exponent by the trit `1` at the cut `k = 2`
(the exponent-trit odometer of S4/PB: `1 ↦ 1 + 3²·1 = 10`) gives `4^10`, which has a Happy cell at row 10. -/
-- LABEL: NEW (PB/S4 rotation applied to MX3's stream bad space; decidable witness)
theorem my7_rotation_not_invariant :
    GSTSeededAffineBadTrace 0 (4^(3^0 * (1 + 3^2 * 0))) ∧
      ¬ GSTSeededAffineBadTrace 0 (4^(3^0 * (1 + 3^2 * 1))) := by
  rw [show 3^0 * (1 + 3^2 * 0) = 1 from by decide, show 3^0 * (1 + 3^2 * 1) = 10 from by decide]
  refine ⟨my7_four_in_space, my7_not_in_space_of_exit _ 10 ?_⟩
  unfold GSTBadPair
  decide

/-- The same for the quiet power `4^4 = 256 = 100111₃`: the trit `1` at cut `2` gives `4^13` (Happy cell at row 14). -/
-- LABEL: NEW (PB/S4 rotation applied to MX3's stream bad space; decidable witness)
theorem my7_rotation_not_invariant_four :
    GSTSeededAffineBadTrace 0 (4^(3^0 * (4 + 3^2 * 0))) ∧
      ¬ GSTSeededAffineBadTrace 0 (4^(3^0 * (4 + 3^2 * 1))) := by
  rw [show 3^0 * (4 + 3^2 * 0) = 4 from by decide, show 3^0 * (4 + 3^2 * 1) = 13 from by decide]
  refine ⟨?_, my7_not_in_space_of_exit _ 14 ?_⟩
  · refine my7_in_space_of_bounded _ 9 (by decide) ?_
    unfold mx3SeedApprox GSTBadPair
    decide
  · unfold GSTBadPair
    decide

/-- The seed-zero affine carry is the physical carry. -/
-- LABEL: NEW (MX3 `mx3SeedApprox`/`GSTSeededAffineBadTrace`; core Lean only)
theorem my7_seed_carry_eq (X j : Nat) : gstAffineMulCarry 4 0 X j = gstCarryS X j := by
  unfold gstAffineMulCarry gstCarryS
  rw [Nat.zero_add]

/-- **WHAT ROTATE PRESERVES.**  Every cell of the power at or below the cut row `s + k` is the same in the
base world and in the lifted world (PB's residue and digit conservation). -/
-- LABEL: NEW (PB `pb_lift_residue`,`pb_lift_digit_below` x MX3 `mx3SeedApprox`)
theorem my7_rotation_cells_below (s a k t : Nat) : ∀ i, i ≤ s + k →
    gstCarryS (4^(3^s * (a + 3^k * t))) i = gstCarryS (4^(3^s * a)) i ∧
      gstDigitS (4^(3^s * (a + 3^k * t))) i = gstDigitS (4^(3^s * a)) i := by
  intro i hi
  refine ⟨?_, pb_lift_digit_below s a k t i (by omega)⟩
  have hdvd : 3^i ∣ 3^(s + k + 1) := Nat.pow_dvd_pow 3 (by omega : i ≤ s + k + 1)
  have hL : 4^(3^s * (a + 3^k * t)) % 3^i
      = (4^(3^s * (a + 3^k * t)) % 3^(s+k+1)) % 3^i := (Nat.mod_mod_of_dvd _ hdvd).symm
  have hR : 4^(3^s * a) % 3^i = (4^(3^s * a) % 3^(s+k+1)) % 3^i := (Nat.mod_mod_of_dvd _ hdvd).symm
  unfold gstCarryS
  rw [hL, hR, pb_lift_residue]

/-- **ROTATE ACTS BELOW THE CUT AS THE IDENTITY ON THE BAD APPROXIMATIONS.** -/
-- LABEL: NEW (PB `pb_lift_residue`,`pb_lift_digit_below` x MX3 `mx3SeedApprox`)
theorem my7_rotation_approx_below_cut (s a k t N : Nat) (hN : N ≤ s + k + 1) :
    mx3SeedApprox 0 (4^(3^s * a)) N ↔ mx3SeedApprox 0 (4^(3^s * (a + 3^k * t))) N := by
  unfold mx3SeedApprox
  have hgd : ∀ Y j, gstDigit Y j = gstDigitS Y j := fun Y j => rfl
  constructor
  · intro h j hj
    have h' := h j hj
    rw [my7_seed_carry_eq, hgd] at h'
    have hc := my7_rotation_cells_below s a k t j (by omega)
    rw [my7_seed_carry_eq, hgd, hc.1, hc.2]
    exact h'
  · intro h j hj
    have h' := h j hj
    rw [my7_seed_carry_eq, hgd, (my7_rotation_cells_below s a k t j (by omega)).1,
      (my7_rotation_cells_below s a k t j (by omega)).2] at h'
    rw [my7_seed_carry_eq, hgd]
    exact h'

/-- The top unfold of the approximation: being bad through `N+1` cells is being bad through `N` cells and a
bad cell at row `N`. -/
-- LABEL: NEW (MX3 `mx3SeedApprox`/`GSTSeededAffineBadTrace`; core Lean only)
theorem my7_approx_succ_top (D X N : Nat) :
    mx3SeedApprox D X (N+1) ↔ mx3SeedApprox D X N ∧ GSTBadPair (gstAffineMulCarry 4 D X N) (gstDigit X N) := by
  unfold mx3SeedApprox
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h N (by omega)⟩
  · rintro ⟨h, hN⟩ j hj
    rcases Nat.lt_or_ge j N with h1 | h1
    · exact h j h1
    · have : j = N := by omega
      rw [this]
      exact hN

/-- **A DIGIT TWO IS ACTIVE.**  On a signed cell with digit two the event is SURVIVE or DESTROY. -/
-- LABEL: NEW (S2 `gst_omega_event_survive_iff_raw`,`gst_omega_event_destroy_iff_raw`)
theorem my7_cell_event_of_digit_two (w : GSTOmegaState) (hC : w.parentCarry < 4)
    (hd : w.parentDigit = 2) :
    gstOmegaEventOfState w = GSTOmegaEvent.survive ∨ gstOmegaEventOfState w = GSTOmegaEvent.destroy := by
  by_cases he : gstOmegaParentOutputDigit w = 2
  · exact Or.inl ((gst_omega_event_survive_iff_raw w).2 ⟨hd, he⟩)
  · exact Or.inr ((gst_omega_event_destroy_iff_raw w).2 ⟨hd, he⟩)

/-- The digit-forcing trit: the lift that puts the digit `2` at the cut row. -/
def my7ForcingTrit (d : Nat) : Nat := (2 + 3 - d) % 3

/-- **BOSS'S FORCING, EXACT FORM.**  `Π_t` (= `pbRotate s a k t`, the signed mirror of the physical cell of
the lifted world) has event CREATE or SURVIVE at the cut row **iff** the lifted power has digit two at the
cut row -- iff `t` is the digit-forcing trit of the cut digit `d` of the base state. -/
-- LABEL: NEW (PB `pbRotate_event` x PG `pg_rotation_exchange_iff` x PB `pb_orbit_survive_iff`,`pb_orbit_destroy_iff`)
theorem my7_forcing (s a k t : Nat) (ht : t < 3) :
    (gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.survive ∨
      gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.create)
      ↔ (gstDigitS (gstNavigationConstant s a) k + t) % 3 = 2 := by
  have hi := pg_rotation_exchange_iff s a k t
  have hd : gstDigitS (gstNavigationConstant s a) k < 3 := gst_digitS_lt_three_allS _ _
  constructor
  · intro h
    rcases h with h | h
    · have hr : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.survive :=
        (hi.2.2.1).1 h
      exact ((pb_orbit_survive_iff s a k t ht).1 hr).1
    · have hr : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy :=
        (hi.2.1).1 h
      exact ((pb_orbit_destroy_iff s a k t ht).1 hr).1
  · intro h
    have hdig : gstDigitS (4^(3^s * (a + 3^k * t))) (s + k + 1) = 2 := by
      rw [pb_orbit_digit s a k t ht]; exact h
    have hr : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.survive ∨
        pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy := by
      rw [pbRowEvent_eq]
      exact my7_cell_event_of_digit_two _ (gst_carryS_lt_four_allS _ _) (pbCell_parentDigit _ _ _ ▸ hdig)
    rcases hr with hr | hr
    · exact Or.inl ((hi.2.2.1).2 hr)
    · exact Or.inr ((hi.2.1).2 hr)

-- LABEL: NEW (omega on the forcing trit)
theorem my7_forcing_trit_lt (d : Nat) (hd : d < 3) : my7ForcingTrit d < 3 := by
  unfold my7ForcingTrit
  omega

-- LABEL: NEW (omega on the forcing trit)
theorem my7_forcing_trit_digit (d : Nat) (hd : d < 3) : (d + my7ForcingTrit d) % 3 = 2 := by
  unfold my7ForcingTrit
  omega

/-- **FORCING IN TRIT FORM.**  Among the three lifts of a cut exactly one -- the one by the forcing trit --
makes Π force CREATE or SURVIVE at the cut row. -/
-- LABEL: NEW (PB `pbRotate_event` x PG `pg_rotation_exchange_iff` x PB `pb_orbit_survive_iff`,`pb_orbit_destroy_iff`)
theorem my7_forcing_iff_trit (s a k t : Nat) (ht : t < 3) :
    (gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.survive ∨
      gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.create)
      ↔ t = my7ForcingTrit (gstDigitS (gstNavigationConstant s a) k) := by
  rw [my7_forcing s a k t ht]
  have hd : gstDigitS (gstNavigationConstant s a) k < 3 := gst_digitS_lt_three_allS _ _
  unfold my7ForcingTrit
  omega

/-- The event of Π on a lift that puts digit two at the cut row: SURVIVE on the carry-zero sheet. -/
-- LABEL: NEW (PB `pb_orbit_survive_iff` x PG `pg_rotation_exchange_iff` x S2 raw laws)
theorem my7_forcing_sheet_zero (s a k t : Nat) (ht : t < 3)
    (h2 : (gstDigitS (gstNavigationConstant s a) k + t) % 3 = 2)
    (hc : gstCarryS (4^(3^s * a)) (s + k + 1) % 3 = 0) :
    gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.survive := by
  have hi := pg_rotation_exchange_iff s a k t
  refine (hi.2.2.1).2 ?_
  rw [pb_orbit_survive_iff s a k t ht]
  exact ⟨h2, hc⟩

/-- The event of Π on a lift that puts digit two at the cut row: CREATE on a signed sheet. -/
-- LABEL: NEW (PB `pb_orbit_survive_iff` x PG `pg_rotation_exchange_iff` x S2 raw laws)
theorem my7_forcing_sheet_signed (s a k t : Nat) (ht : t < 3)
    (h2 : (gstDigitS (gstNavigationConstant s a) k + t) % 3 = 2)
    (hc : gstCarryS (4^(3^s * a)) (s + k + 1) % 3 ≠ 0) :
    gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.create := by
  have hi := pg_rotation_exchange_iff s a k t
  refine (hi.2.1).2 ?_
  have hdig : gstDigitS (4^(3^s * (a + 3^k * t))) (s + k + 1) = 2 := by
    rw [pb_orbit_digit s a k t ht]; exact h2
  have hr : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.survive ∨
      pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy := by
    rw [pbRowEvent_eq]
    exact my7_cell_event_of_digit_two _ (gst_carryS_lt_four_allS _ _) (pbCell_parentDigit _ _ _ ▸ hdig)
  rcases hr with hr | hr
  · exfalso
    exact hc ((pb_orbit_survive_iff s a k t ht).1 hr).2
  · exact hr

/-- **WHICH ONE: THE CONSERVED CARRY DECIDES.**  On the forcing lift the event of Π is SURVIVE when the
conserved carry at the cut row is `0 mod 3` (the carry-zero sheet) and CREATE otherwise (a signed sheet). -/
-- LABEL: NEW (PB `pb_orbit_survive_iff` x PG `pg_rotation_exchange_iff` x S2 raw laws)
theorem my7_forcing_sheet (s a k : Nat) :
    (gstCarryS (4^(3^s * a)) (s + k + 1) % 3 = 0 →
        gstOmegaEventOfState (pbRotate s a k (my7ForcingTrit (gstDigitS (gstNavigationConstant s a) k)))
          = GSTOmegaEvent.survive) ∧
    (gstCarryS (4^(3^s * a)) (s + k + 1) % 3 ≠ 0 →
        gstOmegaEventOfState (pbRotate s a k (my7ForcingTrit (gstDigitS (gstNavigationConstant s a) k)))
          = GSTOmegaEvent.create) := by
  have hd : gstDigitS (gstNavigationConstant s a) k < 3 := gst_digitS_lt_three_allS _ _
  exact ⟨my7_forcing_sheet_zero s a k _ (my7_forcing_trit_lt _ hd) (my7_forcing_trit_digit _ hd),
    my7_forcing_sheet_signed s a k _ (my7_forcing_trit_lt _ hd) (my7_forcing_trit_digit _ hd)⟩

/-- The digit of a power at row `p` depends only on its residue mod `3^(p+1)`. -/
-- LABEL: NEW (ErdosTernary2 `digit_identity`)
theorem my7_digit_of_residue (X Y p : Nat) (h : X % 3^(p+1) = Y % 3^(p+1)) :
    gstDigitS X p = gstDigitS Y p := by
  unfold gstDigitS
  rw [digit_identity X p, h]
  exact (digit_identity Y p).symm

/-- **THE ACTUAL EXPONENT AT THE CUT.**  The power of the actual exponent `K` and the power of its rotated
`k`-prefix (prefix `K mod 3^k`, trit `(K / 3^k) mod 3`) have the same residue below the cut row, hence the
same cell at the cut row. -/
-- LABEL: NEW (PB `pb_lift_residue` x core Nat arithmetic)
theorem my7_actual_exponent_residue (s K k : Nat) :
    4^(3^s * K) % 3^(s + k + 2)
      = 4^(3^s * (K % 3^k + 3^k * ((K / 3^k) % 3))) % 3^(s + k + 2) := by
  have h1 : K % 3^k + 3^k * (K / 3^k) = K := Nat.mod_add_div K (3^k)
  have h2 : K / 3^k = (K / 3^k) % 3 + 3 * (K / 3^k / 3) := (Nat.mod_add_div (K / 3^k) 3).symm
  have hpow : 3^(k+1) = 3^k * 3 := Nat.pow_succ 3 k
  have hK : K % 3^k + 3^k * ((K / 3^k) % 3) + 3^(k+1) * (K / 3^(k+1)) = K := by
    rw [hpow, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, ← Nat.div_div_eq_div_mul K (3^k) 3, ← h2, h1]
  have hexp : 3^s * (K % 3^k + 3^k * ((K / 3^k) % 3) + 3^(k+1) * (K / 3^(k+1))) = 3^s * K :=
    congrArg (fun x => 3^s * x) hK
  rw [show s + k + 2 = s + (k+1) + 1 from by omega, ← hexp]
  exact pb_lift_residue s (K % 3^k + 3^k * ((K / 3^k) % 3)) (k+1) (K / 3^(k+1))

/-- **BOSS'S FORCING ON THE ACTUAL EXPONENT, WITH ITS PREMISE NAMED.**  For the exponent `K` at cut `k`:
Π forces CREATE or SURVIVE at the cut row `s + k + 1` **iff** the power `4^(3^s·K)` has digit two there.
The premise of the forcing is therefore itself a digit-two readout at a named row. -/
-- LABEL: NEW (PB `pb_orbit_digit`,`pb_lift_residue` x PG x §4 forcing: the premise of Boss's forcing named)
theorem my7_forcing_actual (s K k : Nat) :
    (gstOmegaEventOfState (pbRotate s (K % 3^k) k ((K / 3^k) % 3)) = GSTOmegaEvent.survive ∨
      gstOmegaEventOfState (pbRotate s (K % 3^k) k ((K / 3^k) % 3)) = GSTOmegaEvent.create)
      ↔ gstDigitS (4^(3^s * K)) (s + k + 1) = 2 := by
  have ht : (K / 3^k) % 3 < 3 := Nat.mod_lt _ (by decide : 0 < 3)
  rw [my7_forcing s _ k _ ht, ← pb_orbit_digit s (K % 3^k) k ((K / 3^k) % 3) ht]
  rw [my7_digit_of_residue _ _ (s + k + 1) (my7_actual_exponent_residue s K k).symm]

/-! ### The two readouts of the bridge, and the necessity of the carry hypothesis -/


/-- The hypothesis `carry < 4` of the cell law is necessary (decidable witness): a cell `(6, 2)` is bad
(carry `6` is neither `0` nor `3`) but its signed mirror is the Happy cell `(0, 2)`. -/
def my7w6 : GSTOmegaState where
  paradoxEnergy := 0
  descent := 0
  childCarry := 0
  childDigit := 0
  affineCarry := 0
  parentCarry := 6
  parentDigit := 2
  bridgeResidue := 0
  cascadeDepth := 0

-- LABEL: NEW (decidable witness; no ingredient theorem)
theorem my7_mirror_bad_cell_needs_carry : mx3BadCell my7w6 ∧ ¬ mx3BadCell (pbMirrorCell my7w6) := by
  refine ⟨?_, ?_⟩ <;> unfold mx3BadCell GSTBadPair <;> decide

/-- **THE TWO READOUTS OF THE BRIDGE `3 = 1 + 2`.**  QW3's row criterion (the digit of the quadrupled power
is two exactly at a two-cell) and its event law (two-cell = CREATE or SURVIVE), read on the physical cell of
the rotated power at the cut row: the *physical* CREATE-or-SURVIVE is a digit two of `4·X` at the cut row;
by the forcing law, the *Π-forced* CREATE-or-SURVIVE is a digit two of `X` itself. -/
-- LABEL: NEW (QW3 `op114_qw3_row_criterion`,`op114_qw3_two_cell_iff_event` x PB `pbCell`)
theorem my7_forcing_readout (s a k t : Nat) (ht : t < 3) :
    (gstOmegaEventOfState (pbCell (4^(3^s * (a + 3^k * t))) (4^(3^s * (a + 3^k * t))) (s + k + 1))
        = GSTOmegaEvent.survive ∨
      gstOmegaEventOfState (pbCell (4^(3^s * (a + 3^k * t))) (4^(3^s * (a + 3^k * t))) (s + k + 1))
        = GSTOmegaEvent.create)
      ↔ digit3 (4 * 4^(3^s * (a + 3^k * t))) (s + k + 1) = 2 := by
  have htwo : op114_qw3_twoCell (carry4 (4^(3^s * (a + 3^k * t))) (s + k + 1))
      (digit3 (4^(3^s * (a + 3^k * t))) (s + k + 1))
      ↔ (gstOmegaEventOfState (pbCell (4^(3^s * (a + 3^k * t))) (4^(3^s * (a + 3^k * t))) (s + k + 1))
          = GSTOmegaEvent.survive ∨
        gstOmegaEventOfState (pbCell (4^(3^s * (a + 3^k * t))) (4^(3^s * (a + 3^k * t))) (s + k + 1))
          = GSTOmegaEvent.create) :=
    op114_qw3_two_cell_iff_event _ _ (gst_carryS_lt_four_allS _ _) (gst_digitS_lt_three_allS _ _) _ rfl rfl
  rw [← htwo]
  exact (op114_qw3_row_criterion _ _).symm

/-- Together with the forcing law: Π forces CREATE or SURVIVE at the cut row iff the *power* has digit two
there, while the physical cell is CREATE or SURVIVE iff the *quadrupled power* has digit two there. -/
-- LABEL: NEW (PB `pb_orbit_digit` x the forcing law `my7_forcing` (PB x PG x S2): the Π-read digit two of the power)
theorem my7_forcing_two_readouts (s a k t : Nat) (ht : t < 3) :
    (gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.survive ∨
      gstOmegaEventOfState (pbRotate s a k t) = GSTOmegaEvent.create)
      ↔ digit3 (4^(3^s * (a + 3^k * t))) (s + k + 1) = 2 := by
  rw [my7_forcing s a k t ht, ← pb_orbit_digit s a k t ht]
  rfl

/-! ## 5. The typed rotation on the six components -/


/-- The rotation keeps the `k`-prefix of the exponent. -/
-- LABEL: NEW (core Nat arithmetic only)
theorem my7Rot_mod (k t b : Nat) : my7Rot k t b % 3^k = b % 3^k := by
  unfold my7Rot
  rw [show 3^(k+1) * (b / 3^(k+1)) = 3^k * (3 * (b / 3^(k+1))) from by
      rw [Nat.pow_succ, Nat.mul_assoc], Nat.add_assoc, ← Nat.mul_add, Nat.add_mul_mod_self_left,
    Nat.mod_mod_of_dvd b (Nat.pow_dvd_pow 3 (Nat.le_refl k))]

/-- A lift of the exponent by a multiple of `3^(k+1)` does not move the power below the cut row. -/
-- LABEL: RESTATEMENT of PB `pb_lift_residue` at cut k+1
theorem my7_pow_residue_lift (s A k M : Nat) :
    4^(3^s * (A + 3^(k+1) * M)) % 3^(s + k + 2) = 4^(3^s * A) % 3^(s + k + 2) := by
  rw [show s + k + 2 = s + (k+1) + 1 from by omega]
  exact pb_lift_residue s A (k+1) M

/-- The rotated power and the power of the lifted prefix have the same residue below the cut row. -/
-- LABEL: NEW (own definition x PB `pb_lift_residue` / core Nat)
theorem my7_rot_residue (s k t b : Nat) :
    4^(3^s * my7Rot k t b) % 3^(s + k + 2)
      = 4^(3^s * (b % 3^k + 3^k * ((b / 3^k % 3 + t) % 3))) % 3^(s + k + 2) :=
  my7_pow_residue_lift s _ k _

/-- The carry of a power at row `p` depends only on its residue mod `3^(p+1)`. -/
-- LABEL: NEW (own definition x PB `pb_lift_residue` / core Nat)
theorem my7_carry_of_residue (X Y p : Nat) (h : X % 3^(p+1) = Y % 3^(p+1)) :
    gstCarryS X p = gstCarryS Y p := by
  unfold gstCarryS
  have hdvd : 3^p ∣ 3^(p+1) := Nat.pow_dvd_pow 3 (by omega)
  rw [← Nat.mod_mod_of_dvd X hdvd, ← Nat.mod_mod_of_dvd Y hdvd, h]

/-- **THE ROTATED POWER AT THE CUT ROW**: the carry at the cut row `s + k + 1` is the same as for the
original exponent; the digit is advanced by exactly the trit `t` (the exponent-trit odometer). -/
-- LABEL: NEW (PB `pb_lift_carry`,`pb_orbit_digit`,`pb_lift_residue` x S4 digit bridge)
theorem my7_rot_cut_cell (s k t b : Nat) :
    gstCarryS (4^(3^s * my7Rot k t b)) (s + k + 1) = gstCarryS (4^(3^s * b)) (s + k + 1) ∧
      gstDigitS (4^(3^s * my7Rot k t b)) (s + k + 1) = (gstDigitS (4^(3^s * b)) (s + k + 1) + t) % 3 := by
  have ht'' : (b / 3^k % 3 + t) % 3 < 3 := Nat.mod_lt _ (by decide : 0 < 3)
  have hu : b / 3^k % 3 < 3 := Nat.mod_lt _ (by decide : 0 < 3)
  have hd : gstDigitS (gstNavigationConstant s (b % 3^k)) k < 3 := gst_digitS_lt_three_allS _ _
  have hresR := my7_rot_residue s k t b
  have hresB := my7_actual_exponent_residue s b k
  rw [show 3^(s + k + 2) = 3^(s + k + 1 + 1) from rfl] at hresR hresB
  refine ⟨?_, ?_⟩
  · rw [my7_carry_of_residue _ _ _ hresR, my7_carry_of_residue _ _ _ hresB,
      pb_lift_carry s (b % 3^k) k ((b / 3^k % 3 + t) % 3), pb_lift_carry s (b % 3^k) k ((b / 3^k) % 3)]
  · rw [my7_digit_of_residue _ _ _ hresR, my7_digit_of_residue _ _ _ hresB,
      pb_orbit_digit s (b % 3^k) k ((b / 3^k % 3 + t) % 3) ht'', pb_orbit_digit s (b % 3^k) k ((b / 3^k) % 3) hu]
    omega

/-- **THE ROTATION CONSERVES THE PARADOX PAST BELOW THE CUT** (S1: the Past is the residue of the prefix;
the rotation keeps the prefix). -/
-- LABEL: NEW (S1 `op114_s1_paradox_past_navigation_power_residueS` x the rotation)
theorem my7_rot_past (s k t b : Nat) (hs : 1 ≤ s) :
    gstParadoxPast s (gstNavigationConstant s (my7Rot k t b)) k
      = gstParadoxPast s (gstNavigationConstant s b) k := by
  have h1 := op114_s1_paradox_past_navigation_power_residueS s (my7Rot k t b) k hs
  have h2 := op114_s1_paradox_past_navigation_power_residueS s b k hs
  rw [my7Rot_mod k t b] at h1
  exact Nat.add_left_cancel (h1.trans h2.symm)

/-- **THE SIX COMPONENTS UNDER Π_λ** (DIR:22 `(E,t,p,C,N,W) → (E′,t′,p′,C′,N′,W′)`): time, position and
cut-row carry are preserved; the Navigation constant, the cut word and the energy are those of the
rotated exponent class. -/
-- LABEL: NEW (PB x S1 x ErdosTernary2 read on the six components of the rotated world)
theorem my7_pi_tuple (lam : PiLambda) (s b : Nat) :
    (piWorld s ((my7Pi lam).rotate b) lam.cut).t = (piWorld s b lam.cut).t ∧
      (piWorld s ((my7Pi lam).rotate b) lam.cut).p = (piWorld s b lam.cut).p ∧
      (piWorld s ((my7Pi lam).rotate b) lam.cut).C = (piWorld s b lam.cut).C ∧
      (piWorld s ((my7Pi lam).rotate b) lam.cut).N = gstNavigationConstant s ((my7Pi lam).rotate b) ∧
      (piWorld s ((my7Pi lam).rotate b) lam.cut).E
        = 1 + 3^(s+1) * (piWorld s ((my7Pi lam).rotate b) lam.cut).N := by
  refine ⟨rfl, rfl, ?_, rfl, my7_piworld_energy s _ lam.cut⟩
  show gstCarryS (4^(3^s * ((my7Pi lam).rotate b))) (s + lam.cut + 1)
      = gstCarryS (4^(3^s * b)) (s + lam.cut + 1)
  exact (my7_rot_cut_cell s lam.cut lam.trit b).1

/-- The digit at the cut row of the rotated world is the cut-row digit advanced by the trit of λ. -/
-- LABEL: NEW (PB x S1 x ErdosTernary2 read on the six components of the rotated world)
theorem my7_pi_tuple_digit (lam : PiLambda) (s b : Nat) :
    gstDigitS (4^(3^s * ((my7Pi lam).rotate b))) (s + lam.cut + 1)
      = (gstDigitS (4^(3^s * b)) (s + lam.cut + 1) + lam.trit) % 3 :=
  (my7_rot_cut_cell s lam.cut lam.trit b).2

/-- The Past below the cut is preserved by the typed rotation (`1 ≤ s`). -/
-- LABEL: NEW (PB x S1 x ErdosTernary2 read on the six components of the rotated world)
theorem my7_pi_tuple_past (lam : PiLambda) (s b : Nat) (hs : 1 ≤ s) :
    gstParadoxPast s (gstNavigationConstant s ((my7Pi lam).rotate b)) lam.cut
      = gstParadoxPast s (gstNavigationConstant s b) lam.cut :=
  my7_rot_past s lam.cut lam.trit b hs

#print axioms my7Pi_rotate
#print axioms my7Pi_mirrorCell
#print axioms my7Pi_onCell
#print axioms my7Pi_pastDepth
#print axioms my7_pi_conserves_mirror
#print axioms my7_pi_conserves_rotate
#print axioms my7_pi_conserves_composition
#print axioms my7_pi_preserves
#print axioms my7_pi_preserves_past
#print axioms my7_piworld_energy
#print axioms my7_piworld_cut_word
#print axioms my7_pi_return_mirror
#print axioms my7_pi_return_event
#print axioms my7Rot_involutive
#print axioms my7Rot_bijection
#print axioms my7_pi_event_mirror_fixed
#print axioms my7_bad_iff_not_survive
#print axioms my7_mirror_bad_cell
#print axioms my7_mirror_gate
#print axioms my7_step_zero
#print axioms my7_orbit_shiftN
#print axioms my7_orbit_fixed
#print axioms my7_bad_space_of_eventually_fixed
#print axioms my7_bad_space_w0
#print axioms my7_happy_cell_w0_mirror_1
#print axioms my7_mirror_exits_w0
#print axioms my7_mirror_not_invariant
#print axioms my7_mirror_signed
#print axioms my7_step_digit_invariant
#print axioms my7_step_carry_mirror
#print axioms my7_step_not_equivariant
#print axioms my7MirrorPow_succ
#print axioms my7MirrorPow_add
#print axioms my7MirrorPow_three
#print axioms my7MirrorPow_period
#print axioms my7_stable_subset
#print axioms my7_stable_pi
#print axioms my7_stable_iff_three
#print axioms my7_stable_signed
#print axioms my7_stable_largest
#print axioms my7_stable_eq
#print axioms my7_w0_not_stable
#print axioms my7_in_space_of_bounded
#print axioms my7_four_in_space
#print axioms my7_not_in_space_of_exit
#print axioms my7_rotation_not_invariant
#print axioms my7_rotation_not_invariant_four
#print axioms my7_seed_carry_eq
#print axioms my7_rotation_cells_below
#print axioms my7_rotation_approx_below_cut
#print axioms my7_approx_succ_top
#print axioms my7_cell_event_of_digit_two
#print axioms my7_forcing
#print axioms my7_forcing_trit_lt
#print axioms my7_forcing_trit_digit
#print axioms my7_forcing_iff_trit
#print axioms my7_forcing_sheet_zero
#print axioms my7_forcing_sheet_signed
#print axioms my7_forcing_sheet
#print axioms my7_digit_of_residue
#print axioms my7_actual_exponent_residue
#print axioms my7_forcing_actual
#print axioms my7_mirror_bad_cell_needs_carry
#print axioms my7_forcing_readout
#print axioms my7_forcing_two_readouts
#print axioms my7Rot_mod
#print axioms my7_pow_residue_lift
#print axioms my7_rot_residue
#print axioms my7_carry_of_residue
#print axioms my7_rot_cut_cell
#print axioms my7_rot_past
#print axioms my7_pi_tuple
#print axioms my7_pi_tuple_digit
#print axioms my7_pi_tuple_past
