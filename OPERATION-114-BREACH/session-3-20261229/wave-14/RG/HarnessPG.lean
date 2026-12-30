-- HARNESS PRELUDE for seat RG (Operation 114, wave 14: repair of the PG deliverable).  NOT A DELIVERABLE, seat directory only (wave-14/RG).
-- Purpose: elaborate + kernel-check PGDivisionGNavigationLaw.lean on core Lean 4.33 WITHOUT Mathlib in
-- this sandbox (the monolith imports Mathlib, so it cannot be built here).  Contents: (1) VERBATIM copies of the
-- repository definitions the file unfolds (line numbers given); (2) the ingredient theorem statements as `axiom`
-- stand-ins, extracted programmatically from the real sources by mk_harness.py (whitespace-normalized verbatim).
-- The harness copy of the deliverable differs from the deliverable ONLY in its import block (see mk_harness.sh).

-- Mathlib (not repository mathematics): the monolith's `Function.Involutive` (L8078) is Mathlib's definition.
def Function.Involutive {α : Type} (f : α → α) : Prop := ∀ x : α, f (f x) = x

-- ===================== (1) verbatim definition copies =====================
-- ErdosTernary2.lean L8993
def gstDigitS (R p : Nat) : Nat := R / 3^p % 3

-- ErdosTernary2.lean L8991
def gstCarryS (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p

-- ErdosTernary2.lean L4874
def gstOutputDigit (C d : Nat) : Nat := (C + 4 * d) % 3

-- ErdosTernary2.lean L5102
def gstNavigationConstant (s b : Nat) : Nat :=
  4^(3^s * b) / 3^(s+1)

-- ErdosTernary2.lean L255
def c : Nat → Nat := fun j =>
  match j with
  | 0 => 7
  | 1 => 7
  | j+2 => c (j+1) + 3^(j+2) * (c (j+1))^2 + 3^(2*(j+1)+1) * (c (j+1))^3

-- ErdosTernary2.lean L6827
def gstInfiniteParadoxEnergy (t T j : Nat) : Nat :=
  1 + 3^(t+1+j) * (T / 3^j) + 3^(t+1) * (T % 3^j)

-- ErdosTernary2.lean L6844
structure GSTOmegaState where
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

-- ErdosTernary2.lean L8023
inductive GSTOmegaEvent
  | create
  | destroy
  | survive
  | neither
  deriving Repr, DecidableEq

-- ErdosTernary2.lean L8030
def gstOmegaParentOutputDigit (w : GSTOmegaState) : Nat :=
  gstOutputDigit w.parentCarry w.parentDigit

-- ErdosTernary2.lean L8033
def gstOmegaEventOfState (w : GSTOmegaState) : GSTOmegaEvent :=
  let d := w.parentDigit
  let e := gstOmegaParentOutputDigit w
  if d = 2 then
    if e = 2 then .survive else .destroy
  else
    if e = 2 then .create else .neither

-- ErdosTernary2.lean L8066
def GSTOmegaEvent.mirror : GSTOmegaEvent → GSTOmegaEvent
  | .create => .destroy
  | .destroy => .create
  | .survive => .survive
  | .neither => .neither

-- ErdosTernary2.lean L8072
def GSTOmegaEvent.Active : GSTOmegaEvent → Prop
  | .create => True
  | .destroy => True
  | .survive => True
  | .neither => False

-- ErdosTernary2.lean L8274
def gstParadoxOrigin : Nat := 1

-- ErdosTernary2.lean L8276
def gstParadoxFuture (t T j : Nat) : Nat :=
  3^(t+1+j) * (T / 3^j)

-- ErdosTernary2.lean L8279
def gstParadoxPast (t T j : Nat) : Nat :=
  3^(t+1) * (T % 3^j)

-- PBDivisionBTransformationLaw.lean
-- L29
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

-- L41
def pbRowEvent (R p : Nat) : GSTOmegaEvent := gstOmegaEventOfState (pbCell R R p)

-- L90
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

-- L464
def pbRotate (s a k t : Nat) : GSTOmegaState :=
  pbMirrorCell (pbCell (4^(3^s * (a + 3^k * t))) (4^(3^s * (a + 3^k * t))) (s + k + 1))

-- ===================== (2) ingredient statements: axiom stand-ins =====================
-- ErdosTernary2.lean L5220
axiom gst_navigation_decomposition (s b : Nat) (hs : 1 ≤ s) :
    4^(3^s * b) = 1 + 3^(s+1) * gstNavigationConstant s b

-- ErdosTernary2.lean L5320
axiom gst_navigation_constant_b1_recurrence (s m : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (1 + 3*m) =
      c s + 3 * 4^(3^s) * gstNavigationConstant (s+1) m

-- ErdosTernary2.lean L5378
axiom gst_navigation_constant_general_recurrence
    (s k m : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (1 + 3^k*m) =
      c s + 3^k * 4^(3^s) * gstNavigationConstant (s+k) m

-- ErdosTernary2.lean L5845
axiom gstNavigationConstant_one (s : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s 1 = c s

-- ErdosTernary2.lean L371
axiom lte_identity (j : Nat) (hj : 1 ≤ j) :
    4^(3^j) = 1 + 3^(j+1) * c j

-- ErdosTernary2.lean L6830
axiom gst_infinite_paradox_energy_conservation (t T j : Nat) :
    gstInfiniteParadoxEnergy t T j = 1 + 3^(t+1) * T

-- ErdosTernary2.lean L8282
axiom gst_infinite_paradox_energy_split (t T j : Nat) :
    gstInfiniteParadoxEnergy t T j =
      gstParadoxOrigin + gstParadoxFuture t T j + gstParadoxPast t T j

-- ErdosTernary2.lean L5815
axiom gst_navigation_constant_mul3 (s m : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (3*m) = 3 * gstNavigationConstant (s+1) m

-- ErdosTernary2.lean L8078
axiom gst_omega_event_mirror_involutive :
    Function.Involutive GSTOmegaEvent.mirror

-- ErdosTernary2.lean L8083
axiom gst_omega_active_mirror_fixed_iff_survive (e : GSTOmegaEvent) :
    e.Active ∧ e.mirror = e ↔ e = .survive

-- ErdosTernary2.lean L8087
axiom gst_omega_active_nonfixed_iff_create_or_destroy (e : GSTOmegaEvent) :
    e.Active ∧ e.mirror ≠ e ↔ e = .create ∨ e = .destroy

-- ErdosTernary2.lean L14671
axiom gst_carryS_lt_four_allS (R p : Nat) :
    gstCarryS R p < 4

-- ErdosTernary2.lean L14678
axiom gst_digitS_lt_three_allS (R p : Nat) :
    gstDigitS R p < 3

-- ErdosTernary2.lean L11009
axiom gst_canonical_origin_cut_multiplier_mod3S
    (s a : Nat) :
    4^(3^s*a) % 3 = 1

-- GSTGraphV2OmegaWaveLaw.lean L138: `omegaCutWord` is a Mathlib Finset definition; in the harness it is an
-- opaque constant (the deliverable never unfolds it, it reads it only through `omega_cut_factor` below).
namespace GSTGraphV2OmegaWaveLaw
axiom omegaCutWord (a core : Nat) : Nat

-- GSTGraphV2OmegaWaveLaw.lean
axiom omega_cut_factor (a core : Nat) :
    4^(3^a * core) =
      1 + 3^(a+1) * omegaCutWord a core

end GSTGraphV2OmegaWaveLaw


-- S1NavigationParadox.lean L43
axiom op114_s1_paradox_past_navigation_power_residueS
    (t n K : Nat) (ht : 1 ≤ t) :
    1 + gstParadoxPast t (gstNavigationConstant t n) K =
      4^(3^t * (n % 3^K)) % 3^(t+1+K)

-- S2MirrorLaw.lean L101
axiom gst_mirror_exchanges_create_destroy (w : GSTOmegaState) :
    (gstOmegaEventOfState w = GSTOmegaEvent.create → (gstOmegaEventOfState w).mirror = GSTOmegaEvent.destroy) ∧
      (gstOmegaEventOfState w = GSTOmegaEvent.destroy → (gstOmegaEventOfState w).mirror = GSTOmegaEvent.create)

-- S2MirrorLaw.lean L26
axiom gst_omega_event_create_iff_raw (w : GSTOmegaState) :
    gstOmegaEventOfState w = GSTOmegaEvent.create ↔
      (w.parentDigit ≠ 2 ∧ gstOmegaParentOutputDigit w = 2)

-- S2MirrorLaw.lean L54
axiom gst_omega_event_destroy_iff_raw (w : GSTOmegaState) :
    gstOmegaEventOfState w = GSTOmegaEvent.destroy ↔
      (w.parentDigit = 2 ∧ gstOmegaParentOutputDigit w ≠ 2)

-- PBDivisionBTransformationLaw.lean L350
axiom pb_orbit_survive_iff (s a k t : Nat) (ht : t < 3) :
    pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.survive ↔
      (gstDigitS (gstNavigationConstant s a) k + t) % 3 = 2 ∧
        gstCarryS (4^(3^s * a)) (s + k + 1) % 3 = 0

-- PBDivisionBTransformationLaw.lean L427
axiom pb_orbit_mirror_create_to_destroy (s a k t t' : Nat) (ht : t < 3)
    (ht' : t' = (t + gstCarryS (4^(3^s * a)) (s + k + 1)) % 3)
    (h : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.create) :
    pbRowEvent (4^(3^s * (a + 3^k * t'))) (s + k + 1) = GSTOmegaEvent.destroy

-- PBDivisionBTransformationLaw.lean L443
axiom pb_orbit_mirror_destroy_to_create (s a k t t' : Nat) (ht : t < 3)
    (ht' : t' = (t + (3 - gstCarryS (4^(3^s * a)) (s + k + 1) % 3)) % 3)
    (h : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy) :
    pbRowEvent (4^(3^s * (a + 3^k * t'))) (s + k + 1) = GSTOmegaEvent.create

-- PBDivisionBTransformationLaw.lean L116
axiom pbMirrorCell_event (w : GSTOmegaState) (hd : w.parentDigit < 3) :
    gstOmegaEventOfState (pbMirrorCell w) = (gstOmegaEventOfState w).mirror

-- PBDivisionBTransformationLaw.lean L185
axiom pbMirrorCell_returns_event (w : GSTOmegaState) (hd : w.parentDigit < 3) :
    gstOmegaEventOfState (pbMirrorCell (pbMirrorCell w)) = gstOmegaEventOfState w

-- PBDivisionBTransformationLaw.lean L478
axiom pbRotate_event (s a k t : Nat) :
    gstOmegaEventOfState (pbRotate s a k t)
      = (pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1)).mirror

-- PBDivisionBTransformationLaw.lean L517
axiom pbRotate_returns_event (s a k t : Nat) :
    gstOmegaEventOfState (pbMirrorCell (pbRotate s a k t))
      = pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1)

-- PBDivisionBTransformationLaw.lean L499
axiom pbRotate_realized_create (s a k t t' : Nat) (ht : t < 3)
    (ht' : t' = (t + gstCarryS (4^(3^s * a)) (s + k + 1)) % 3)
    (h : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.create) :
    gstOmegaEventOfState (pbRotate s a k t)
      = pbRowEvent (4^(3^s * (a + 3^k * t'))) (s + k + 1)

-- PBDivisionBTransformationLaw.lean L507
axiom pbRotate_realized_destroy (s a k t t' : Nat) (ht : t < 3)
    (ht' : t' = (t + (3 - gstCarryS (4^(3^s * a)) (s + k + 1) % 3)) % 3)
    (h : pbRowEvent (4^(3^s * (a + 3^k * t))) (s + k + 1) = GSTOmegaEvent.destroy) :
    gstOmegaEventOfState (pbRotate s a k t)
      = pbRowEvent (4^(3^s * (a + 3^k * t'))) (s + k + 1)
