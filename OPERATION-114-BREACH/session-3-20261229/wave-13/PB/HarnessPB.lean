-- HARNESS PRELUDE for seat PB (Operation 114, wave 13).  NOT A DELIVERABLE, seat directory only.
-- Purpose: elaborate + kernel-check PBDivisionBTransformationLaw.lean on core Lean 4.33 WITHOUT
-- Mathlib in this sandbox (the monolith imports Mathlib, so it cannot be built here).
-- Contents: (1) VERBATIM copies of the repository definitions the file unfolds (line numbers given);
-- (2) the ingredient theorem statements as `axiom` stand-ins, copied verbatim.  The harness copy of the
-- deliverable differs from the deliverable ONLY in its import block (see mk_harness.sh).

-- Mathlib (not repository mathematics): the monolith's `Function.Involutive` (L8078) is Mathlib's
-- `def Function.Involutive (f : α → α) : Prop := ∀ x, f (f x) = x`; stand-in for the kernel check only.
def Function.Involutive {α : Type} (f : α → α) : Prop := ∀ x : α, f (f x) = x

-- ===================== (1) verbatim definition copies =====================
-- ErdosTernary2.lean L4769
def gstDigit (R p : Nat) : Nat := R / 3^p % 3

-- ErdosTernary2.lean L4874
def gstOutputDigit (C d : Nat) : Nat := (C + 4 * d) % 3

-- ErdosTernary2.lean L5102
def gstNavigationConstant (s b : Nat) : Nat :=
  4^(3^s * b) / 3^(s+1)

-- ErdosTernary2.lean L6827
def gstInfiniteParadoxEnergy (t T j : Nat) : Nat :=
  1 + 3^(t+1+j) * (T / 3^j) + 3^(t+1) * (T % 3^j)

-- ErdosTernary2.lean L6844
/-- The exact nine-coordinate state of the residual GST graph. -/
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

-- ErdosTernary2.lean L8276
def gstParadoxFuture (t T j : Nat) : Nat :=
  3^(t+1+j) * (T / 3^j)

-- ErdosTernary2.lean L8279
def gstParadoxPast (t T j : Nat) : Nat :=
  3^(t+1) * (T % 3^j)

-- ErdosTernary2.lean L8991
def gstCarryS (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p

-- ErdosTernary2.lean L8993
def gstDigitS (R p : Nat) : Nat := R / 3^p % 3

-- ErdosTernary2.lean L13005
def gstCellMassV2S (C d : Nat) : Nat := C + 4*d

-- ErdosTernary2.lean L13007
def gstCellOutputV2S (C d : Nat) : Nat := (C + 4*d) % 3

namespace GSTCanonicalSevenAxisBridge
-- GSTCanonicalSevenAxisBridge.lean L22
def digit3 (R p : Nat) : Nat := R / 3^p % 3
end GSTCanonicalSevenAxisBridge

-- ===================== (2) ingredient statements: axiom stand-ins =====================
-- ErdosTernary2.lean L6830
axiom gst_infinite_paradox_energy_conservation (t T j : Nat) :
    gstInfiniteParadoxEnergy t T j = 1 + 3^(t+1) * T
-- ErdosTernary2.lean L8044
axiom gst_omega_event_survive_iff_raw (w : GSTOmegaState) :
    gstOmegaEventOfState w = .survive ↔
      w.parentDigit = 2 ∧ gstOmegaParentOutputDigit w = 2
-- ErdosTernary2.lean L8078
axiom gst_omega_event_mirror_involutive :
    Function.Involutive GSTOmegaEvent.mirror
-- ErdosTernary2.lean L4248
axiom four_mul_digit_equation (X p : Nat) (hp : 1 ≤ p) :
    (4 * X) / 3^p % 3 = (X / 3^p % 3 + (4 * (X % 3^p)) / 3^p) % 3
-- ErdosTernary2.lean L14671
axiom gst_carryS_lt_four_allS (R p : Nat) :
    gstCarryS R p < 4
-- ErdosTernary2.lean L14678
axiom gst_digitS_lt_three_allS (R p : Nat) :
    gstDigitS R p < 3
-- ErdosTernary2.lean L13020
axiom gst_cell_survive_iff_massV2S
    (C d : Nat) (hC : C < 4) (hd : d < 3) :
    (d = 2 ∧ gstCellOutputV2S C d = 2) ↔
      (gstCellMassV2S C d = 8 ∨ gstCellMassV2S C d = 11)
-- ErdosTernary2.lean L13031
axiom gst_cell_create_iff_massV2S
    (C d : Nat) (hC : C < 4) (hd : d < 3) :
    (d ≠ 2 ∧ gstCellOutputV2S C d = 2) ↔
      (gstCellMassV2S C d = 2 ∨ gstCellMassV2S C d = 5)
-- ErdosTernary2.lean L13042
axiom gst_cell_destroy_iff_massV2S
    (C d : Nat) (hC : C < 4) (hd : d < 3) :
    (d = 2 ∧ gstCellOutputV2S C d ≠ 2) ↔
      (gstCellMassV2S C d = 9 ∨ gstCellMassV2S C d = 10)

-- GSTBladeWave.lean L4 (its own `open`): the statements below name `digit3` unqualified.
open GSTCanonicalSevenAxisBridge (digit3)

namespace GSTBladeWave
-- GSTBladeWave.lean L56
axiom digit3_mod_pow (R j : Nat) :
    digit3 R j = (R % 3^(j+1)) / 3^j % 3
-- GSTBladeWave.lean L72
axiom digit3_congr {R₁ R₂ j : Nat}
    (h : R₁ % 3^(j+1) = R₂ % 3^(j+1)) :
    digit3 R₁ j = digit3 R₂ j
-- GSTBladeWave.lean L223
axiom wave_mod (a n core t : Nat) :
    4^(3^a * (core + 3^n * t)) % 3^(a+n+1)
      = 4^(3^a * core) % 3^(a+n+1)
end GSTBladeWave

-- S2MirrorLaw.lean L14
axiom gst_omega_event_of_state_eq_if (w : GSTOmegaState) :
    gstOmegaEventOfState w =
      (if w.parentDigit = 2 then
         (if gstOmegaParentOutputDigit w = 2 then
            GSTOmegaEvent.survive else GSTOmegaEvent.destroy)
       else
         (if gstOmegaParentOutputDigit w = 2 then
            GSTOmegaEvent.create else GSTOmegaEvent.neither))
-- S2MirrorLaw.lean L26
axiom gst_omega_event_create_iff_raw (w : GSTOmegaState) :
    gstOmegaEventOfState w = GSTOmegaEvent.create ↔
      (w.parentDigit ≠ 2 ∧ gstOmegaParentOutputDigit w = 2)
-- S2MirrorLaw.lean L54
axiom gst_omega_event_destroy_iff_raw (w : GSTOmegaState) :
    gstOmegaEventOfState w = GSTOmegaEvent.destroy ↔
      (w.parentDigit = 2 ∧ gstOmegaParentOutputDigit w ≠ 2)
-- S2MirrorLaw.lean L83
axiom gst_omega_parent_output_digit_eq_cell_outputV2S (w : GSTOmegaState) :
    gstOmegaParentOutputDigit w = gstCellOutputV2S w.parentCarry w.parentDigit
-- S2MirrorLaw.lean L109
axiom gst_mirror_moving_event_iff_create_or_destroy_massV2S
    (w : GSTOmegaState)
    (hC : w.parentCarry < 4) (hd : w.parentDigit < 3)
    (hout : gstOmegaParentOutputDigit w = gstCellOutputV2S w.parentCarry w.parentDigit) :
    (gstOmegaEventOfState w).Active ∧ (gstOmegaEventOfState w).mirror ≠ gstOmegaEventOfState w ↔
      (gstCellMassV2S w.parentCarry w.parentDigit = 2 ∨ gstCellMassV2S w.parentCarry w.parentDigit = 5) ∨
      (gstCellMassV2S w.parentCarry w.parentDigit = 9 ∨ gstCellMassV2S w.parentCarry w.parentDigit = 10)

-- S4OdometerCutLaw.lean L14
axiom op114_s4_digit3_eq_gstDigitS (R p : Nat) :
    GSTCanonicalSevenAxisBridge.digit3 R p = gstDigitS R p
-- S4OdometerCutLaw.lean L20
axiom op114_s4_navigation_digit_is_power_digit (s b k : Nat) :
    gstDigitS (gstNavigationConstant s b) k = gstDigitS (4^(3^s * b)) (s + k + 1)
-- S4OdometerCutLaw.lean L43
axiom op114_s4_odometer_law (p m a : Nat) (ha : a < 3) :
    gstDigitS (4^(m + a * 3^p)) (p + 1) = (gstDigitS (4^m) (p + 1) + a) % 3
-- S4OdometerCutLaw.lean L53
axiom op114_s4_lift_exponentS (s a k m : Nat) :
    3^s * (a + 3^k * m) = 3^s * a + 3^(s + k) * m
-- S4OdometerCutLaw.lean L138
axiom op114_s4_navigation_cut_law_via_odometerS (s a k m : Nat) :
    gstDigitS (gstNavigationConstant s (a + 3^k * m)) k =
      (gstDigitS (gstNavigationConstant s a) k + m % 3) % 3

-- S1NavigationParadox.lean L43
axiom op114_s1_paradox_past_navigation_power_residueS
    (t n K : Nat) (ht : 1 ≤ t) :
    1 + gstParadoxPast t (gstNavigationConstant t n) K =
      4^(3^t * (n % 3^K)) % 3^(t+1+K)
