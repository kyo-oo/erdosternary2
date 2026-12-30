-- MOCK HEADER for seat S6 (Operation 114).  LOCAL CORE-LEAN HARNESS ONLY -- NOT A DELIVERABLE.
-- It contains (1) verbatim copies of the repository DEFINITIONS that the S6 proofs unfold, and
-- (2) the exact STATEMENTS of the ingredient theorems, declared as `axiom`s (stand-ins for the real
--     constants, which are machine-checked on GitHub with Mathlib; the mock is a test device only).
-- No sorry, no admit, no axiom, no native_decide, no set_option.  The S6 proof bodies are appended
-- byte-identical.  The deliverable file S6GhostRayLockLaw.lean imports the real
-- modules instead.
import Init.Data.Int.OfNat
import Init.Data.Int.DivMod
import Init.Data.Int.Pow
import Init.Omega
import Init.Tactics

notation "ℤ" => Int

/-! ### verbatim definitions -/

-- GSTCanonicalSevenAxisBridge.lean L10-L48
namespace GSTCanonicalSevenAxisBridge

inductive Space
  | null
  | altMinus
  | gstPlus
  deriving Repr, DecidableEq

def spaceOfCarry (C : Nat) : Space :=
  if C = 0 then .null else if C = 3 then .gstPlus else .altMinus

/-- Ternary information coordinate of one exact natural energy. -/
def digit3 (R p : Nat) : Nat := R / 3^p % 3

/-- x4 carry coordinate of one exact natural energy. -/
def carry4 (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p

structure Vertex where
  horizontal : Nat
  horizontalNext : Nat
  vertical : Nat
  carry : Nat
  space : Space
  digit : Nat
  descent : Nat
  nextDescent : Nat
  deriving Repr

/-- The actual perfect-power sheet sampled in x4 horizontal stride. -/
def vertex (E t p : Nat) : Vertex where
  horizontal := t
  horizontalNext := t + 1
  vertical := p
  carry := carry4 (4^t * E) p
  space := spaceOfCarry (carry4 (4^t * E) p)
  digit := digit3 (4^t * E) p
  descent := (4^t * E) / 3^p
  nextDescent := (4^t * E) / 3^(p+1)

-- helpers used only by the non-`seven` fields of a cell (values irrelevant here)
def event (_C _d : Nat) : Nat := 0
end GSTCanonicalSevenAxisBridge

-- GSTU2DEventTransport.lean L11
namespace GSTU2DEventTransport
def HappyCell (C d : Nat) : Prop :=
  d = 2 ∧ (C = 0 ∨ C = 3)
end GSTU2DEventTransport

-- GSTCanonicalTailStateIso.lean L9-L16
namespace GSTCanonicalTailStateIso
def digit3 (N p : Nat) : Nat := (N / 3^p) % 3
def carry4 (N p : Nat) : Nat := (4 * (N % 3^p)) / 3^p
def HappyCell (C d : Nat) : Prop := d = 2 ∧ (C = 0 ∨ C = 3)
end GSTCanonicalTailStateIso

-- GSTGraphV2CoupledUFlux.lean L39-L41, L128-L134
namespace GSTGraphV2CoupledUFlux

def jumpWith
    (charge : Nat → Int) (nextCarry : Nat → Nat → Nat)
    (C d : Nat) : Int :=
  3 * charge (nextCarry C d) - charge C - 24 * (d : Int)

def gstStepCarryExact (C d : Nat) : Nat := (C + 4*d) / 3

def gstUChargeExact (C : Nat) : Int :=
  if C = 0 then 5 else if C = 3 then 21 else 15

def gstUJumpExact (C d : Nat) : Int :=
  jumpWith gstUChargeExact gstStepCarryExact C d

/-- GSTGraphV2CoupledUFlux.lean L136 (proved there by `decide`; reproduced identically). -/
theorem gst_u_jump_exact_table :
    gstUJumpExact 0 0 = 10 ∧
    gstUJumpExact 0 1 = 16 ∧
    gstUJumpExact 0 2 = -8 ∧
    gstUJumpExact 1 0 = 0 ∧
    gstUJumpExact 1 1 = 6 ∧
    gstUJumpExact 1 2 = 0 ∧
    gstUJumpExact 2 0 = 0 ∧
    gstUJumpExact 2 1 = 6 ∧
    gstUJumpExact 2 2 = 0 ∧
    gstUJumpExact 3 0 = 24 ∧
    gstUJumpExact 3 1 = 0 ∧
    gstUJumpExact 3 2 = -6 := by
  decide
end GSTGraphV2CoupledUFlux

-- GSTGraphV2InfiniteControl.lean L28-L52
namespace GSTGraphV2InfiniteControl

/-- One enriched cell of the main infinite GST V2 graph. -/
structure InfiniteCell where
  seven : GSTCanonicalSevenAxisBridge.Vertex
  eventCode : Nat
  uCharge : Int
  mixedCharge : Int
  crossingCharge : Int
  survive : Int
  deriving Repr

-- stand-ins for the observables attached to the non-`seven` fields (values irrelevant here)
def mixedDensity (_C _d : Nat) : Int := 0
def crossDensity (_C _d : Nat) : Int := 0
def surviveI (_C _d : Nat) : Int := 0

/-- Enrich one canonical seven-axis vertex with all green charge observables. -/
def cell (E t p : Nat) : InfiniteCell :=
  let v := GSTCanonicalSevenAxisBridge.vertex E t p
  {
    seven := v
    eventCode := GSTCanonicalSevenAxisBridge.event v.carry v.digit
    uCharge := GSTGraphV2CoupledUFlux.gstUChargeExact v.carry
    mixedCharge := mixedDensity v.carry v.digit
    crossingCharge := crossDensity v.carry v.digit
    survive := surviveI v.carry v.digit
  }

/-- The main graph is genuinely all-depth in both arithmetic directions. -/
def graph (E : Nat) : Nat → Nat → InfiniteCell :=
  fun t p => cell E t p
end GSTGraphV2InfiniteControl

-- GSTPerfectPowerTailNavigation.lean L13
namespace GSTPerfectPowerTailNavigation
def canonicalTail (s b : Nat) : Nat :=
  4^(3^s * b) / 3^(s+1)
end GSTPerfectPowerTailNavigation

-- GSTCanonicalTailLTE.lean L9
namespace GSTCanonicalTailLTE
def lteCoeff : Nat → Nat
  | 0 => 1
  | r+1 =>
      let c := lteCoeff r
      c + 3^(r+1) * c^2 + 3^(2*r+1) * c^3
end GSTCanonicalTailLTE

-- GSTTowerFire.lean L50
namespace GSTTowerFire
def c (n : Nat) : Nat := (4^(3^n) - 1) / 3^(n+1)
end GSTTowerFire

-- GSTFourPowerDirectResidue.lean L9, L14
namespace GSTFourPowerDirectResidue
def digit3 (R p : Nat) : Nat := R / 3^p % 3
def lteCoeff : Nat → Nat
  | 0 => 1
  | r+1 =>
      let c := lteCoeff r
      c + 3^(r+1) * c^2 + 3^(2*r+1) * c^3
end GSTFourPowerDirectResidue

-- GSTFourPowerDirectResidue81.lean L13
namespace GSTFourPowerDirectResidue81
def RowFourClass (r : Nat) : Prop :=
  r = 8 ∨ r = 20 ∨ r = 41 ∨ r = 42 ∨ r = 51 ∨ r = 52 ∨ r = 53 ∨
  r = 54 ∨ r = 55 ∨ r = 56 ∨ r = 57 ∨ r = 58 ∨ r = 66 ∨ r = 76
end GSTFourPowerDirectResidue81

-- GSTGhostRayExclusion.lean L46
namespace GSTGhostRay
def GhostRay (u : Nat) : Prop :=
  ∀ k : Nat, 3 ≤ k →
    3^(k-1) ≤ (GSTTowerFire.c (k-1) * u) % 3^k
    ∧ (GSTTowerFire.c (k-1) * u) % 3^k < 2 * 3^(k-1)
end GSTGhostRay

-- GSTPrefixOneSeedCore.lean L18, L21
namespace GSTPrefixOneSeedCore
def unitTail (s : Nat) : Nat := GSTPerfectPowerTailNavigation.canonicalTail s 1
def prefixOffset (s : Nat) : Nat := unitTail s / 3
end GSTPrefixOneSeedCore

-- ErdosTernary2.lean L255-L259 (the monolith's LTE coefficient)
def c : Nat → Nat := fun j =>
  match j with
  | 0 => 7
  | 1 => 7
  | j+2 => c (j+1) + 3^(j+2) * (c (j+1))^2 + 3^(2*(j+1)+1) * (c (j+1))^3

-- GSTFourPowerDirectExistence.lean L19, L26
namespace GSTFourPowerDirectExistence
def CommonTwo (K : Nat) : Prop :=
  ∃ p : Nat, 1 ≤ p ∧
    GSTFourPowerDirectResidue.digit3 (4^K) p = 2 ∧
    GSTFourPowerDirectResidue.digit3 (4^(K+1)) p = 2
def FourPowerDirectExistence : Prop :=
  ∀ K : Nat, 5 ≤ K → K ≠ 7 → CommonTwo K
end GSTFourPowerDirectExistence

-- GSTFourPowerHappyProvider.lean L21
namespace GSTFourPowerHappyProvider
def CommonTwoGeThree (K : Nat) : Prop :=
  ∃ p : Nat, 3 ≤ p ∧
    GSTFourPowerDirectResidue.digit3 (4^K) p = 2 ∧
    GSTFourPowerDirectResidue.digit3 (4^(K+1)) p = 2
end GSTFourPowerHappyProvider

/-! ### exact statements of the ingredient theorems (as hypotheses) -/

/-! ### exact statements of the ingredient theorems (axiom stand-ins; test device only) -/
namespace GSTGhostRay
axiom c_eq_lteCoeff : ∀ (n : Nat), GSTTowerFire.c n = GSTCanonicalTailLTE.lteCoeff n

axiom ghost_congruence : ∀ (u : Nat) (hg : GSTGhostRay.GhostRay u) (k : Nat) (hk : 3 ≤ k),
  ∃ m : Nat, 2 * (GSTTowerFire.c (k-1) * u) + 9
  = 2 * ((GSTTowerFire.c 1 * u) % 9) + 3^k * m

axiom ghost_tower_lock : ∀ (u : Nat) (hg : GSTGhostRay.GhostRay u) (s : Nat) (hs : 2 ≤ s),
  ∃ m : ℤ, (2*(u:ℤ) * ((4:ℤ)^(3^s) - 1)
  - (2*(((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 9) * (3:ℤ)^(s+1))
  = (3:ℤ)^(2*s+2) * m

axiom ghost_head_unit : ∀ (u : Nat), ¬ 3 ∣ u → ¬ 3 ∣ (GSTTowerFire.c 1 * u) % 9

end GSTGhostRay
namespace GSTCanonicalTailLTE
axiom pow4_three_power_lte_exact : ∀ r : Nat, 4^(3^r) = 1 + 3^(r+1) * GSTCanonicalTailLTE.lteCoeff r

end GSTCanonicalTailLTE
namespace GSTFourPowerDirectResidue
axiom pow4_three_power_lte_exact : ∀ r : Nat,
  4^(3^r) = 1 + 3^(r+1) * GSTFourPowerDirectResidue.lteCoeff r

end GSTFourPowerDirectResidue
namespace GSTPrefixOneSeedCore
axiom unitTail_eq_lteCoeff : ∀ (s : Nat),
  GSTPrefixOneSeedCore.unitTail s = GSTCanonicalTailLTE.lteCoeff s

axiom unitTail_prefix_one : ∀ (s : Nat),
  GSTPrefixOneSeedCore.unitTail s = 1 + 3 * GSTPrefixOneSeedCore.prefixOffset s

end GSTPrefixOneSeedCore
namespace GSTGraphV2CanonicalPhaseSteering
axiom lteCoeff_mod9_seven_of_one_le : ∀ s : Nat, 1 ≤ s → GSTCanonicalTailLTE.lteCoeff s % 9 = 7

axiom prefixOffset_mod3_two : ∀ (s : Nat), 1 ≤ s → GSTPrefixOneSeedCore.prefixOffset s % 3 = 2

end GSTGraphV2CanonicalPhaseSteering
namespace GSTGraphV2CanonicalPhaseWaveProbe
axiom lteCoeff_mod27_sixteen_of_two_le : ∀ r : Nat, 2 ≤ r → GSTCanonicalTailLTE.lteCoeff r % 27 = 16

axiom prefixOffset_mod9_five : ∀ (s : Nat), 2 ≤ s → GSTPrefixOneSeedCore.prefixOffset s % 9 = 5

end GSTGraphV2CanonicalPhaseWaveProbe
namespace GSTFourPowerDirectResidue
axiom row_two_overlap_of_mod9_five_or_six : ∀ (L : Nat), L % 9 = 5 ∨ L % 9 = 6 →
  GSTFourPowerDirectResidue.digit3 (4^L) 2 = 2 ∧ GSTFourPowerDirectResidue.digit3 (4^(L+1)) 2 = 2

end GSTFourPowerDirectResidue
namespace GSTFourPowerDirectResidue27
axiom row_three_overlap_of_mod27_classes : ∀ (K : Nat),
  K % 27 = 14 ∨ K % 27 = 18 ∨ K % 27 = 19 ∨ K % 27 = 25 →
  GSTFourPowerDirectResidue.digit3 (4^K) 3 = 2 ∧ GSTFourPowerDirectResidue.digit3 (4^(K+1)) 3 = 2

end GSTFourPowerDirectResidue27
namespace GSTFourPowerDirectResidue81
axiom row_four_overlap_of_mod81_classes : ∀ (K : Nat), GSTFourPowerDirectResidue81.RowFourClass (K % 81) →
  GSTFourPowerDirectResidue.digit3 (4^K) 4 = 2 ∧ GSTFourPowerDirectResidue.digit3 (4^(K+1)) 4 = 2

end GSTFourPowerDirectResidue81
namespace GSTFourPowerHappyProvider
axiom commonTwoAt_ge_three_to_physical_happy : ∀ (K p : Nat), 3 ≤ p →
  GSTFourPowerDirectResidue.digit3 (4^K) p = 2 → GSTFourPowerDirectResidue.digit3 (4^(K+1)) p = 2 →
  GSTCanonicalTailStateIso.HappyCell
  (GSTCanonicalTailStateIso.carry4 (4^K) p)
  (GSTCanonicalTailStateIso.digit3 (4^K) p)

end GSTFourPowerHappyProvider
namespace GSTFourPowerDirectHappyBridge
axiom commonTwo_to_physical_happy_row : ∀ (K : Nat), GSTFourPowerDirectExistence.CommonTwo K →
  ∃ q : Nat, 1 ≤ q ∧
  GSTCanonicalTailStateIso.HappyCell
  (GSTCanonicalTailStateIso.carry4 (4^K) q)
  (GSTCanonicalTailStateIso.digit3 (4^K) q)

end GSTFourPowerDirectHappyBridge
namespace GSTGraphV2CanonicalTerminalExtinctionProbe
axiom physical_happy_forces_negative_u_jump : ∀ (E t p : Nat),
  GSTU2DEventTransport.HappyCell
  (GSTGraphV2InfiniteControl.graph E t p).seven.carry
  (GSTGraphV2InfiniteControl.graph E t p).seven.digit →
  GSTGraphV2CoupledUFlux.gstUJumpExact
  (GSTGraphV2InfiniteControl.graph E t p).seven.carry
  (GSTGraphV2InfiniteControl.graph E t p).seven.digit < 0

axiom physical_bad_forces_nonnegative_u_jump : ∀ (E t p : Nat),
  ¬ GSTU2DEventTransport.HappyCell
  (GSTGraphV2InfiniteControl.graph E t p).seven.carry
  (GSTGraphV2InfiniteControl.graph E t p).seven.digit →
  0 ≤ GSTGraphV2CoupledUFlux.gstUJumpExact
  (GSTGraphV2InfiniteControl.graph E t p).seven.carry
  (GSTGraphV2InfiniteControl.graph E t p).seven.digit

end GSTGraphV2CanonicalTerminalExtinctionProbe
namespace GSTGraphV2FourPowerRelocation
axiom four_power_happy_iff_consecutive_digit_two : ∀ (K p : Nat),
  GSTCanonicalTailStateIso.HappyCell
  (GSTCanonicalTailStateIso.carry4 (4^K) p)
  (GSTCanonicalTailStateIso.digit3 (4^K) p) ↔
  GSTCanonicalTailStateIso.digit3 (4^K) p = 2 ∧
  GSTCanonicalTailStateIso.digit3 (4^(K+1)) p = 2

end GSTGraphV2FourPowerRelocation
axiom lte_identity : ∀ (j : Nat), 1 ≤ j → 4^(3^j) = 1 + 3^(j+1) * c j
