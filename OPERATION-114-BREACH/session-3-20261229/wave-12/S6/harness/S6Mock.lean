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

/-! ## 0. Definitional bridges (all `rfl`; the repository's copies of `digit3`, `carry4` and
`HappyCell` are the same arithmetic functions and predicate) -/

/-- `GSTFourPowerDirectResidue.digit3` (GSTFourPowerDirectResidue.lean L9) is the seven-axis
`digit3` (GSTCanonicalSevenAxisBridge.lean L22): both are `R / 3^p % 3`. -/
theorem op114_s6_direct_digit3_eq (R p : Nat) :
    GSTFourPowerDirectResidue.digit3 R p = GSTCanonicalSevenAxisBridge.digit3 R p := rfl

/-- `GSTCanonicalTailStateIso.digit3` (GSTCanonicalTailStateIso.lean L9) is the seven-axis `digit3`. -/
theorem op114_s6_iso_digit3_eq (R p : Nat) :
    GSTCanonicalTailStateIso.digit3 R p = GSTCanonicalSevenAxisBridge.digit3 R p := rfl

/-- `GSTCanonicalTailStateIso.carry4` (GSTCanonicalTailStateIso.lean L12) is the seven-axis `carry4`. -/
theorem op114_s6_iso_carry4_eq (R p : Nat) :
    GSTCanonicalTailStateIso.carry4 R p = GSTCanonicalSevenAxisBridge.carry4 R p := rfl

/-- The two copies of `HappyCell` (GSTU2DEventTransport.lean L11, GSTCanonicalTailStateIso.lean L15)
are the same predicate `d = 2 ∧ (C = 0 ∨ C = 3)`. -/
theorem op114_s6_iso_happy_iff (C d : Nat) :
    GSTCanonicalTailStateIso.HappyCell C d ↔ GSTU2DEventTransport.HappyCell C d := Iff.rfl

/-- The cell of the graph at column `t` of sheet `E` carries the x4 carry and the ternary digit of
the energy `4^t * E` (the content of `GSTGraphV2OmegaWaveLaw.graph_column_carry_exact` and
`graph_column_digit_exact`, GSTGraphV2OmegaWaveLaw.lean L2520 and L2526, both `rfl`). -/
theorem op114_s6_graph_carry_digit (E t p : Nat) :
    (GSTGraphV2InfiniteControl.graph E t p).seven.carry
        = GSTCanonicalSevenAxisBridge.carry4 (4^t * E) p
      ∧ (GSTGraphV2InfiniteControl.graph E t p).seven.digit
        = GSTCanonicalSevenAxisBridge.digit3 (4^t * E) p :=
  ⟨rfl, rfl⟩

/-- The unit sheet `graph 1 K` reads the x4 carry and the ternary digit of the power `4^K` itself
(the content of `GSTGraphV2OmegaWaveLaw.omega_unit_sheet`, L410). -/
theorem op114_s6_unit_graph_carry_digit (K p : Nat) :
    (GSTGraphV2InfiniteControl.graph 1 K p).seven.carry = GSTCanonicalSevenAxisBridge.carry4 (4^K) p
      ∧ (GSTGraphV2InfiniteControl.graph 1 K p).seven.digit
        = GSTCanonicalSevenAxisBridge.digit3 (4^K) p := by
  constructor
  · have h := (op114_s6_graph_carry_digit 1 K p).1
    rw [Nat.mul_one] at h
    exact h
  · have h := (op114_s6_graph_carry_digit 1 K p).2
    rw [Nat.mul_one] at h
    exact h

/-- BRIDGE.  A direct-row Happy cell in the `GSTCanonicalTailStateIso` vocabulary (the output of
`GSTFourPowerHappyProvider.commonTwoAt_ge_three_to_physical_happy` and of
`GSTFourPowerDirectHappyBridge.commonTwo_to_physical_happy_row`) is a physical Happy cell of the
unit sheet `graph 1 K`. -/
theorem op114_s6_unit_happy_of_iso (K q : Nat)
    (h : GSTCanonicalTailStateIso.HappyCell
      (GSTCanonicalTailStateIso.carry4 (4^K) q) (GSTCanonicalTailStateIso.digit3 (4^K) q)) :
    GSTU2DEventTransport.HappyCell
      (GSTGraphV2InfiniteControl.graph 1 K q).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 K q).seven.digit := by
  rw [(op114_s6_unit_graph_carry_digit K q).1, (op114_s6_unit_graph_carry_digit K q).2,
    ← op114_s6_iso_carry4_eq, ← op114_s6_iso_digit3_eq]
  exact (op114_s6_iso_happy_iff _ _).mpr h

/-- BRIDGE.  A physical Happy cell of the unit sheet is a direct-row Happy cell (converse). -/
theorem op114_s6_iso_happy_of_unit (K q : Nat)
    (h : GSTU2DEventTransport.HappyCell
      (GSTGraphV2InfiniteControl.graph 1 K q).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 K q).seven.digit) :
    GSTCanonicalTailStateIso.HappyCell
      (GSTCanonicalTailStateIso.carry4 (4^K) q) (GSTCanonicalTailStateIso.digit3 (4^K) q) := by
  rw [(op114_s6_unit_graph_carry_digit K q).1, (op114_s6_unit_graph_carry_digit K q).2,
    ← op114_s6_iso_carry4_eq, ← op114_s6_iso_digit3_eq] at h
  exact (op114_s6_iso_happy_iff _ _).mp h

/-! ## 1. The LTE coefficient: the monolith's (`GSTFourPowerDirectResidue.lteCoeff`, the one
ErdosTernary2.lean uses from L17154 on), the canonical one (`GSTCanonicalTailLTE.lteCoeff`), the
tower coefficient `GSTTowerFire.c` and the monolith's `c` (ErdosTernary2.lean L255) are one function -/

/-- The direct-residue coefficient and the canonical one satisfy the same exact LTE identity, so
they are equal (the argument of `GSTGhostRay.c_eq_lteCoeff`, L56). -/
theorem op114_s6_direct_lteCoeff_eq_canonical (s : Nat) :
    GSTFourPowerDirectResidue.lteCoeff s = GSTCanonicalTailLTE.lteCoeff s := by
  have h1 := GSTFourPowerDirectResidue.pow4_three_power_lte_exact s
  have h2 := GSTCanonicalTailLTE.pow4_three_power_lte_exact s
  have h3 : 3^(s+1) * GSTFourPowerDirectResidue.lteCoeff s
      = 3^(s+1) * GSTCanonicalTailLTE.lteCoeff s := by omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h3

/-- Hence the monolith's LTE coefficient is the tower coefficient of `GSTTowerFire`
(through `GSTGhostRay.c_eq_lteCoeff`, GSTGhostRayExclusion.lean L56). -/
theorem op114_s6_direct_lteCoeff_eq_tower (s : Nat) :
    GSTFourPowerDirectResidue.lteCoeff s = GSTTowerFire.c s :=
  (op114_s6_direct_lteCoeff_eq_canonical s).trans (GSTGhostRay.c_eq_lteCoeff s).symm

/-- The monolith's `c` (ErdosTernary2.lean L255; `c 0 = c 1 = 7`) is the canonical LTE coefficient
at every level `j ≥ 1` (it is not at level 0, where `lteCoeff 0 = 1`). -/
theorem op114_s6_monolith_c_eq_canonical (j : Nat) (hj : 1 ≤ j) :
    c j = GSTCanonicalTailLTE.lteCoeff j := by
  have h1 := lte_identity j hj
  have h2 := GSTCanonicalTailLTE.pow4_three_power_lte_exact j
  have h3 : 3^(j+1) * c j = 3^(j+1) * GSTCanonicalTailLTE.lteCoeff j := by omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h3

/-- The ghost head `(c 1 * u) % 9` is `(7 * u) % 9`: `c 1 = (4^3 - 1) / 9 = 7`. -/
theorem op114_s6_ghost_head_seven (u : Nat) :
    (GSTTowerFire.c 1 * u) % 9 = (7 * u) % 9 := by
  have h1 : GSTTowerFire.c 1 = 7 := by decide
  rw [h1]

/-! ## 2. Law (a): the tower lock rewritten on the LTE coefficient (conditional on the ghost ray) -/

/-- **LAW (a), natural form.**  Hypothesis: `GhostRay u`.  For every `s ≥ 2` the tower lock reads
`2u·lteCoeff s + 9 = 2a + 3^(s+1)·m` with a natural witness `m`, where `a = (c 1 * u) % 9`: the
lock `GSTGhostRay.ghost_congruence` (GSTGhostRayExclusion.lean L143) at depth `k = s + 1`, read on
the canonical LTE coefficient through `c_eq_lteCoeff` (L56).  In particular
`3^(s+1) ∣ 2u·lteCoeff s - (2a - 9)`. -/
theorem op114_s6_ghost_lock_nat (u : Nat) (hg : GSTGhostRay.GhostRay u) (s : Nat) (hs : 2 ≤ s) :
    ∃ m : Nat, 2 * (u * GSTCanonicalTailLTE.lteCoeff s) + 9
      = 2 * ((GSTTowerFire.c 1 * u) % 9) + 3^(s+1) * m := by
  obtain ⟨m, hm⟩ := GSTGhostRay.ghost_congruence u hg (s+1) (by omega)
  rw [Nat.add_sub_cancel, GSTGhostRay.c_eq_lteCoeff s,
    Nat.mul_comm (GSTCanonicalTailLTE.lteCoeff s) u] at hm
  exact ⟨m, hm⟩

theorem op114_s6_cast_two : ((2 : Nat) : ℤ) = 2 := rfl
theorem op114_s6_cast_three : ((3 : Nat) : ℤ) = 3 := rfl
theorem op114_s6_cast_nine : ((9 : Nat) : ℤ) = 9 := rfl
theorem op114_s6_cast_seven : ((7 : Nat) : ℤ) = 7 := rfl

/-- **LAW (a), the tower lock on the monolith's LTE coefficient** (M6 law 1).  Hypothesis:
`GhostRay u`.  For every `s ≥ 2`, `3^(s+1) ∣ 2u·lteCoeff s - (2a - 9)` over the integers, with
`lteCoeff` the direct-residue coefficient (GSTFourPowerDirectResidue.lean L14) and
`a = (c 1 * u) % 9`. -/
theorem op114_s6_ghost_tower_lock_direct (u : Nat) (hg : GSTGhostRay.GhostRay u) (s : Nat) (hs : 2 ≤ s) :
    ∃ m : ℤ, 2 * (u:ℤ) * (GSTFourPowerDirectResidue.lteCoeff s : ℤ)
        - (2 * (((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 9)
      = (3:ℤ)^(s+1) * m := by
  obtain ⟨m, hm⟩ := op114_s6_ghost_lock_nat u hg s hs
  have hZ : ((2 * (u * GSTCanonicalTailLTE.lteCoeff s) + 9 : Nat) : ℤ)
      = ((2 * ((GSTTowerFire.c 1 * u) % 9) + 3^(s+1) * m : Nat) : ℤ) := by rw [hm]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
    op114_s6_cast_two, op114_s6_cast_three, op114_s6_cast_nine] at hZ
  rw [op114_s6_direct_lteCoeff_eq_canonical s]
  refine ⟨m, ?_⟩
  rw [Int.mul_assoc]
  omega

/-- **LAW (a), witness form** (M6 law 5).  Hypothesis: `GhostRay u`.  For every `s ≥ 2`,
`6u·lteCoeff s + 27 = 6a + 3^(s+2)·m`: the Mahler witness integer of the ghost ray is
`3^s · (6u·lteCoeff s - 6a + 27)` and the bracket is divisible by `3^(s+2)`. -/
theorem op114_s6_ghost_witness_nat (u : Nat) (hg : GSTGhostRay.GhostRay u) (s : Nat) (hs : 2 ≤ s) :
    ∃ m : Nat, 6 * (u * GSTCanonicalTailLTE.lteCoeff s) + 27
      = 6 * ((GSTTowerFire.c 1 * u) % 9) + 3^(s+2) * m := by
  obtain ⟨m, hm⟩ := op114_s6_ghost_lock_nat u hg s hs
  have hpow : 3^(s+2) * m = 3 * (3^(s+1) * m) := by
    rw [show s + 2 = (s + 1) + 1 from by omega, Nat.pow_succ,
      Nat.mul_comm (3^(s+1)) 3, Nat.mul_assoc]
  refine ⟨m, ?_⟩
  rw [hpow]
  omega

/-! ## 3. Law (b): the lock on the prefix offset -/

/-- **LAW (b), natural form.**  Hypothesis: `GhostRay u`.  For every `s ≥ 2`,
`3·(2u·prefixOffset s) + 2u + 9 = 2a + 3^(s+1)·m`: the lock of law (a) with the exact prefix split
`lteCoeff s = unitTail s = 1 + 3·prefixOffset s` (`GSTPrefixOneSeedCore.unitTail_eq_lteCoeff` L24
and `unitTail_prefix_one` L39). -/
theorem op114_s6_ghost_lock_prefix_nat (u : Nat) (hg : GSTGhostRay.GhostRay u) (s : Nat) (hs : 2 ≤ s) :
    ∃ m : Nat, 3 * (2 * (u * GSTPrefixOneSeedCore.prefixOffset s)) + 2 * u + 9
      = 2 * ((GSTTowerFire.c 1 * u) % 9) + 3^(s+1) * m := by
  obtain ⟨m, hm⟩ := op114_s6_ghost_lock_nat u hg s hs
  have hL : GSTCanonicalTailLTE.lteCoeff s
      = 1 + 3 * GSTPrefixOneSeedCore.prefixOffset s :=
    (GSTPrefixOneSeedCore.unitTail_eq_lteCoeff s).symm.trans
      (GSTPrefixOneSeedCore.unitTail_prefix_one s)
  obtain ⟨a, ha⟩ : ∃ a : Nat, (GSTTowerFire.c 1 * u) % 9 = a := ⟨_, rfl⟩
  rw [ha] at hm ⊢
  clear ha
  rw [hL] at hm
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm u 3, Nat.mul_assoc,
    Nat.mul_add, ← Nat.mul_assoc] at hm
  exact ⟨m, by omega⟩

/-- **Exactness of the division in law (b), arithmetic core.**  If `a ≡ u (mod 3)` then
`3 ∣ 2a - 9 - 2u`. -/
theorem op114_s6_head_divisible_of_mod3 (a u : Nat) (h : a % 3 = u % 3) :
    ∃ w : ℤ, 3 * w = 2 * (a:ℤ) - 9 - 2 * (u:ℤ) := by
  refine ⟨-((2 * (u:ℤ) + 9 - 2 * (a:ℤ)) / 3), ?_⟩
  omega

/-- **Exactness of the division in law (b).**  No hypothesis: `3 ∣ 2a - 9 - 2u` for every `u`,
because the ghost head is `7u (mod 9)` and so `a ≡ u (mod 3)`, `2a - 2u ≡ 0 (mod 3)`. -/
theorem op114_s6_ghost_head_minus_core_divisible (u : Nat) :
    ∃ w : ℤ, 3 * w = 2 * (((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 9 - 2 * (u:ℤ) := by
  have hmod : ((GSTTowerFire.c 1 * u) % 9) % 3 = u % 3 := by
    rw [op114_s6_ghost_head_seven u, Nat.mod_mod_of_dvd (7 * u) (by decide : (3:Nat) ∣ 9),
      Nat.mul_mod, show 7 % 3 = 1 from by decide, Nat.one_mul, Nat.mod_mod]
  exact op114_s6_head_divisible_of_mod3 _ u hmod

/-- **LAW (b)** (M6 law 2).  Hypothesis: `GhostRay u`.  For every `s ≥ 2`,
`2u·prefixOffset s ≡ (2a - 9 - 2u) / 3 (mod 3^s)`, with `a = (c 1 * u) % 9` and the division exact
(previous theorem).  `prefixOffset s = unitTail s / 3` (GSTPrefixOneSeedCore.lean L21). -/
theorem op114_s6_ghost_lock_prefix_offset (u : Nat) (hg : GSTGhostRay.GhostRay u) (s : Nat) (hs : 2 ≤ s) :
    ∃ m : ℤ, 2 * (u:ℤ) * (GSTPrefixOneSeedCore.prefixOffset s : ℤ)
        - (2 * (((GSTTowerFire.c 1 * u) % 9 : Nat) : ℤ) - 9 - 2 * (u:ℤ)) / 3
      = (3:ℤ)^s * m := by
  obtain ⟨m, hm⟩ := op114_s6_ghost_lock_prefix_nat u hg s hs
  obtain ⟨a, ha⟩ : ∃ a : Nat, (GSTTowerFire.c 1 * u) % 9 = a := ⟨_, rfl⟩
  rw [ha] at hm ⊢
  clear ha
  have hZ : ((3 * (2 * (u * GSTPrefixOneSeedCore.prefixOffset s)) + 2 * u + 9 : Nat) : ℤ)
      = ((2 * a + 3^(s+1) * m : Nat) : ℤ) := by rw [hm]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
    op114_s6_cast_two, op114_s6_cast_three, op114_s6_cast_nine] at hZ
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (3:ℤ)^s * (m:ℤ) = B := ⟨_, rfl⟩
  have hp : (3:ℤ)^(s+1) * (m:ℤ) = 3 * ((3:ℤ)^s * (m:ℤ)) := by
    have hp1 : (3:ℤ)^(s+1) = (3:ℤ)^s * 3 := by rw [Int.pow_add, Int.pow_one]
    rw [hp1, Int.mul_comm ((3:ℤ)^s) 3, Int.mul_assoc]
  rw [hB] at hp
  rw [hp] at hZ
  refine ⟨m, ?_⟩
  rw [hB]
  rw [Int.mul_assoc]
  obtain ⟨A, hA⟩ : ∃ A : ℤ,
      (u:ℤ) * (GSTPrefixOneSeedCore.prefixOffset s : ℤ) = A := ⟨_, rfl⟩
  rw [hA]
  rw [hA] at hZ
  clear hA hB hp hm hs
  obtain ⟨U, hU⟩ : ∃ U : ℤ, (u:ℤ) = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℤ, (a:ℤ) = V := ⟨_, rfl⟩
  rw [hU, hV] at hZ ⊢
  clear hU hV
  have hexact : 2 * V - 9 - 2 * U = 3 * (2 * A - B) := by omega
  rw [hexact, Int.mul_ediv_cancel_left _ (by decide : (3:ℤ) ≠ 0)]
  omega

/-! ## 4. Law (c): residue classes as U-jump observables (unconditional) -/

/-- **LAW (c), row four** (M6 law 7).  No hypothesis beyond the residue class: if `K mod 81` lies in
one of the fourteen classes of `GSTFourPowerDirectResidue81.RowFourClass`, the U-jump of the unit
sheet at row 4 is strictly negative. -/
theorem op114_s6_mod81_negative_jump_row4 (K : Nat)
    (hres : GSTFourPowerDirectResidue81.RowFourClass (K % 81)) :
    GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K 4).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 K 4).seven.digit < 0 := by
  have hd := GSTFourPowerDirectResidue81.row_four_overlap_of_mod81_classes K hres
  have hh := GSTFourPowerHappyProvider.commonTwoAt_ge_three_to_physical_happy K 4 (by omega) hd.1 hd.2
  exact GSTGraphV2CanonicalTerminalExtinctionProbe.physical_happy_forces_negative_u_jump 1 K 4
    (op114_s6_unit_happy_of_iso K 4 hh)

/-- **LAW (c), row three** (M6 law 7).  If `K mod 27` is one of `14, 18, 19, 25`, the U-jump of the
unit sheet at row 3 is strictly negative. -/
theorem op114_s6_mod27_negative_jump_row3 (K : Nat)
    (hres : K % 27 = 14 ∨ K % 27 = 18 ∨ K % 27 = 19 ∨ K % 27 = 25) :
    GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K 3).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 K 3).seven.digit < 0 := by
  have hd := GSTFourPowerDirectResidue27.row_three_overlap_of_mod27_classes K hres
  have hh := GSTFourPowerHappyProvider.commonTwoAt_ge_three_to_physical_happy K 3 (by omega) hd.1 hd.2
  exact GSTGraphV2CanonicalTerminalExtinctionProbe.physical_happy_forces_negative_u_jump 1 K 3
    (op114_s6_unit_happy_of_iso K 3 hh)

/-- **LAW (c), row two** (M6 law 7).  If `K mod 9` is `5` or `6`, the U-jump of the unit sheet at
row 2 is strictly negative.  (Row two is below the `p ≥ 3` range of the Happy provider, so the
Happy cell comes from `GSTGraphV2FourPowerRelocation.four_power_happy_iff_consecutive_digit_two`,
L77, which has no row restriction.) -/
theorem op114_s6_mod9_negative_jump_row2 (K : Nat) (hres : K % 9 = 5 ∨ K % 9 = 6) :
    GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K 2).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 K 2).seven.digit < 0 := by
  have hd := GSTFourPowerDirectResidue.row_two_overlap_of_mod9_five_or_six K hres
  have hh : GSTCanonicalTailStateIso.HappyCell
      (GSTCanonicalTailStateIso.carry4 (4^K) 2) (GSTCanonicalTailStateIso.digit3 (4^K) 2) := by
    apply (GSTGraphV2FourPowerRelocation.four_power_happy_iff_consecutive_digit_two K 2).mpr
    rw [op114_s6_iso_digit3_eq]
    exact ⟨hd.1, hd.2⟩
  exact GSTGraphV2CanonicalTerminalExtinctionProbe.physical_happy_forces_negative_u_jump 1 K 2
    (op114_s6_unit_happy_of_iso K 2 hh)

/-- **The jump value on a Happy cell.**  A physical Happy cell (digit 2, carry 0 or 3) has U-jump
exactly `-8` or `-6` (`GSTGraphV2CoupledUFlux.gst_u_jump_exact_table`, L136). -/
theorem op114_s6_happy_jump_value (C d : Nat) (h : GSTU2DEventTransport.HappyCell C d) :
    GSTGraphV2CoupledUFlux.gstUJumpExact C d = -8
      ∨ GSTGraphV2CoupledUFlux.gstUJumpExact C d = -6 := by
  obtain ⟨hd, hc⟩ := h
  rcases hc with h0 | h3
  · rw [h0, hd]
    exact Or.inl GSTGraphV2CoupledUFlux.gst_u_jump_exact_table.2.2.1
  · rw [h3, hd]
    exact Or.inr GSTGraphV2CoupledUFlux.gst_u_jump_exact_table.2.2.2.2.2.2.2.2.2.2.2

/-- Hence the fourteen classes modulo 81 force a jump of value `-8` or `-6` at row 4. -/
theorem op114_s6_mod81_jump_value_row4 (K : Nat)
    (hres : GSTFourPowerDirectResidue81.RowFourClass (K % 81)) :
    GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K 4).seven.carry
        (GSTGraphV2InfiniteControl.graph 1 K 4).seven.digit = -8
      ∨ GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K 4).seven.carry
        (GSTGraphV2InfiniteControl.graph 1 K 4).seven.digit = -6 := by
  have hd := GSTFourPowerDirectResidue81.row_four_overlap_of_mod81_classes K hres
  have hh := GSTFourPowerHappyProvider.commonTwoAt_ge_three_to_physical_happy K 4 (by omega) hd.1 hd.2
  exact op114_s6_happy_jump_value _ _ (op114_s6_unit_happy_of_iso K 4 hh)

/-- **Flux reading (contrapositive).**  A nonnegative U-jump at row 4 excludes all fourteen residue
classes modulo 81; likewise rows 3 and 2. -/
theorem op114_s6_nonnegative_jump_row4_excludes_mod81 (K : Nat)
    (h : 0 ≤ GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K 4).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 K 4).seven.digit) :
    ¬ GSTFourPowerDirectResidue81.RowFourClass (K % 81) := by
  intro hres
  have := op114_s6_mod81_negative_jump_row4 K hres
  omega

theorem op114_s6_nonnegative_jump_row3_excludes_mod27 (K : Nat)
    (h : 0 ≤ GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K 3).seven.carry
      (GSTGraphV2InfiniteControl.graph 1 K 3).seven.digit) :
    ¬ (K % 27 = 14 ∨ K % 27 = 18 ∨ K % 27 = 19 ∨ K % 27 = 25) := by
  intro hres
  have := op114_s6_mod27_negative_jump_row3 K hres
  omega

/-! ## 5. Law (d): direct existence forces a negative U-jump (M6 law 6) -/

/-- **LAW (d)** (M6 law 6).  Hypothesis: `FourPowerDirectExistence` (`∀ K, 5 ≤ K → K ≠ 7 →
CommonTwo K`, GSTFourPowerDirectExistence.lean L26).  Then every `K ≥ 5`, `K ≠ 7`, carries a row
`q ≥ 1` whose U-jump is strictly negative, in fact of value `-8` or `-6`. -/
theorem op114_s6_direct_existence_negative_jump
    (hD : GSTFourPowerDirectExistence.FourPowerDirectExistence) (K : Nat) (hK : 5 ≤ K) (hK7 : K ≠ 7) :
    ∃ q : Nat, 1 ≤ q ∧
      (GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K q).seven.carry
          (GSTGraphV2InfiniteControl.graph 1 K q).seven.digit = -8
        ∨ GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K q).seven.carry
          (GSTGraphV2InfiniteControl.graph 1 K q).seven.digit = -6) := by
  obtain ⟨q, hq, hh⟩ :=
    GSTFourPowerDirectHappyBridge.commonTwo_to_physical_happy_row K (hD K hK hK7)
  exact ⟨q, hq, op114_s6_happy_jump_value _ _ (op114_s6_unit_happy_of_iso K q hh)⟩

/-- The strict negativity alone, the form stated by M6. -/
theorem op114_s6_direct_existence_negative_jump' (hD : GSTFourPowerDirectExistence.FourPowerDirectExistence)
    (K : Nat) (hK : 5 ≤ K) (hK7 : K ≠ 7) :
    ∃ q : Nat, 1 ≤ q ∧
      GSTGraphV2CoupledUFlux.gstUJumpExact (GSTGraphV2InfiniteControl.graph 1 K q).seven.carry
        (GSTGraphV2InfiniteControl.graph 1 K q).seven.digit < 0 := by
  obtain ⟨q, hq, hv⟩ := op114_s6_direct_existence_negative_jump hD K hK hK7
  rcases hv with h8 | h6
  · exact ⟨q, hq, by rw [h8]; decide⟩
  · exact ⟨q, hq, by rw [h6]; decide⟩
#print axioms op114_s6_direct_digit3_eq
#print axioms op114_s6_graph_carry_digit
#print axioms op114_s6_unit_graph_carry_digit
#print axioms op114_s6_unit_happy_of_iso
#print axioms op114_s6_iso_happy_of_unit
#print axioms op114_s6_direct_lteCoeff_eq_canonical
#print axioms op114_s6_direct_lteCoeff_eq_tower
#print axioms op114_s6_monolith_c_eq_canonical
#print axioms op114_s6_ghost_head_seven
#print axioms op114_s6_ghost_lock_nat
#print axioms op114_s6_ghost_tower_lock_direct
#print axioms op114_s6_ghost_witness_nat
#print axioms op114_s6_ghost_lock_prefix_nat
#print axioms op114_s6_head_divisible_of_mod3
#print axioms op114_s6_ghost_head_minus_core_divisible
#print axioms op114_s6_ghost_lock_prefix_offset
#print axioms op114_s6_mod81_negative_jump_row4
#print axioms op114_s6_mod27_negative_jump_row3
#print axioms op114_s6_mod9_negative_jump_row2
#print axioms op114_s6_happy_jump_value
#print axioms op114_s6_mod81_jump_value_row4
#print axioms op114_s6_nonnegative_jump_row4_excludes_mod81
#print axioms op114_s6_nonnegative_jump_row3_excludes_mod27
#print axioms op114_s6_direct_existence_negative_jump
#print axioms op114_s6_direct_existence_negative_jump'
