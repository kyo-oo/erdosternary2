-- Operation 114, seat PD (Division D) — HARNESS PRELUDE (Lean core only; NOT a deliverable).
-- The repository modules need Mathlib and cannot be built in this sandbox.  This prelude copies the
-- repository DEFINITIONS verbatim (under their namespaces) and postulates the ingredient THEOREMS as
-- axioms with their exact statements; the law body (PDDivisionDDecimationLaw.lean with its import block
-- replaced by `import HarnessPD`) is then kernel-checked on core Lean.  The harness checks the
-- composition proofs, not the ingredients.  Line numbers: erdos-clone/ErdosTernary2.lean (root),
-- erdos-clone/<file>.lean (namespace), gst-new/S4OdometerCutLaw.lean.

-- ===== verbatim definitions =====
namespace GSTCanonicalSevenAxisBridge
def digit3 (R p : Nat) : Nat := R / 3^p % 3                                   -- GSTCanonicalSevenAxisBridge.lean L22
end GSTCanonicalSevenAxisBridge

namespace GSTCanonicalTailLTE
def lteCoeff : Nat → Nat                                                       -- GSTCanonicalTailLTE.lean L9
  | 0 => 1
  | r+1 =>
      let c := lteCoeff r
      c + 3^(r+1) * c^2 + 3^(2*r+1) * c^3
axiom pow4_three_power_lte_exact : ∀ r : Nat,                                  -- L16
    4^(3^r) = 1 + 3^(r+1) * lteCoeff r
end GSTCanonicalTailLTE

namespace GSTFourPowerDirectResidue
def lteCoeff : Nat → Nat                                                       -- GSTFourPowerDirectResidue.lean L14
  | 0 => 1
  | r+1 =>
      let c := lteCoeff r
      c + 3^(r+1) * c^2 + 3^(2*r+1) * c^3
axiom pow4_three_power_lte_exact : ∀ r : Nat,                                  -- L21
    4^(3^r) = 1 + 3^(r+1) * lteCoeff r
end GSTFourPowerDirectResidue

namespace GSTTowerFire
def c (n : Nat) : Nat := (4^(3^n) - 1) / 3^(n+1)                               -- GSTTowerFire.lean L50
axiom four_pow_three_pow_eq (n : Nat) : 4^(3^n) = 1 + 3^(n+1) * c n            -- L55
end GSTTowerFire

namespace GSTGhostRay
def GhostRay (u : Nat) : Prop :=                                                -- GSTGhostRayExclusion.lean L46
  ∀ k : Nat, 3 ≤ k →
    3^(k-1) ≤ (GSTTowerFire.c (k-1) * u) % 3^k
    ∧ (GSTTowerFire.c (k-1) * u) % 3^k < 2 * 3^(k-1)
axiom c_eq_lteCoeff (n : Nat) : GSTTowerFire.c n = GSTCanonicalTailLTE.lteCoeff n   -- L56
axiom exists_three_free_decomp :                                                -- L230
    ∀ (fuel K : Nat), 1 ≤ K → K ≤ fuel →
      ∃ s u : Nat, K = 3^s * u ∧ ¬ 3 ∣ u
end GSTGhostRay

namespace GSTGraphV2OmegaWaveLaw
-- omegaGeoSum (L133) is a `Finset.sum` over `Finset.range`; `Finset` is not in core Lean, so the
-- cut word is an opaque stand-in here (the body never unfolds it; it enters only through the two
-- axioms below):  omegaCutWord a core := lteCoeff a * omegaGeoSum a core       (L138)
axiom omegaCutWord (a core : Nat) : Nat
axiom omega_cut_factor (a core : Nat) :                                         -- L145
    4^(3^a * core) = 1 + 3^(a+1) * omegaCutWord a core
def omegaShadow (K : Nat) : Prop :=                                             -- L617
  ∃ s core : Nat, K = 3^s * core ∧ ¬ 3 ∣ core ∧
    (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7))
axiom omega_digit_two_cases (K : Nat) (hK : 8 ≤ K) :                            -- L631
    omegaShadow K ∨ ∃ p : Nat, GSTCanonicalSevenAxisBridge.digit3 (4^K) p = 2
axiom four_power_omega_shadow_wave_tailF : Prop                                 -- L3015 (def; opaque here)
end GSTGraphV2OmegaWaveLaw

namespace GSTClimbInfiniteFamily
def CantorianPower (K : Nat) : Prop :=                                          -- GSTClimbInfiniteFamily.lean L390
  ∀ p : Nat, 1 ≤ p → GSTCanonicalSevenAxisBridge.digit3 (4^K) p ≠ 2
axiom pow4_mod3 (K : Nat) : 4^K % 3 = 1                                         -- L394
end GSTClimbInfiniteFamily

namespace GSTWorldtraceMahler
def ResidualGhostCompression : Prop :=                                          -- GSTWorldtraceMahlerRelativePrecision.lean L57
  ∀ (K sigma u : Nat), 500 < K → K = 3^sigma * u → ¬ 3 ∣ u →
    GSTClimbInfiniteFamily.CantorianPower K → GSTGhostRay.GhostRay u
end GSTWorldtraceMahler

namespace GSTInfiniteFourPowerNavigation
axiom four_power_happy_climb : Prop                                             -- L141 (def; opaque here)
end GSTInfiniteFourPowerNavigation

namespace GSTHypothesisKill
axiom TheHypothesis : Prop                                                      -- L94 (def GSTTheAct.the_act; opaque here)
axiom hypothesis_faces :                                                        -- L100
    (TheHypothesis ↔
        ¬ ∃ K : Nat, 8 ≤ K ∧ GSTClimbInfiniteFamily.CantorianPower K)
    ∧ (TheHypothesis ↔
        GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF)
axiom the_hypothesis_of_climb                                                  -- L132
    (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) :
    TheHypothesis
axiom pi1000Head1 : Nat                                                         -- L332..L343 (defs; opaque here)
axiom pi1000Head2 : Nat
axiom pi1000Head4 : Nat
axiom pi1000Head5 : Nat
axiom pi1000Head7 : Nat
axiom pi1000Head8 : Nat
def head9 (u : Nat) : Nat := (GSTTowerFire.c 1 * u) % 9                         -- L382
axiom ghost_pin (u : Nat) (hfree : ¬ 3 ∣ u) (hg : GSTGhostRay.GhostRay u) :     -- L489
    (head9 u = 1 ∧ u % 3^1000 = pi1000Head1)
    ∨ (head9 u = 2 ∧ u % 3^1000 = pi1000Head2)
    ∨ (head9 u = 4 ∧ u % 3^1000 = pi1000Head4)
    ∨ (head9 u = 5 ∧ u % 3^1000 = pi1000Head5)
    ∨ (head9 u = 7 ∧ u % 3^1000 = pi1000Head7)
    ∨ (head9 u = 8 ∧ u % 3^1000 = pi1000Head8)
axiom head9_mod3 (u : Nat) : head9 u % 3 = u % 3                               -- L547
axiom omega_cut_diagonal (s u : Nat) :                                          -- L652
    GSTGraphV2OmegaWaveLaw.omegaCutWord s u % 3^(s+1)
      = (GSTFourPowerDirectResidue.lteCoeff s * u) % 3^(s+1)
axiom wave_word_freeze (v w : Nat) (hw : v ≤ w) :                               -- L700
    GSTTowerFire.c w % 3^(v+1) = GSTTowerFire.c v % 3^(v+1)
end GSTHypothesisKill

-- monolith root namespace
def noTernaryTwo (n : Nat) : Bool :=                                            -- ErdosTernary2.lean L148
  if n = 0 then true
  else if n % 3 = 2 then false
  else noTernaryTwo (n / 3)
termination_by n
decreasing_by
  have hk : 0 < n := by omega
  exact Nat.div_lt_self hk (by decide : 1 < 3)

def gstDigit (R p : Nat) : Nat := R / 3^p % 3                                   -- L4769
def gstNavigationConstant (s b : Nat) : Nat :=                                  -- L5102
  4^(3^s * b) / 3^(s+1)
def gstCarryS (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p                        -- L8991
def gstDigitS (R p : Nat) : Nat := R / 3^p % 3                                  -- L8993
axiom erdos_ternary_2_unconditional_except_shadow (n : Nat) (hn : 9 ≤ n)        -- L17017
    (hcov : n % 2 = 1 ∨ ¬ GSTGraphV2OmegaWaveLaw.omegaShadow (n / 2)) :
    noTernaryTwo (2^n) = false
axiom no_two_false_digit_witness (n : Nat) (h : noTernaryTwo n = false) :       -- L18354
    ∃ p : Nat, gstDigit n p = 2

-- seat S4 (kernel-checked module gst-new/S4OdometerCutLaw.lean)
theorem op114_s4_digit3_eq_gstDigitS (R p : Nat) :
    GSTCanonicalSevenAxisBridge.digit3 R p = gstDigitS R p := rfl               -- S4 L14
axiom op114_s4_navigation_digit_is_power_digit (s b k : Nat) :                -- S4 L20 (proved there by rw)
    gstDigitS (gstNavigationConstant s b) k = gstDigitS (4^(3^s * b)) (s + k + 1)
axiom op114_s4_navigation_cut_law_via_odometerS (s a k m : Nat) :               -- S4 L138
    gstDigitS (gstNavigationConstant s (a + 3^k * m)) k =
      (gstDigitS (gstNavigationConstant s a) k + m % 3) % 3
