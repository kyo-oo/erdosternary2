-- TEST DEVICE ONLY (seat PC harness, Operation 114 wave-13).  Never part of the law file.
-- Verbatim copies of the definitions the law file's proofs use, taken from
-- erdos-clone (line numbers in comments), followed by `axiom` stand-ins carrying the EXACT
-- statements of the ingredient theorems (the law file imports the real modules instead).

-- GSTCanonicalSevenAxisBridge.lean L22, L25
namespace GSTCanonicalSevenAxisBridge
def digit3 (R p : Nat) : Nat := R / 3^p % 3
def carry4 (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p
end GSTCanonicalSevenAxisBridge

-- GSTU2DEventTransport.lean L11
namespace GSTU2DEventTransport
def HappyCell (C d : Nat) : Prop := d = 2 ∧ (C = 0 ∨ C = 3)
end GSTU2DEventTransport

-- ErdosTernary2.lean L8993, L5102
def gstDigitS (R p : Nat) : Nat := R / 3^p % 3
def gstNavigationConstant (s b : Nat) : Nat := 4^(3^s * b) / 3^(s+1)

-- ErdosTernary2.lean L148-L155, L195-L199
def noTernaryTwo (n : Nat) : Bool :=
  if n = 0 then true
  else if n % 3 = 2 then false
  else noTernaryTwo (n / 3)
termination_by n
decreasing_by
  have hk : 0 < n := by omega
  exact Nat.div_lt_self hk (by decide : 1 < 3)

def hasTernaryTwo (n : Nat) : Bool :=
  if n = 0 then false
  else if n % 3 = 2 then true
  else hasTernaryTwo (n / 3)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide : 1 < 3)

-- GSTClimbInfiniteFamily.lean L390-L391
namespace GSTClimbInfiniteFamily
open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
def CantorianPower (K : Nat) : Prop :=
  ∀ p : Nat, 1 ≤ p → digit3 (4^K) p ≠ 2
end GSTClimbInfiniteFamily

-- GSTInfiniteFourPowerNavigation.lean L141-L144
namespace GSTInfiniteFourPowerNavigation
open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
def four_power_happy_climb : Prop :=
  ∀ K : Nat, 8 ≤ K →
    ∃ p : Nat, 3 ≤ p ∧
      HappyCell (carry4 (4^K) p) (digit3 (4^K) p)
end GSTInfiniteFourPowerNavigation

-- Ingredient theorems as stand-ins (exact statements).
-- ErdosTernary2.lean L12387
axiom gst_pow4_mod3_oneS (m : Nat) : 4^m % 3 = 1
-- ErdosTernary2.lean L3414-L3415
axiom hasTernaryTwo_of_digit (n : Nat) (q : Nat) (h : n / 3^q % 3 = 2) :
    hasTernaryTwo n = true
-- ErdosTernary2.lean L661
axiom has_two_imp_not_no_two (n : Nat) : hasTernaryTwo n = true → noTernaryTwo n = false
-- GSTClimbInfiniteFamily.lean L405-L406
axiom GSTClimbInfiniteFamily.noTernaryTwo_of_forall_digit (n : Nat)
    (h : ∀ p : Nat, n / 3^p % 3 ≠ 2) : noTernaryTwo n = true
-- GSTBladeWave.lean L252-L254
axiom GSTBladeWave.wave_digit_periodic (a n core t : Nat) :
    GSTCanonicalSevenAxisBridge.digit3 (4^(3^a * (core + 3^n * t))) (a + n)
      = GSTCanonicalSevenAxisBridge.digit3 (4^(3^a * core)) (a + n)
-- S4OdometerCutLaw.lean L20-L21
axiom op114_s4_navigation_digit_is_power_digit (s b k : Nat) :
    gstDigitS (gstNavigationConstant s b) k = gstDigitS (4^(3^s * b)) (s + k + 1)
-- S4OdometerCutLaw.lean L43-L44
axiom op114_s4_odometer_law (p m a : Nat) (ha : a < 3) :
    gstDigitS (4^(m + a * 3^p)) (p + 1) = (gstDigitS (4^m) (p + 1) + a) % 3
-- S4OdometerCutLaw.lean L59-L60
axiom op114_s4_trit_splitS (s k m : Nat) :
    3^(s + k) * m = 3^(s + k + 1) * (m / 3) + (m % 3) * 3^(s + k)
-- ErdosTernary2.lean L255-L259 (verbatim)
def c : Nat → Nat := fun j =>
  match j with
  | 0 => 7
  | 1 => 7
  | j+2 => c (j+1) + 3^(j+2) * (c (j+1))^2 + 3^(2*(j+1)+1) * (c (j+1))^3
-- ErdosTernary2.lean L371-L372, L424, L435
axiom lte_identity (j : Nat) (hj : 1 ≤ j) : 4^(3^j) = 1 + 3^(j+1) * c j
axiom c_mod9 (j : Nat) (hj : 1 ≤ j) : c j % 9 = 7
axiom c_mod3 (j : Nat) (hj : 1 ≤ j) : c j % 3 = 1
