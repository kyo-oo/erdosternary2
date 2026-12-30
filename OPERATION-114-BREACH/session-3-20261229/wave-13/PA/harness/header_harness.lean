-- Operation 114, seat PA — HARNESS HEADER (Lean core only; NOT a deliverable).
-- The repository modules need Mathlib and cannot be built in this sandbox.  This header copies the
-- repository DEFINITIONS verbatim (under their namespaces; `GSTOmegaState` trimmed to the two fields the
-- laws touch) and postulates the ingredient THEOREMS as axioms with their exact statements; the law body
-- (body.lean) is then appended verbatim.  The harness checks the composition proofs, not the ingredients.
-- Line numbers: operation-114/reports/PA.md.

-- ===== verbatim definitions: monolith root namespace (ErdosTernary2.lean) =====
def noTernaryTwo (n : Nat) : Bool :=
  if n = 0 then true
  else if n % 3 = 2 then false
  else noTernaryTwo (n / 3)                                             -- L148
termination_by n
decreasing_by
  have hk : 0 < n := by omega
  exact Nat.div_lt_self hk (by decide : 1 < 3)

def hasTernaryTwo (n : Nat) : Bool :=                                   -- L195
  if n = 0 then false
  else if n % 3 = 2 then true
  else hasTernaryTwo (n / 3)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide : 1 < 3)

inductive GSTSpace where                                                -- L4759
  | gstPlus
  | altMinus
  | null

/-- Carry coordinate at position `p`. -/
def gstCarry (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p                 -- L4766

/-- Ternary digit coordinate at position `p`. -/
def gstDigit (R p : Nat) : Nat := R / 3^p % 3                           -- L4769

/-- Exact space classifier. -/
def gstSpaceAt (R p : Nat) : GSTSpace :=                                -- L4778
  if gstCarry R p = 0 then .null
  else if gstCarry R p = 3 then .gstPlus
  else .altMinus

/-- One vertex is accepted by the bad-wave automaton exactly when it is not a digit-two in GST+ or NULL. -/
def GSTBadPair (C d : Nat) : Prop :=                                     -- L4996
  ¬ (d = 2 ∧ (C = 0 ∨ C = 3))

/-- The full Navigation Constant. -/
def gstNavigationConstant (s b : Nat) : Nat :=                           -- L5102
  4^(3^s * b) / 3^(s+1)

/-- A Navigation Constant has reached the Happy Gate when one of its vertices is a digit-two in GST+ or NULL. -/
def GSTNavigationWitness (R : Nat) : Prop :=                             -- L5108
  ∃ j, gstDigit R j = 2 ∧
    (gstSpaceAt R j = .gstPlus ∨ gstSpaceAt R j = .null)

/-- The canonical Ω∞ state (trimmed to the fields the laws touch). -/
structure GSTOmegaState where                                            -- L6860
  parentCarry : Nat
  parentDigit : Nat
axiom gstOmega (s k m j : Nat) : GSTOmegaState                           -- L6870
axiom GSTOmegaGatePolynomial (w : GSTOmegaState) : Int                   -- L6939

/-- ALT-minus/bad positions of the parent orbit: the complement of the Happy Gate. -/
-- harness stand-in for the Mathlib Set notation {j | ...}: the same membership proposition.
def GSTOmegaBadSet (s k m : Nat) : Nat → Prop :=                         -- L7030
  fun j => GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0
instance : Membership Nat (Nat → Prop) := ⟨fun S j => S j⟩

/-- The full `n → ∞` forbidden orbit. -/
def GSTOmegaInfiniteBadTrace (s k m : Nat) : Prop :=                     -- L7035
  ∀ j : Nat, j ∈ GSTOmegaBadSet s k m

/-- The head's Paradox packets. -/
def gstParadoxOrigin : Nat := 1                                          -- L8274
def gstParadoxFuture (t T j : Nat) : Nat := 3^(t+1+j) * (T / 3^j)        -- L8276
def gstParadoxPast (t T j : Nat) : Nat := 3^(t+1) * (T % 3^j)            -- L8279

def gstAffineMulCarryS (A z T p : Nat) : Nat :=                          -- L8997
  (z + A * (T % 3^p)) / 3^p

def gstCarryS (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p                 -- L8991
def gstDigitS (R p : Nat) : Nat := R / 3^p % 3                           -- L8993

/-- Scratch copy of the real bad-pair predicate. -/
def GSTBadPairS (C d : Nat) : Prop :=                                    -- L9318
  ¬ (d = 2 ∧ (C = 0 ∨ C = 3))

def gstHandwrittenUChargeS (C : Nat) : Nat :=                            -- L9381
  if C = 0 then 5 else if C = 3 then 21 else 15

def GSTCompleteBadTrace (R : Nat) : Prop :=                              -- L8484
  ∀ j, GSTBadPair (gstCarry R j) (gstDigit R j)

def GSTNo22S (X : Nat) : Prop :=                                         -- L12669
  ∀ j, ¬ (gstDigitS X j = 2 ∧ gstDigitS X (j+1) = 2)

def gstStepCarryS (C d : Nat) : Nat := (C + 4*d) / 3                     -- L8995

-- ===== verbatim definitions: root files =====
namespace GSTCanonicalSevenAxisBridge
def digit3 (R p : Nat) : Nat := R / 3^p % 3                              -- L22
def carry4 (R p : Nat) : Nat := (4 * (R % 3^p)) / 3^p                    -- L25
end GSTCanonicalSevenAxisBridge

namespace GSTU2DEventTransport
def HappyCell (C d : Nat) : Prop := d = 2 ∧ (C = 0 ∨ C = 3)              -- L11
end GSTU2DEventTransport

namespace Nat
axiom choose : Nat → Nat → Nat   -- harness stand-in for Mathlib's binomial coefficient
end Nat

namespace GSTClimbInfiniteFamily
open GSTCanonicalSevenAxisBridge (digit3 carry4)
/-- **THE CANTORIAN CORE.** -/
def CantorianPower (K : Nat) : Prop :=                                   -- L390
  ∀ p : Nat, 1 ≤ p → digit3 (4^K) p ≠ 2
end GSTClimbInfiniteFamily

namespace GSTGraphV2Production
def residualGateRow (s k j : Nat) : Nat := s + k + 1 + j                 -- L273
end GSTGraphV2Production

-- ===== ingredient theorems: exact statements (axiom stand-ins) =====
-- monolith
axiom hasTernaryTwo_of_digit (n : Nat) (q : Nat) (h : n / 3^q % 3 = 2) :
    hasTernaryTwo n = true                                               -- L3414
axiom has_two_imp_not_no_two (n : Nat) : hasTernaryTwo n = true → noTernaryTwo n = false   -- L661
axiom gst_complete_bad_of_no_navigation (R : Nat) (hno : ¬ GSTNavigationWitness R) :
    GSTCompleteBadTrace R                                               -- L8495
axiom gst_omega_gate_zero_closes_parent (s k m : Nat) (hs : 1 ≤ s)
    (hzero : ∃ j, GSTOmegaGatePolynomial (gstOmega s k m j) = 0) :
    GSTNavigationWitness (gstNavigationConstant s (1+3^k*m))           -- L6973
axiom gst_residual_null_origin_one_bad_impossible_allS (s : Nat) (hs : 1 ≤ s)
    (hBad : GSTOmegaInfiniteBadTrace s 1 1) : False                     -- L10653
axiom gst_residual_null_second_trit_one_impossibleS (s n : Nat) (hs : 2 ≤ s) (hn : 1 ≤ n)
    (hn1 : n % 3 = 1) (hu1 : (n/3) % 3 = 1)
    (hBad : GSTOmegaInfiniteBadTrace s 1 n) : False                     -- L10897
axiom gst_residual_null_bad_forces_deeper_originS (s n : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n)
    (hn1 : n % 3 = 1) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : 1 ≤ n / 3   -- L10668
axiom gst_origin_digit2_bad_impossible (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb2 : b % 3 = 2)
    (hbad : GSTCompleteBadTrace (gstNavigationConstant s b)) : False     -- L8519
axiom gst_origin_one_bad_impossible (s : Nat) (hs : 2 ≤ s)
    (hbad : GSTCompleteBadTrace (gstNavigationConstant s 1)) : False     -- L8531
axiom gstAffineS_forward_exact_all (D X p : Nat) :
    gstAffineMulCarryS 4 D X (p+1) = gstStepCarryS (gstAffineMulCarryS 4 D X p) (gstDigitS X p)   -- L9212
axiom gst_bad_prefix_u_potential_boundS (D X K : Nat) (hD : D < 4)
    (hbad : ∀ j, j < K → GSTBadPairS (gstAffineMulCarryS 4 D X j) (gstDigitS X j)) :
    24*(X % 3^K) + gstHandwrittenUChargeS D ≤ 3^K * gstHandwrittenUChargeS (gstAffineMulCarryS 4 D X K)   -- L9458
axiom gst_complete_bad_u_potential_terminal_boundS (D X K : Nat) (hD : D < 4)
    (hbad : ∀ j, GSTBadPairS (gstAffineMulCarryS 4 D X j) (gstDigitS X j))
    (hempty : D + 4*X < 3^K) : 24*X + gstHandwrittenUChargeS D ≤ 5*3^K   -- L9508
axiom gst_seed_one_complete_bad_u_boundS (X K : Nat)
    (hbad : ∀ j, GSTBadPairS (gstAffineMulCarryS 4 1 X j) (gstDigitS X j))
    (hempty : 1 + 4*X < 3^K) : 24*X + 15 ≤ 5*3^K                         -- L9525
axiom gst_no22_nine_power_boundS (X m : Nat) (hX : X < 9^m) (hno : GSTNo22S X) :
    8 * X ≤ 7 * (9^m - 1)                                                -- L12734
axiom gst_no22_div_three_powS (X q : Nat) (hno : GSTNo22S X) : GSTNo22S (X / 3^q)   -- L12682
axiom gst_seeded_affine_digit_shiftS (X q j : Nat) : gstDigitS X (q+j) = gstDigitS (X / 3^q) j   -- L9042
-- root files
axiom GSTClimbInfiniteFamily.noTernaryTwo_of_forall_digit (n : Nat)
    (h : ∀ p : Nat, n / 3^p % 3 ≠ 2) : noTernaryTwo n = true             -- GSTClimbInfiniteFamily L405
axiom GSTClimbInfiniteFamily.cantorian_no_two (K : Nat) (h : GSTClimbInfiniteFamily.CantorianPower K) :
    noTernaryTwo (4^K) = true                                            -- L428
axiom GSTWorldtraceArithmetic.wt_row_five_read (m : Nat) :
    GSTCanonicalSevenAxisBridge.digit3 (4^(1+3*m)) 5 =
      GSTCanonicalSevenAxisBridge.digit3 (4 + 252*m + 15876*Nat.choose m 2) 5   -- GSTWorldtraceArithmetic L229
-- kernel-checked law files (gst-new)
axiom op114_s1_paradox_past_navigation_power_residueS (t n K : Nat) (ht : 1 ≤ t) :
    1 + gstParadoxPast t (gstNavigationConstant t n) K = 4^(3^t * (n % 3^K)) % 3^(t+1+K)   -- S1 L43
axiom op114_s4_digit3_eq_gstDigitS (R p : Nat) :
    GSTCanonicalSevenAxisBridge.digit3 R p = gstDigitS R p               -- S4 L14
axiom op114_s4_navigation_digit_is_power_digit (s b k : Nat) :
    gstDigitS (gstNavigationConstant s b) k = gstDigitS (4^(3^s * b)) (s + k + 1)   -- S4 L20
axiom op114_s4_odometer_law (p m a : Nat) (ha : a < 3) :
    gstDigitS (4^(m + a * 3^p)) (p + 1) = (gstDigitS (4^m) (p + 1) + a) % 3   -- S4 L43
axiom op114_s4_navigation_cut_law_via_odometerS (s a k m : Nat) :
    gstDigitS (gstNavigationConstant s (a + 3^k * m)) k =
      (gstDigitS (gstNavigationConstant s a) k + m % 3) % 3             -- S4 L138
axiom op114_s7_gate_row_eq_succ (s k j : Nat) :
    GSTGraphV2Production.residualGateRow s k j = (s + k + j) + 1        -- S7 L123
axiom op114_s7_gate_row_cut_digit (s k m j : Nat) :
    GSTCanonicalSevenAxisBridge.digit3 (4^(3^(s+k+j) * (m / 3^j))) (GSTGraphV2Production.residualGateRow s k j)
      = (m / 3^j) % 3                                                    -- S7 L131

open GSTCanonicalSevenAxisBridge (digit3 carry4)
open GSTU2DEventTransport (HappyCell)
open GSTClimbInfiniteFamily (CantorianPower cantorian_no_two noTernaryTwo_of_forall_digit)
