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
/-! # Operation 114, seat PA (Division A — nonlinear correction elimination): FORCING LAWS.
Repository mathematics only.  Every ingredient is a theorem of the repository (line numbers in
operation-114/reports/PA.md).  Tactics: exact, intro, rw, refine, induction, by_cases, omega, decide on
closed numerals; core `Nat` lemmas only.  No sorry / admit / axiom / native_decide / set_option. -/

/-! ## 0. Digit bridges (repository predicates) -/

/-- Every digit of a `noTernaryTwo` number is not two (`hasTernaryTwo_of_digit` L3414 × `has_two_imp_not_no_two` L661). -/
theorem op114_pa_digit_ne_two_of_no_two (n q : Nat) (h : noTernaryTwo n = true) :
    gstDigit n q ≠ 2 := by
  intro hd
  have h2 : hasTernaryTwo n = true := hasTernaryTwo_of_digit n q hd
  have hf := has_two_imp_not_no_two n h2
  rw [h] at hf
  exact Bool.noConfusion hf

/-- Converse: a number whose digits are all not two passes `noTernaryTwo` (`noTernaryTwo_of_forall_digit`, GSTClimbInfiniteFamily L405). -/
theorem op114_pa_no_two_of_digits (n : Nat) (h : ∀ q, gstDigit n q ≠ 2) :
    noTernaryTwo n = true :=
  noTernaryTwo_of_forall_digit n (fun p => h p)

/-- Prefix digits: digit `p` of the prefix `X % 3^N` (`p < N`) is digit `p` of `X` (core arithmetic; the
root file's `digit3_window` is the instance `p = N − 1`). -/
theorem op114_pa_prefix_digit (X N p : Nat) (hp : p < N) :
    gstDigit (X % 3^N) p = gstDigit X p := by
  unfold gstDigit
  have h1 : 3^N = 3^p * 3^(N-p) := by rw [← Nat.pow_add]; congr 1; omega
  rw [h1, Nat.mod_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide))), Nat.zero_add]
  have h3 : 3 ∣ 3^(N-p) := by
    have h4 : 3^(N-p) = 3^(N-p-1) * 3 := by rw [← Nat.pow_succ]; congr 1; omega
    rw [h4]; exact Nat.dvd_mul_left 3 _
  rw [Nat.mod_mod_of_dvd _ h3]

/-- The repository's bounded-row predicate: no digit two in rows `0, …, R` is `noTernaryTwo` of the prefix. -/
theorem op114_pa_no_two_prefix_of_digits (X R : Nat) (h : ∀ p, p ≤ R → gstDigit X p ≠ 2) :
    noTernaryTwo (X % 3^(R+1)) = true := by
  refine noTernaryTwo_of_forall_digit _ (fun p => ?_)
  by_cases hp : p < R + 1
  · have hd := op114_pa_prefix_digit X (R+1) p hp
    unfold gstDigit at hd
    rw [hd]
    exact h p (by omega)
  · have hlt : X % 3^(R+1) < 3^p :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (Nat.pow_le_pow_right (by decide : (3:Nat) > 0) (by omega))
    have hd : (X % 3^(R+1)) / 3^p = 0 := Nat.div_eq_of_lt hlt
    rw [hd, Nat.zero_mod]
    decide

/-- Converse direction of the bounded-row predicate. -/
theorem op114_pa_digits_of_no_two_prefix (X R : Nat) (h : noTernaryTwo (X % 3^(R+1)) = true) :
    ∀ p, p ≤ R → gstDigit X p ≠ 2 := by
  intro p hp hd
  have hn := op114_pa_digit_ne_two_of_no_two _ p h
  rw [op114_pa_prefix_digit X (R+1) p (by omega)] at hn
  exact hn hd

/-- A quiet word stays quiet under every prefix cut. -/
theorem op114_pa_quiet_mod_pow (X : Nat) (hQ : ∀ i, gstDigit X i ≠ 2) (N : Nat) :
    ∀ i, gstDigit (X % 3^N) i ≠ 2 := by
  intro i
  by_cases hi : i < N
  · rw [op114_pa_prefix_digit X N i hi]; exact hQ i
  · have hlt : X % 3^N < 3^i :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (Nat.pow_le_pow_right (by decide : (3:Nat) > 0) (by omega))
    have hd : gstDigit (X % 3^N) i = 0 := by
      unfold gstDigit
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
    rw [hd]; decide

/-- A Cantorian power has no digit two at any row (row zero is `1`: `cantorian_no_two` L428). -/
theorem op114_pa_cantorian_power_quiet (K : Nat) (hC : CantorianPower K) :
    ∀ j, gstDigit (4^K) j ≠ 2 :=
  fun j => op114_pa_digit_ne_two_of_no_two (4^K) j (cantorian_no_two K hC)

/-! ## 1. The forced configuration: quietness forces the complete bad-wave trace and the Ω∞ bad trace -/

/-- No digit two means no Navigation witness, whatever the carries. -/
theorem op114_pa_no_witness_of_quiet (T : Nat) (hQ : ∀ i, gstDigit T i ≠ 2) :
    ¬ GSTNavigationWitness T := fun h =>
  Exists.elim h (fun j hj => hQ j hj.1)

/-- **FORCED CONFIGURATION 1** (`gst_complete_bad_of_no_navigation` L8495): a Navigation state without
digit two is accepted by the four-state bad-wave automaton at every row. -/
theorem op114_pa_complete_bad_of_quiet (T : Nat) (hQ : ∀ i, gstDigit T i ≠ 2) :
    GSTCompleteBadTrace T :=
  gst_complete_bad_of_no_navigation T (op114_pa_no_witness_of_quiet T hQ)

/-- The Navigation state of a Cantorian power is quiet at every row (`CantorianPower` L390 × the S4 bridge). -/
theorem op114_pa_navigation_quiet_of_cantorian (s b : Nat) (hC : CantorianPower (3^s * b)) :
    ∀ i, gstDigit (gstNavigationConstant s b) i ≠ 2 := by
  intro i hi
  have h1 : gstDigitS (gstNavigationConstant s b) i = gstDigitS (4^(3^s * b)) (s + i + 1) :=
    op114_s4_navigation_digit_is_power_digit s b i
  have h2 : digit3 (4^(3^s * b)) (s + i + 1) = gstDigitS (4^(3^s * b)) (s + i + 1) :=
    (op114_s4_digit3_eq_gstDigitS _ _).symm
  exact hC (s + i + 1) (by omega) (by rw [h2, ← h1]; exact hi)

/-- **FORCING LAW 1 (complete bad trace).**  If `4^(3^s * b)` has no digit two at any row `≥ 1`
(the repository's `CantorianPower`), its Navigation state `Nav(s,b)` is a complete bad-wave trace. -/
theorem op114_pa_cantorian_complete_bad (s b : Nat) (hC : CantorianPower (3^s * b)) :
    GSTCompleteBadTrace (gstNavigationConstant s b) :=
  op114_pa_complete_bad_of_quiet _ (op114_pa_navigation_quiet_of_cantorian s b hC)

/-- **FORCED CONFIGURATION 2** (`gst_omega_parent_projection` L6925 × `gst_omega_gate_polynomial_zero_iff`
L6943 × `gst_omega_gate_zero_closes_parent` L6973): a quiet one-origin Navigation state
`Nav(s, 1 + 3^k m)` has the Ω∞ bad trace — the collision polynomial of its nonlinear correction
stream is nonzero at every row. -/
theorem op114_pa_omega_bad_of_quiet (s k m : Nat) (hs : 1 ≤ s)
    (hQ : ∀ i, gstDigit (gstNavigationConstant s (1 + 3^k * m)) i ≠ 2) :
    GSTOmegaInfiniteBadTrace s k m := by
  unfold GSTOmegaInfiniteBadTrace
  intro j
  show GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0
  intro h0
  exact op114_pa_no_witness_of_quiet _ hQ (gst_omega_gate_zero_closes_parent s k m hs ⟨j, h0⟩)

/-- **FORCING LAW 2 (Ω∞ bad trace).**  `CantorianPower (3^s * (1 + 3^k * m))`, `s ≥ 1`, forces the
Ω∞ state `(s,k,m)` into the infinite bad orbit. -/
theorem op114_pa_cantorian_omega_bad (s k m : Nat) (hs : 1 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3^k * m))) :
    GSTOmegaInfiniteBadTrace s k m :=
  op114_pa_omega_bad_of_quiet s k m hs (op114_pa_navigation_quiet_of_cantorian s (1 + 3^k * m) hC)

/-! ## 2. The configurations forbidden by GST laws -/

/-- **FORBIDDEN 1 — the gate row** (`gst_origin_digit2_bad_impossible` L8519): no Cantorian power
`4^(3^s * b)` with `s ≥ 1` and `b ≡ 2 (mod 3)`. -/
theorem op114_pa_cantorian_forbids_origin_two (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb2 : b % 3 = 2) :
    ¬ CantorianPower (3^s * b) := fun hC =>
  gst_origin_digit2_bad_impossible s b hs hb hb2 (op114_pa_cantorian_complete_bad s b hC)

/-- **FORBIDDEN 2 — the unit origin** (`gst_origin_one_bad_impossible` L8531): no Cantorian power
`4^(3^s)` with `s ≥ 2`. -/
theorem op114_pa_cantorian_forbids_origin_one (s : Nat) (hs : 2 ≤ s) :
    ¬ CantorianPower (3^s * 1) := fun hC =>
  gst_origin_one_bad_impossible s hs (op114_pa_cantorian_complete_bad s 1 hC)

/-- **FORBIDDEN 3 — the residual NULL base** (`gst_residual_null_origin_one_bad_impossible_allS` L10653):
no Cantorian power `4^(3^s * 4)` with `s ≥ 1`. -/
theorem op114_pa_cantorian_forbids_origin_four (s : Nat) (hs : 1 ≤ s) :
    ¬ CantorianPower (3^s * 4) := by
  intro hC
  have hC' : CantorianPower (3^s * (1 + 3 * 1)) := by
    have h : (3^s * (1 + 3 * 1) : Nat) = 3^s * 4 := rfl
    rw [h]; exact hC
  exact gst_residual_null_origin_one_bad_impossible_allS s hs (op114_pa_cantorian_omega_bad s 1 1 hs hC')

/-- **FORBIDDEN 4 — the second origin trit** (`gst_residual_null_second_trit_one_impossibleS` L10897):
no Cantorian power `4^(3^s * (1 + 3m))` with `s ≥ 2` and `m ≡ 4 (mod 9)`, i.e. no Cantorian power whose
origin is `≡ 13 (mod 27)` at level `s ≥ 2`. -/
theorem op114_pa_cantorian_forbids_second_trit (s m : Nat) (hs : 2 ≤ s) (hm : m % 9 = 4) :
    ¬ CantorianPower (3^s * (1 + 3 * m)) := by
  intro hC
  have h1 : m % 3 = 1 := by omega
  have h2 : (m / 3) % 3 = 1 := by omega
  have hm1 : 1 ≤ m := by omega
  exact gst_residual_null_second_trit_one_impossibleS s m hs hm1 h1 h2
    (op114_pa_cantorian_omega_bad s 1 m (by omega) hC)

/-- Trit form of FORBIDDEN 4: under quietness the remaining origin `m` of a one-origin state
(`origin = 1 + 3m`) cannot begin `1,1` (least significant trits first) at level `s ≥ 2`. -/
theorem op114_pa_cantorian_second_trit_not_one (s m : Nat) (hs : 2 ≤ s)
    (hC : CantorianPower (3^s * (1 + 3 * m))) :
    m % 3 ≠ 1 ∨ (m / 3) % 3 ≠ 1 := by
  by_cases h1 : m % 3 = 1
  · by_cases h2 : (m / 3) % 3 = 1
    · exact absurd hC (op114_pa_cantorian_forbids_second_trit s m hs (by omega))
    · exact Or.inr h2
  · exact Or.inl h1

/-- **FORCED DESCENT** (`gst_residual_null_bad_forces_deeper_originS` L10668): quietness of the one-origin
state with `m ≡ 1 (mod 3)` forces the remaining origin `m / 3` to be positive. -/
theorem op114_pa_cantorian_forces_deeper_origin (s n : Nat) (hs : 1 ≤ s) (hn : 1 ≤ n) (hn1 : n % 3 = 1)
    (hC : CantorianPower (3^s * (1 + 3 * n))) : 1 ≤ n / 3 :=
  gst_residual_null_bad_forces_deeper_originS s n hs hn hn1 (op114_pa_cantorian_omega_bad s 1 n hs hC)

/-- Digit form of a non-Cantorian exponent: some row `≥ 1` carries digit two. -/
theorem op114_pa_exists_digit_two_of_not_cantorian (K : Nat) (h : ¬ CantorianPower K) :
    ∃ p, 1 ≤ p ∧ digit3 (4^K) p = 2 := by
  by_cases hex : ∃ p, 1 ≤ p ∧ digit3 (4^K) p = 2
  · exact hex
  · exfalso
    apply h
    intro p hp
    by_cases hd : digit3 (4^K) p = 2
    · exact absurd ⟨p, hp, hd⟩ hex
    · exact hd

/-- Digit-two form of FORBIDDEN 1. -/
theorem op114_pa_digit_two_of_origin_two (s b : Nat) (hs : 1 ≤ s) (hb : 1 ≤ b) (hb2 : b % 3 = 2) :
    ∃ p, 1 ≤ p ∧ digit3 (4^(3^s * b)) p = 2 :=
  op114_pa_exists_digit_two_of_not_cantorian _ (op114_pa_cantorian_forbids_origin_two s b hs hb hb2)

/-- Digit-two form of FORBIDDEN 2. -/
theorem op114_pa_digit_two_of_origin_one (s : Nat) (hs : 2 ≤ s) :
    ∃ p, 1 ≤ p ∧ digit3 (4^(3^s * 1)) p = 2 :=
  op114_pa_exists_digit_two_of_not_cantorian _ (op114_pa_cantorian_forbids_origin_one s hs)

/-- Digit-two form of FORBIDDEN 3. -/
theorem op114_pa_digit_two_of_origin_four (s : Nat) (hs : 1 ≤ s) :
    ∃ p, 1 ≤ p ∧ digit3 (4^(3^s * 4)) p = 2 :=
  op114_pa_exists_digit_two_of_not_cantorian _ (op114_pa_cantorian_forbids_origin_four s hs)

/-- Digit-two form of FORBIDDEN 4. -/
theorem op114_pa_digit_two_of_second_trit (s m : Nat) (hs : 2 ≤ s) (hm : m % 9 = 4) :
    ∃ p, 1 ≤ p ∧ digit3 (4^(3^s * (1 + 3 * m))) p = 2 :=
  op114_pa_exists_digit_two_of_not_cantorian _ (op114_pa_cantorian_forbids_second_trit s m hs hm)

/-! ## 3. The gate row and the odometer: residue classes forced on the origin (S7 × S4) -/

/-- **GATE ROW** (S7 `op114_s7_gate_row_cut_digit` × `op114_s7_gate_row_eq_succ`): a Cantorian power
`4^(3^a * core)` forces the first trit of its core into `{0, 1}`. -/
theorem op114_pa_cantorian_forces_core_trit (a core : Nat) (hC : CantorianPower (3^a * core)) :
    core % 3 ≠ 2 := by
  have h := op114_s7_gate_row_cut_digit a 0 core 0
  simp only [op114_s7_gate_row_eq_succ, Nat.pow_zero, Nat.div_one, Nat.add_zero] at h
  rw [← h]
  exact hC (a + 1) (Nat.succ_pos a)

/-- The gate row of a Cantorian power carries no Happy cell (S7 `op114_s7_gate_row_happy`, contrapositive). -/
theorem op114_pa_cantorian_no_gate_happy (a core : Nat) (hC : CantorianPower (3^a * core)) :
    ¬ HappyCell (carry4 (4^(3^a * core)) (a + 1)) (digit3 (4^(3^a * core)) (a + 1)) := by
  intro h
  exact hC (a + 1) (Nat.succ_pos a) h.1

/-- **ODOMETER × QUIET, lift form** (S4 `op114_s4_odometer_law`): if the lift `m + a·3^p` (`a < 3`) has no
digit two, the lifted trit `a` avoids the class that would expose a two at row `p+1`:
`(digit_{p+1}(4^m) + a) % 3 ≠ 2` — exactly one of the three lifts is excluded. -/
theorem op114_pa_odometer_forces_lift (p m a : Nat) (ha : a < 3)
    (h : noTernaryTwo (4^(m + a * 3^p)) = true) :
    (gstDigit (4^m) (p + 1) + a) % 3 ≠ 2 := by
  have h1 : gstDigitS (4^(m + a * 3^p)) (p + 1) ≠ 2 :=
    op114_pa_digit_ne_two_of_no_two (4^(m + a * 3^p)) (p + 1) h
  have h2 := op114_s4_odometer_law p m a ha
  rw [h2] at h1
  exact h1

/-- **ODOMETER × QUIET, cut form** (S4 `op114_s4_navigation_cut_law_via_odometerS`): a quiet Navigation
state `Nav(s, a + 3^k m)` forces the lifted origin trit `m % 3` out of the class exposing a two at cut `k`. -/
theorem op114_pa_cut_forces_origin_trit (s a k m : Nat)
    (h : ∀ i, gstDigit (gstNavigationConstant s (a + 3^k * m)) i ≠ 2) :
    (gstDigit (gstNavigationConstant s a) k + m % 3) % 3 ≠ 2 := by
  have h1 : gstDigitS (gstNavigationConstant s (a + 3^k * m)) k ≠ 2 := h k
  have h2 := op114_s4_navigation_cut_law_via_odometerS s a k m
  rw [h2] at h1
  exact h1

/-! ## 4. The named GST ceilings on the forced configuration -/

/-- A quiet word is a seeded bad trace for every seed (definition of `GSTBadPairS` L9318). -/
theorem op114_pa_seeded_bad_of_quiet (X : Nat) (hQ : ∀ i, gstDigitS X i ≠ 2) (D : Nat) (j : Nat) :
    GSTBadPairS (gstAffineMulCarryS 4 D X j) (gstDigitS X j) := by
  unfold GSTBadPairS
  intro h
  exact hQ j h.1

/-- **CEILING 1** (`gst_bad_prefix_u_potential_boundS` L9458): the U-potential bound at every depth `K`
for a quiet word and every seed `D < 4`. -/
theorem op114_pa_quiet_u_potential_bound (X : Nat) (hQ : ∀ i, gstDigitS X i ≠ 2) (D : Nat) (hD : D < 4)
    (K : Nat) :
    24 * (X % 3^K) + gstHandwrittenUChargeS D ≤
      3^K * gstHandwrittenUChargeS (gstAffineMulCarryS 4 D X K) :=
  gst_bad_prefix_u_potential_boundS D X K hD (fun j _ => op114_pa_seeded_bad_of_quiet X hQ D j)

/-- **CEILING 2** (`gst_complete_bad_u_potential_terminal_boundS` L9508): the terminal U-bound of a quiet
word once the seeded output `D + 4X` has emptied below `3^K`. -/
theorem op114_pa_quiet_u_terminal_bound (X : Nat) (hQ : ∀ i, gstDigitS X i ≠ 2) (D : Nat) (hD : D < 4)
    (K : Nat) (hempty : D + 4 * X < 3^K) :
    24 * X + gstHandwrittenUChargeS D ≤ 5 * 3^K :=
  gst_complete_bad_u_potential_terminal_boundS D X K hD (op114_pa_seeded_bad_of_quiet X hQ D) hempty

/-- **CEILING 2'** (`gst_seed_one_complete_bad_u_boundS` L9525): the brief's `24·X + 15 ≤ 5·3^K`. -/
theorem op114_pa_quiet_u_terminal_bound_seed_one (X K : Nat) (hQ : ∀ i, gstDigitS X i ≠ 2)
    (hempty : 1 + 4 * X < 3^K) :
    24 * X + 15 ≤ 5 * 3^K :=
  gst_seed_one_complete_bad_u_boundS X K (op114_pa_seeded_bad_of_quiet X hQ 1) hempty

/-- A quiet word is `22`-free (definition of `GSTNo22S` L12669). -/
theorem op114_pa_quiet_no22 (X : Nat) (hQ : ∀ i, gstDigitS X i ≠ 2) : GSTNo22S X := by
  unfold GSTNo22S
  intro j h
  exact hQ j h.1

/-- **CEILING 3** (`gst_no22_nine_power_boundS` L12734): a quiet word in every base-nine block:
`8·X ≤ 7·(9^m − 1)` whenever `X < 9^m`. -/
theorem op114_pa_quiet_nine_power_bound (X : Nat) (hQ : ∀ i, gstDigitS X i ≠ 2) (m : Nat) (hX : X < 9^m) :
    8 * X ≤ 7 * (9^m - 1) :=
  gst_no22_nine_power_boundS X m hX (op114_pa_quiet_no22 X hQ)

/-- **CEILING 3 at every suffix cut** (`gst_no22_div_three_powS` L12682). -/
theorem op114_pa_quiet_nine_power_bound_suffix (X : Nat) (hQ : ∀ i, gstDigitS X i ≠ 2) (q m : Nat)
    (hX : X / 3^q < 9^m) :
    8 * (X / 3^q) ≤ 7 * (9^m - 1) :=
  gst_no22_nine_power_boundS _ m hX (gst_no22_div_three_powS X q (op114_pa_quiet_no22 X hQ))

/-! ## 5. What quietness adds beyond the GST ceilings -/

/-- A quiet word never drives the affine carry into the GST+ space: with seed `D < 3` the carry stays `< 3`
at every depth (`gstAffineS_forward_exact_all` L9212; carry `3` requires a digit two). -/
theorem op114_pa_quiet_carry_lt_three (X : Nat) (hQ : ∀ i, gstDigitS X i ≠ 2) :
    ∀ j, ∀ D : Nat, D < 3 → gstAffineMulCarryS 4 D X j < 3 := by
  intro j
  induction j with
  | zero =>
      intro D hD
      have h0 : gstAffineMulCarryS 4 D X 0 = D := by
        unfold gstAffineMulCarryS
        simp only [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero, Nat.div_one]
      rw [h0]
      exact hD
  | succ j ih =>
      intro D hD
      rw [gstAffineS_forward_exact_all D X j]
      have hc := ih D hD
      unfold gstStepCarryS
      have hdlt : gstDigitS X j < 3 := Nat.mod_lt _ (by decide)
      have hdne := hQ j
      unfold gstDigitS at hdlt hdne
      show (gstAffineMulCarryS 4 D X j + 4 * (X / 3^j % 3)) / 3 < 3
      omega

/-- Hence the U-charge of the affine carry is at most `15` at every depth. -/
theorem op114_pa_quiet_u_charge_le_fifteen (X : Nat) (hQ : ∀ i, gstDigitS X i ≠ 2) (D : Nat) (hD : D < 3)
    (j : Nat) : gstHandwrittenUChargeS (gstAffineMulCarryS 4 D X j) ≤ 15 := by
  have hc := op114_pa_quiet_carry_lt_three X hQ j D hD
  unfold gstHandwrittenUChargeS
  by_cases h0 : gstAffineMulCarryS 4 D X j = 0
  · rw [if_pos h0]; decide
  · rw [if_neg h0, if_neg (by omega)]; decide

/-- **CEILING 1, sharpened by quietness**: `24·(X % 3^K) + q(D) ≤ 15·3^K` for every seed `D < 3`
(the repository's own constant is `21·3^K`, attained only through a carry `3` that a quiet word never has). -/
theorem op114_pa_quiet_u_potential_bound_sharp (X : Nat) (hQ : ∀ i, gstDigitS X i ≠ 2) (D : Nat) (hD : D < 3)
    (K : Nat) :
    24 * (X % 3^K) + gstHandwrittenUChargeS D ≤ 15 * 3^K := by
  have h := op114_pa_quiet_u_potential_bound X hQ D (by omega) K
  have hq := op114_pa_quiet_u_charge_le_fifteen X hQ D hD K
  calc 24 * (X % 3^K) + gstHandwrittenUChargeS D
      ≤ 3^K * gstHandwrittenUChargeS (gstAffineMulCarryS 4 D X K) := h
    _ ≤ 3^K * 15 := Nat.mul_le_mul_left _ hq
    _ = 15 * 3^K := Nat.mul_comm _ _

/-- **THE QUIET CEILING (sharp).**  A quiet word below `3^K` fills at most half of the block:
`2·X + 1 ≤ 3^K` (its digits are `0,1`; the extremal word is `11…1`). -/
theorem op114_pa_quiet_ceiling (X K : Nat) (hQ : ∀ i, gstDigitS X i ≠ 2) (hX : X < 3^K) :
    2 * X + 1 ≤ 3^K := by
  induction K generalizing X with
  | zero =>
      have hp0 : (3:Nat)^0 = 1 := rfl
      have : X = 0 := by omega
      subst this
      decide
  | succ K ih =>
      have hd : X % 3 ≠ 2 := by
        have h0 := hQ 0
        unfold gstDigitS at h0
        rw [Nat.pow_zero, Nat.div_one] at h0
        exact h0
      have hdlt : X % 3 < 3 := Nat.mod_lt _ (by decide)
      have hpow : 3^(K+1) = 3 * 3^K := by rw [Nat.pow_succ, Nat.mul_comm]
      have hX3 : X / 3 < 3^K := by
        have hX' : X < 3 * 3^K := by rw [← hpow]; exact hX
        exact Nat.div_lt_of_lt_mul hX'
      have hQ3 : ∀ i, gstDigitS (X / 3) i ≠ 2 := by
        intro i
        show gstDigitS (X / 3^1) i ≠ 2
        rw [← gst_seeded_affine_digit_shiftS X 1 i]
        exact hQ (1 + i)
      have h := ih (X / 3) hQ3 hX3
      have hdecomp := Nat.div_add_mod X 3
      omega

/-- The quiet ceiling implies the sharpened GST ceiling (`D = 0`, `q(0) = 5`). -/
theorem op114_pa_quiet_ceiling_implies_u (X K : Nat) (h : 2 * (X % 3^K) + 1 ≤ 3^K) :
    24 * (X % 3^K) + 5 ≤ 15 * 3^K := by
  have hp : (0:Nat) < 3^K := Nat.pow_pos (by decide)
  omega

/-- The quiet ceiling implies the bad-language ceiling (`m ≥ 1`). -/
theorem op114_pa_quiet_ceiling_implies_no22 (X : Nat) (m : Nat) (h : 2 * X + 1 ≤ 9^m) :
    8 * X ≤ 7 * (9^m - 1) := by
  have hp : (1:Nat) ≤ 9^m := Nat.one_le_pow _ _ (by decide)
  omega

/-! ## 6. The two ceilings on a Cantorian power (the M6 law-5 form) -/

/-- **FORCING LAW 3 (two independent ceilings on a Cantorian power).**  If `K` is Cantorian, the power
`4^K` is a quiet word and satisfies, at every depth `P` and every block `m`:
`24·(4^K % 3^P) + 5 ≤ 15·3^P` (hence the repository's `≤ 21·3^P`), `8·4^K ≤ 7·(9^m − 1)`, and the
sharp quiet ceiling `2·(4^K % 3^P) + 1 ≤ 3^P`. -/
theorem op114_pa_cantorian_two_ceilings (K : Nat) (hC : CantorianPower K) :
    (∀ P, 24 * (4^K % 3^P) + 5 ≤ 15 * 3^P) ∧
    (∀ P, 24 * (4^K % 3^P) + 5 ≤ 21 * 3^P) ∧
    (∀ m, 4^K < 9^m → 8 * 4^K ≤ 7 * (9^m - 1)) ∧
    (∀ P, 2 * (4^K % 3^P) + 1 ≤ 3^P) := by
  have hQ := op114_pa_cantorian_power_quiet K hC
  have hq0 : gstHandwrittenUChargeS 0 = 5 := rfl
  refine ⟨?_, ?_, fun m hm => op114_pa_quiet_nine_power_bound (4^K) hQ m hm, ?_⟩
  · intro P
    have h := op114_pa_quiet_u_potential_bound_sharp (4^K) hQ 0 (by decide) P
    rw [hq0] at h
    exact h
  · intro P
    have h := op114_pa_quiet_u_potential_bound_sharp (4^K) hQ 0 (by decide) P
    rw [hq0] at h
    have hp : (0:Nat) < 3^P := Nat.pow_pos (by decide)
    omega
  · intro P
    exact op114_pa_quiet_ceiling (4^K % 3^P) P (op114_pa_quiet_mod_pow (4^K) hQ P)
      (Nat.mod_lt _ (Nat.pow_pos (by decide)))

/-! ## 7. The Ω Past packet of a quiet Navigation state -/

/-- The Past packet of a Navigation state at depth `K`, measured in packets of size `3^(s+1)`, is the
`K`-digit prefix of the state (`gstParadoxPast` L8279). -/
theorem op114_pa_past_packet_prefix (s : Nat) (T K : Nat) :
    gstParadoxPast s T K / 3^(s+1) = T % 3^K := by
  unfold gstParadoxPast
  exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))

/-- **FORCING LAW 4 (Ω Past packet).**  The Past packet of a quiet Navigation state is a `22`-free word
obeying the bad-language ceiling in every base-nine block. -/
theorem op114_pa_quiet_past_packet_no22 (s : Nat) (T : Nat) (hQ : ∀ i, gstDigit T i ≠ 2) (K : Nat) :
    GSTNo22S (gstParadoxPast s T K / 3^(s+1)) ∧
    ∀ m, gstParadoxPast s T K / 3^(s+1) < 9^m →
      8 * (gstParadoxPast s T K / 3^(s+1)) ≤ 7 * (9^m - 1) := by
  rw [op114_pa_past_packet_prefix s T K]
  have hqm := op114_pa_quiet_mod_pow T hQ K
  exact ⟨op114_pa_quiet_no22 _ hqm, fun m hm => op114_pa_quiet_nine_power_bound _ hqm m hm⟩

/-- Digits of `1 + 3^N * Y` (`N ≥ 1`): the low block is `1, 0, …, 0` and the digits from `N` upward
are the digits of `Y` (`gst_seeded_affine_digit_shiftS` L9042). -/
theorem op114_pa_quiet_add_shift (Y : Nat) (N : Nat) (hN : 1 ≤ N) (hY : ∀ j, gstDigitS Y j ≠ 2) :
    ∀ i, gstDigitS (1 + 3^N * Y) i ≠ 2 := by
  intro i
  by_cases hi : N ≤ i
  · have hdiv : (1 + 3^N * Y) / 3^N = Y := by
      rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
      have h1 : 1 < 3^N :=
        Nat.lt_of_lt_of_le (by decide : 1 < 3^1) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt h1, Nat.zero_add]
    have h := gst_seeded_affine_digit_shiftS (1 + 3^N * Y) N (i - N)
    rw [hdiv] at h
    have hi' : N + (i - N) = i := by omega
    rw [hi'] at h
    rw [h]
    exact hY _
  · by_cases h0 : i = 0
    · subst h0
      unfold gstDigitS
      rw [Nat.pow_zero, Nat.div_one]
      have hp : 3^N = 3 * 3^(N-1) := by rw [← Nat.pow_succ']; congr 1; omega
      rw [hp, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      decide
    · have h1 : 1 ≤ i := by omega
      have hp : 3^N = 3^i * 3^(N-i) := by rw [← Nat.pow_add]; congr 1; omega
      have hlt : 1 < 3^i :=
        Nat.lt_of_lt_of_le (by decide : 1 < 3^1) (Nat.pow_le_pow_right (by decide) (by omega))
      unfold gstDigitS
      have hp2 : 3^(N-i) = 3 * 3^(N-i-1) := by rw [← Nat.pow_succ']; congr 1; omega
      rw [hp, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt hlt, Nat.zero_add, hp2, Nat.mul_assoc, Nat.mul_mod_right]
      decide

/-- **FORCING LAW 4' (Ω Past packet, quiet form).**  Under quietness the Past packet together with its
origin unit `1 + gstParadoxPast s T K` is a quiet word (`= 1 + 3^(s+1) · (T % 3^K)`). -/
theorem op114_pa_quiet_past_packet_quiet (s : Nat) (T K : Nat) (hQ : ∀ i, gstDigit T i ≠ 2) :
    ∀ i, gstDigitS (1 + gstParadoxPast s T K) i ≠ 2 := by
  have h1 : 1 + gstParadoxPast s T K = 1 + 3^(s+1) * (T % 3^K) := rfl
  rw [h1]
  exact op114_pa_quiet_add_shift (T % 3^K) (s+1) (by omega) (op114_pa_quiet_mod_pow T hQ K)

/-- **Prefix stability of quietness through the Ω packet** (S1 target law × Forcing Law 4'): if the
Navigation state `Nav(s,b)` is quiet, the perfect-power residue of the origin prefix — the number
`1 + Past` — is quiet at every row: quietness of `4^(3^s b)` forces quietness of the low `s+1+K`
digits of `4^(3^s · (b % 3^K))`. -/
theorem op114_pa_quiet_power_residue_of_origin_prefix (s b K : Nat) (hs : 1 ≤ s)
    (hQ : ∀ i, gstDigit (gstNavigationConstant s b) i ≠ 2) :
    ∀ i, gstDigit (4^(3^s * (b % 3^K)) % 3^(s+1+K)) i ≠ 2 := by
  have h := op114_s1_paradox_past_navigation_power_residueS s b K hs
  rw [← h]
  exact op114_pa_quiet_past_packet_quiet s (gstNavigationConstant s b) K hQ

/-- **FORCING LAW 4'' (Ω Future packet).**  The Future packet, measured in units of its own size
`3^(s+1+K)`, is the suffix `T / 3^K` of the state and is quiet. -/
theorem op114_pa_quiet_future_packet (s : Nat) (T K : Nat) (hQ : ∀ i, gstDigit T i ≠ 2) :
    gstParadoxFuture s T K / 3^(s+1+K) = T / 3^K ∧
    ∀ i, gstDigitS (gstParadoxFuture s T K / 3^(s+1+K)) i ≠ 2 := by
  have hdiv : gstParadoxFuture s T K / 3^(s+1+K) = T / 3^K := by
    unfold gstParadoxFuture
    exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))
  refine ⟨hdiv, ?_⟩
  intro i
  rw [hdiv]
  rw [← gst_seeded_affine_digit_shiftS T K i]
  exact hQ _

/-! ## 8. The Worldtrace row -/

/-- **FORCING LAW 5 (Worldtrace row five).**  `CantorianPower (1 + 3m)` forces the Worldtrace
polynomial row `digit_5(4 + 252·m + 15876·C(m,2))` away from two (`wt_row_five_read`, GSTWorldtraceArithmetic L229). -/
theorem op114_pa_cantorian_forces_worldtrace_row_five (m : Nat) (hC : CantorianPower (1 + 3 * m)) :
    digit3 (4 + 252 * m + 15876 * Nat.choose m 2) 5 ≠ 2 := by
  have h := GSTWorldtraceArithmetic.wt_row_five_read m
  rw [← h]
  exact hC 5 (by decide)

/-! ## 9. The forced configuration is NOT forbidden: it is realized by the quiet powers 4^1 and 4^4 -/

/-- `gstDigit` above the support: digit `i ≥ N` of a number below `3^N` is zero. -/
theorem op114_pa_digit_zero_of_lt (X i N : Nat) (hX : X < 3^N) (hi : N ≤ i) :
    gstDigit X i = 0 := by
  unfold gstDigit
  have hle : 3^N ≤ 3^i := Nat.pow_le_pow_right (by decide : (3:Nat) > 0) hi
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hX hle), Nat.zero_mod]

/-- `1 = 1_3` is quiet. -/
theorem op114_pa_quiet_one : ∀ i, gstDigit 1 i ≠ 2 := by
  intro i
  by_cases h1 : 1 ≤ i
  · rw [op114_pa_digit_zero_of_lt 1 i 1 (by decide) h1]; decide
  · have h0 : i = 0 := by omega
    subst h0
    unfold gstDigit
    rw [Nat.pow_zero, Nat.div_one]
    decide

/-- `85 = 10011_3` is quiet. -/
theorem op114_pa_quiet_eighty_five : ∀ i, gstDigit 85 i ≠ 2 := by
  intro i
  by_cases h5 : 5 ≤ i
  · rw [op114_pa_digit_zero_of_lt 85 i 5 (by decide) h5]; decide
  · have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases h4 with h | h | h | h | h <;> subst h <;> decide

/-- **REALIZATION.**  `Nav(0,1) = 4/3 = 1` and `Nav(0,4) = 256/3 = 85 = 10011_3` are quiet Navigation
states: the hypothesis class of Forcing Laws 1–5 is not empty, and every ceiling of Sections 4–6 is
therefore satisfied by a genuine quiet word (a GST law forbidding the forced configuration would fail
on these states). -/
theorem op114_pa_quiet_navigation_states_exist :
    gstNavigationConstant 0 1 = 1 ∧ gstNavigationConstant 0 4 = 85 ∧
    (∀ i, gstDigit (gstNavigationConstant 0 1) i ≠ 2) ∧
    (∀ i, gstDigit (gstNavigationConstant 0 4) i ≠ 2) := by
  refine ⟨by unfold gstNavigationConstant; decide, by unfold gstNavigationConstant; decide, ?_, ?_⟩
  · intro i
    rw [show gstNavigationConstant 0 1 = 1 from by unfold gstNavigationConstant; decide]
    exact op114_pa_quiet_one i
  · intro i
    rw [show gstNavigationConstant 0 4 = 85 from by unfold gstNavigationConstant; decide]
    exact op114_pa_quiet_eighty_five i

/-- `K = 1` and `K = 4` are Cantorian exponents (the repository's own predicate): the forbidden-origin
laws of Section 2 need their level hypotheses (`s ≥ 1`, `s ≥ 2`) — at `s = 0` the forced configuration
exists. -/
theorem op114_pa_cantorian_one_and_four : CantorianPower 1 ∧ CantorianPower 4 := by
  refine ⟨?_, ?_⟩
  · intro p hp
    by_cases h1 : p = 1
    · subst h1
      unfold digit3
      rw [Nat.pow_one]
      decide
    · have hd : digit3 (4^1) p = 0 := by
        unfold digit3
        rw [Nat.pow_one]
        exact op114_pa_digit_zero_of_lt 4 p 2 (by decide) (by omega)
      rw [hd]; decide
  · intro p hp
    by_cases h6 : 6 ≤ p
    · have hd : digit3 (4^4) p = 0 := by
        unfold digit3
        exact op114_pa_digit_zero_of_lt 256 p 6 (by decide) h6
      rw [hd]; decide
    · have h5 : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
      rcases h5 with h | h | h | h | h <;> subst h <;> decide

/-- The two ceilings hold on a genuine Cantorian power (`K = 4`): the forced configuration satisfies
every GST ceiling — none of them forbids it. -/
theorem op114_pa_ceilings_hold_on_quiet_power_four :
    (∀ P, 24 * (4^4 % 3^P) + 5 ≤ 15 * 3^P) ∧
    (∀ m, 4^4 < 9^m → 8 * 4^4 ≤ 7 * (9^m - 1)) ∧
    (∀ P, 2 * (4^4 % 3^P) + 1 ≤ 3^P) :=
  let h := op114_pa_cantorian_two_ceilings 4 op114_pa_cantorian_one_and_four.2
  ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- The complete bad-wave trace and the `22`-free language both hold on the quiet Navigation state
`Nav(0,4)`: the forced configurations of Section 1 are realized, not refuted. -/
theorem op114_pa_forced_configuration_realized :
    GSTCompleteBadTrace (gstNavigationConstant 0 4) ∧
    GSTNo22S (gstNavigationConstant 0 4) ∧
    (∀ D : Nat, D < 4 → ∀ j, GSTBadPairS (gstAffineMulCarryS 4 D (gstNavigationConstant 0 4) j)
      (gstDigitS (gstNavigationConstant 0 4) j)) ∧
    ¬ GSTNavigationWitness (gstNavigationConstant 0 4) := by
  have hC : CantorianPower (3^0 * 4) := by
    have h : (3:Nat)^0 * 4 = 4 := by decide
    rw [h]; exact op114_pa_cantorian_one_and_four.2
  have hQ := op114_pa_navigation_quiet_of_cantorian 0 4 hC
  exact ⟨op114_pa_complete_bad_of_quiet _ hQ, op114_pa_quiet_no22 _ hQ,
    fun D hD j => op114_pa_seeded_bad_of_quiet _ hQ D j, op114_pa_no_witness_of_quiet _ hQ⟩

/-- The bad-wave language is strictly larger than quietness: the two ALT- digit-two cells are accepted
by the repository's automaton (`GSTBadPair` L4996) while quietness excludes them. -/
theorem op114_pa_bad_language_strictly_larger : GSTBadPair 1 2 ∧ GSTBadPair 2 2 := by
  unfold GSTBadPair
  refine ⟨?_, ?_⟩ <;> intro ⟨_, h⟩ <;> omega

#print axioms op114_pa_digit_ne_two_of_no_two
#print axioms op114_pa_no_two_of_digits
#print axioms op114_pa_prefix_digit
#print axioms op114_pa_no_two_prefix_of_digits
#print axioms op114_pa_digits_of_no_two_prefix
#print axioms op114_pa_quiet_mod_pow
#print axioms op114_pa_cantorian_power_quiet
#print axioms op114_pa_no_witness_of_quiet
#print axioms op114_pa_complete_bad_of_quiet
#print axioms op114_pa_navigation_quiet_of_cantorian
#print axioms op114_pa_cantorian_complete_bad
#print axioms op114_pa_omega_bad_of_quiet
#print axioms op114_pa_cantorian_omega_bad
#print axioms op114_pa_cantorian_forbids_origin_two
#print axioms op114_pa_cantorian_forbids_origin_one
#print axioms op114_pa_cantorian_forbids_origin_four
#print axioms op114_pa_cantorian_forbids_second_trit
#print axioms op114_pa_cantorian_second_trit_not_one
#print axioms op114_pa_cantorian_forces_deeper_origin
#print axioms op114_pa_exists_digit_two_of_not_cantorian
#print axioms op114_pa_digit_two_of_origin_two
#print axioms op114_pa_digit_two_of_origin_one
#print axioms op114_pa_digit_two_of_origin_four
#print axioms op114_pa_digit_two_of_second_trit
#print axioms op114_pa_cantorian_forces_core_trit
#print axioms op114_pa_cantorian_no_gate_happy
#print axioms op114_pa_odometer_forces_lift
#print axioms op114_pa_cut_forces_origin_trit
#print axioms op114_pa_seeded_bad_of_quiet
#print axioms op114_pa_quiet_u_potential_bound
#print axioms op114_pa_quiet_u_terminal_bound
#print axioms op114_pa_quiet_u_terminal_bound_seed_one
#print axioms op114_pa_quiet_no22
#print axioms op114_pa_quiet_nine_power_bound
#print axioms op114_pa_quiet_nine_power_bound_suffix
#print axioms op114_pa_quiet_carry_lt_three
#print axioms op114_pa_quiet_u_charge_le_fifteen
#print axioms op114_pa_quiet_u_potential_bound_sharp
#print axioms op114_pa_quiet_ceiling
#print axioms op114_pa_quiet_ceiling_implies_u
#print axioms op114_pa_quiet_ceiling_implies_no22
#print axioms op114_pa_cantorian_two_ceilings
#print axioms op114_pa_past_packet_prefix
#print axioms op114_pa_quiet_past_packet_no22
#print axioms op114_pa_quiet_add_shift
#print axioms op114_pa_quiet_past_packet_quiet
#print axioms op114_pa_quiet_power_residue_of_origin_prefix
#print axioms op114_pa_quiet_future_packet
#print axioms op114_pa_cantorian_forces_worldtrace_row_five
#print axioms op114_pa_digit_zero_of_lt
#print axioms op114_pa_quiet_one
#print axioms op114_pa_quiet_eighty_five
#print axioms op114_pa_quiet_navigation_states_exist
#print axioms op114_pa_cantorian_one_and_four
#print axioms op114_pa_ceilings_hold_on_quiet_power_four
#print axioms op114_pa_forced_configuration_realized
#print axioms op114_pa_bad_language_strictly_larger
