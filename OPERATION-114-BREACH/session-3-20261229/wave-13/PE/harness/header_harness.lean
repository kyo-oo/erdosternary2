-- Operation 114, seat PE — HARNESS HEADER (Lean core only; NOT a deliverable).
-- The repository modules need Mathlib and cannot be built in this sandbox.  This header copies the
-- repository DEFINITIONS verbatim (under their namespaces) and postulates the ingredient THEOREMS as
-- axioms with their exact statements; the law body (body.lean) is then appended verbatim.  The harness
-- checks the composition proofs, not the ingredients.  Line numbers: operation-114/reports/PE.md.

-- ===== verbatim definitions =====
-- Ternary information coordinate of one exact natural energy.
namespace GSTCanonicalSevenAxisBridge
def digit3 (R p : Nat) : Nat := R / 3^p % 3                                     -- GSTCanonicalSevenAxisBridge.lean L22
end GSTCanonicalSevenAxisBridge

namespace GSTTowerFire
def c (n : Nat) : Nat := (4^(3^n) - 1) / 3^(n+1)                                -- GSTTowerFire.lean L50
end GSTTowerFire

namespace GSTWorldtraceMahler
/-- The canonical low Worldtrace head of a three-free core. -/
def worldtraceHead (u : Nat) : Nat :=                                            -- L31
  (GSTTowerFire.c 1 * u) % 9
/-- The pure-integer Worldtrace/Mahler witness. -/
def worldtraceWitness (u s : Nat) : Int :=                                       -- L35
  2 * (u : Int) * ((4 : Int)^(3^s) - 1)
    - (6 * (worldtraceHead u : Int) - 27) * (3 : Int)^s
end GSTWorldtraceMahler

def noTernaryTwo (n : Nat) : Bool :=                                             -- ErdosTernary2.lean L148
  if n = 0 then true
  else if n % 3 = 2 then false
  else noTernaryTwo (n / 3)
termination_by n
decreasing_by
  have hk : 0 < n := by omega
  exact Nat.div_lt_self hk (by decide : 1 < 3)

def gstDigitS (R p : Nat) : Nat := R / 3^p % 3                                   -- ErdosTernary2.lean L8993

/-- The Worldtrace tail of the dust power `4^(1+3m)`: `H m = (64^m - 1)/63`. -/
def op114_s5_wtTail (m : Nat) : Nat := (64 ^ m - 1) / 63                        -- S5WorldtraceTailLaw.lean L29

open GSTCanonicalSevenAxisBridge (digit3)

-- `Nat.choose` lives in Mathlib (not in core Lean): an opaque stand-in with its type only.
namespace Nat
axiom choose (n k : Nat) : Nat
end Nat

-- ===== ingredient theorems as stand-ins (exact statements) =====
namespace GSTTowerFire
axiom four_pow_three_pow_eq (n : Nat) : 4^(3^n) = 1 + 3^(n+1) * c n               -- L55
axiom c_mod9 (n : Nat) (hn : 1 ≤ n) : c n % 9 = 7                                -- L121
axiom c_mod81 (n : Nat) (hn : 3 ≤ n) : c n % 81 = 16                             -- L143
axiom prefaced_digit (A s n k : Nat) (hs : s < 3^(n+1)) :
    digit3 (3^(n+1) * A + s) (n+1+k) = digit3 A k                                -- L159
end GSTTowerFire

namespace GSTFourPowerDirectResidue
axiom digit3_eq_of_mod_next (R S p : Nat) (hmod : R % 3^(p+1) = S % 3^(p+1)) :
    digit3 R p = digit3 S p                                                      -- L77
end GSTFourPowerDirectResidue

namespace GSTWorldtraceArithmetic
axiom one_add_pow_three_term (x j : Nat) :
    ∃ R : Nat, (1+x)^j = 1 + j*x + Nat.choose j 2 * x * x + x*x*x*R              -- L88
axiom wt_rebase (m : Nat) : 4^(1+3*m) = 4 * 64^m                                 -- L156
axiom wt_row_eight_read (m : Nat) :
    digit3 (4^(1+3*m)) 8
      = digit3 (4 + 252*m + 15876*Nat.choose m 2 + 1000188*Nat.choose m 3
          + 63011844*Nat.choose m 4) 8                                           -- L249
axiom digit3_row_two_of_residue (x : Nat) (hx : 18 ≤ x % 27) : digit3 x 2 = 2    -- L782
axiom pair_residue_mod27 (T u j : Nat) (hj : 2 ≤ j) :
    (4^T * u * GSTTowerFire.c (j+1)) % 27 = (4^T * u * 16) % 27                 -- L792
axiom pair_read_fire_general (T u j : Nat) (hj : 4 ≤ j) (hT : 4^T < 3^(j+2))
    (hkill : 18 ≤ (4^T * u * 16) % 27) :
    digit3 (4^(T + 3^(j+1)*u)) (j+4) = 2                                          -- L810
end GSTWorldtraceArithmetic

namespace GSTWorldtraceMahler
axiom worldtraceWitness_factor (u s : Nat) :
    worldtraceWitness u s =
      (3 : Int)^(s+1) *
        (2 * (u : Int) * (GSTTowerFire.c s : Int)
          - 2 * (worldtraceHead u : Int) + 9)                                     -- L75
axiom worldtraceWitness_baseline (u s : Nat) :
    (3 : Int)^(s+1) ∣ worldtraceWitness u s                                       -- L89
end GSTWorldtraceMahler

namespace GSTClimbInfiniteFamily
axiom no22_of_digit_two (K p : Nat) (h : digit3 (4^K) p = 2) :
    noTernaryTwo (4^K) = false                                                    -- L356
end GSTClimbInfiniteFamily

namespace GSTTailFOneLane
axiom one_lane_three_free_decomposition (M : Nat) : 0 < M →
    ∃ s core : Nat, M = 3^s * core ∧ ¬ 3 ∣ core                                   -- L67
axiom one_lane_fire_of_mod3_two (s core : Nat) (h : core % 3 = 2) :
    digit3 (4^(3^s * core)) (s+1) = 2                                             -- L98
axiom one_lane_fire_of_tower_mod9_one (s core : Nat) (hs : 1 ≤ s)
    (h : core % 9 = 1) :
    digit3 (4^(3^s * core)) (s+2) = 2                                             -- L105
axiom one_lane_row2_fire (K : Nat) (h : K % 9 = 7) : digit3 (4^K) 2 = 2           -- L113
end GSTTailFOneLane

axiom op114_s5_wtTail_eq (m : Nat) : 64 ^ m = 1 + 63 * op114_s5_wtTail m          -- S5WorldtraceTailLaw L33
axiom op114_s5_digit3_eq_gstDigitS (R p : Nat) :
    GSTCanonicalSevenAxisBridge.digit3 R p = gstDigitS R p                        -- S5 L17
open GSTFourPowerDirectResidue (digit3_eq_of_mod_next)
open GSTClimbInfiniteFamily (no22_of_digit_two)

-- ===== body appended below =====
