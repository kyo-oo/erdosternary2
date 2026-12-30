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
/-! ## 0. Definitions -/

/-- Quietness of a power up to row `R`: no ternary digit two at any row `0..R`
(the row-bounded form of `GSTClimbInfiniteFamily.CantorianPower`, GSTClimbInfiniteFamily.lean L390). -/
def op114_pe_quietTo (K R : Nat) : Prop := ∀ r, r ≤ R → digit3 (4^K) r ≠ 2

/-! ## 1. The automatic part of the Worldtrace witness (no quietness hypothesis) -/

/-- The head of every core at every sheet `s ≥ 1` is the residue of the Worldtrace product `u * c s`
(`c s ≡ 7 = c 1 mod 9`, GSTTowerFire.lean L121). -/
theorem op114_pe_head_is_product_residue (u : Nat) (s : Nat) (hs : 1 ≤ s) :
    (u * GSTTowerFire.c s) % 9 = GSTWorldtraceMahler.worldtraceHead u := by
  unfold GSTWorldtraceMahler.worldtraceHead
  rw [Nat.mul_mod u (GSTTowerFire.c s) 9, GSTTowerFire.c_mod9 s hs,
    Nat.mul_mod (GSTTowerFire.c 1) u 9, GSTTowerFire.c_mod9 1 (by omega)]
  omega

/-- **THE ROW FORM OF THE WITNESS — the automatic part, separated.**  For every core `u` and every
sheet `s ≥ 1` the Worldtrace witness `W_s(u)` is the automatic factor `3^(s+3)` times the row
factor `2 * (x / 9) + 1`, where `x = u * c s` is the Worldtrace product.  Automatic: the charter's
`3^s`, the repository baseline `3^(s+1)` (worldtraceWitness_baseline) and in fact `3^(s+3)`.
New precision lives only in the row factor, which reads the ternary digits of `x` from row 2 upward. -/
theorem op114_pe_witness_row_form (u : Nat) (s : Nat) (hs : 1 ≤ s) :
    GSTWorldtraceMahler.worldtraceWitness u s =
      (3 : Int)^(s+3) * (2 * ((u * GSTTowerFire.c s / 9 : Nat) : Int) + 1) := by
  rw [GSTWorldtraceMahler.worldtraceWitness_factor]
  have hx : (u * GSTTowerFire.c s) % 9 = GSTWorldtraceMahler.worldtraceHead u :=
    op114_pe_head_is_product_residue u s hs
  have hdm := Nat.div_add_mod (u * GSTTowerFire.c s) 9
  have hnat : 2 * (u * GSTTowerFire.c s) + 9
      = 2 * GSTWorldtraceMahler.worldtraceHead u
        + 9 * (2 * (u * GSTTowerFire.c s / 9) + 1) := by
    rw [← hx]
    omega
  have hcast : ((2 * (u * GSTTowerFire.c s) + 9 : Nat) : Int)
      = ((2 * GSTWorldtraceMahler.worldtraceHead u
          + 9 * (2 * (u * GSTTowerFire.c s / 9) + 1) : Nat) : Int) := by rw [hnat]
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at hcast
  have hlin : 2 * (u : Int) * (GSTTowerFire.c s : Int)
      - 2 * (GSTWorldtraceMahler.worldtraceHead u : Int) + 9
      = 9 * (2 * ((u * GSTTowerFire.c s / 9 : Nat) : Int) + 1) := by
    rw [Int.mul_assoc 2 (u : Int) (GSTTowerFire.c s : Int)]
    omega
  have hpow : (3 : Int)^(s+3) = (3 : Int)^(s+1) * 9 := by
    rw [show s + 3 = s + 1 + 2 from by omega, Int.pow_add]
    rw [show (3 : Int) ^ 2 = 9 from by decide]
  rw [hpow, Int.mul_assoc ((3 : Int)^(s+1)) 9 _]
  exact congrArg (fun z => (3 : Int)^(s+1) * z) hlin

/-- **THE AUTOMATIC PART.**  `3^(s+3)` divides the witness of every core at every sheet `s ≥ 1`.
No quietness hypothesis enters. -/
theorem op114_pe_witness_automatic (u : Nat) (s : Nat) (hs : 1 ≤ s) :
    (3 : Int)^(s+3) ∣ GSTWorldtraceMahler.worldtraceWitness u s :=
  ⟨2 * ((u * GSTTowerFire.c s / 9 : Nat) : Int) + 1, op114_pe_witness_row_form u s hs⟩

/-- The automatic factor splits into the repository baseline `3^(s+1)` and a further `9`. -/
theorem op114_pe_automatic_split (u : Nat) (s : Nat) (_hs : 1 ≤ s) :
    (3 : Int)^(s+3) = (3 : Int)^(s+1) * 9 ∧
    (3 : Int)^(s+1) ∣ GSTWorldtraceMahler.worldtraceWitness u s := by
  refine ⟨?_, GSTWorldtraceMahler.worldtraceWitness_baseline u s⟩
  rw [show s + 3 = s + 1 + 2 from by omega, Int.pow_add]
  rw [show (3 : Int) ^ 2 = 9 from by decide]

/-- **The automatic floor is sharp:** for `u = 2`, `s = 2` the witness carries `3^(s+3)` and no more
(closed numerals: `W_2(2) = 1048545 = 3^5 * 43`). -/
theorem op114_pe_automatic_floor_sharp :
    (3 : Int)^(2+3) ∣ GSTWorldtraceMahler.worldtraceWitness 2 2 ∧
    ¬ (3 : Int)^(2+4) ∣ GSTWorldtraceMahler.worldtraceWitness 2 2 := by
  refine ⟨op114_pe_witness_automatic 2 2 (by omega), ?_⟩
  intro h
  have hmod := Int.emod_eq_zero_of_dvd h
  exact absurd hmod (by
    show GSTWorldtraceMahler.worldtraceWitness 2 2 % (3 : Int) ^ (2 + 4) ≠ 0
    decide)

/-! ## 2. The new precision: the row factor reads digits -/

/-- `3` divides `2y + 1` exactly when the first ternary digit of `y` is one. -/
theorem op114_pe_three_dvd_two_add_one (y : Nat) : (3 ∣ 2 * y + 1) ↔ y % 3 = 1 := by
  have h : (2 * y + 1) % 3 = (2 * (y % 3) + 1) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod]
    omega
  have hlt : y % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [Nat.dvd_iff_mod_eq_zero, h]
  omega

/-- Dividing by three shifts every ternary digit down one row. -/
theorem op114_pe_digit_div_three (y i : Nat) : digit3 (y / 3) i = digit3 y (i + 1) := by
  unfold digit3
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (3 ^ i) 3]

/-- **THE PRECISION OF THE ROW FACTOR.**  `3^n` divides `2y + 1` exactly when the first `n`
ternary digits of `y` are ones. -/
theorem op114_pe_row_factor_precision (n : Nat) : ∀ y : Nat,
    ((3:Nat)^n ∣ 2 * y + 1) ↔ ∀ i, i < n → digit3 y i = 1 := by
  induction n with
  | zero =>
      intro y
      constructor
      · intro _ i hi
        exact absurd hi (by omega)
      · intro _
        rw [Nat.pow_zero]
        exact Nat.one_dvd _
  | succ n ih =>
      intro y
      have hdm := Nat.div_add_mod y 3
      have hfac : y % 3 = 1 → 2 * y + 1 = 3 * (2 * (y / 3) + 1) := by
        intro hy
        omega
      have hkey : ((3:Nat)^(n+1) ∣ 2 * y + 1) ↔ (y % 3 = 1 ∧ (3:Nat)^n ∣ 2 * (y / 3) + 1) := by
        constructor
        · intro h
          obtain ⟨q, hq⟩ := h
          rw [Nat.pow_succ] at hq
          have h3 : (3:Nat) ∣ 2 * y + 1 :=
            ⟨3 ^ n * q, by
              rw [hq]
              simp only [Nat.mul_comm, Nat.mul_left_comm]⟩
          have hy : y % 3 = 1 := (op114_pe_three_dvd_two_add_one y).mp h3
          refine ⟨hy, ?_⟩
          refine ⟨q, ?_⟩
          have heq : 3 * (2 * (y / 3) + 1) = 3 * (3 ^ n * q) := by
            rw [← hfac hy, hq]
            simp only [Nat.mul_comm, Nat.mul_left_comm]
          exact Nat.mul_left_cancel (by decide : 0 < 3) heq
        · intro h
          obtain ⟨hy, q, hq⟩ := h
          refine ⟨q, ?_⟩
          rw [Nat.pow_succ, hfac hy, hq]
          simp only [Nat.mul_comm, Nat.mul_left_comm]
      rw [hkey, ih (y / 3)]
      constructor
      · intro h i hi
        obtain ⟨h0, h⟩ := h
        rcases Nat.lt_or_ge i 1 with h1 | h1
        · rw [show i = 0 from by omega]
          unfold digit3
          rw [Nat.pow_zero, Nat.div_one]
          exact h0
        · rw [show digit3 y i = digit3 (y / 3) (i - 1) from by
            rw [op114_pe_digit_div_three]; congr 1; omega]
          exact h (i - 1) (by omega)
      · intro h
        refine ⟨?_, ?_⟩
        · have h0 : digit3 y 0 = 1 := h 0 (by omega)
          unfold digit3 at h0
          rw [Nat.pow_zero, Nat.div_one] at h0
          exact h0
        · intro i hi
          rw [op114_pe_digit_div_three y i]
          exact h (i + 1) (by omega)

/-- The row factor of the Worldtrace product `x`: its precision is the run of ones from row 2. -/
theorem op114_pe_row_factor_precision_from_two (x n : Nat) :
    ((3:Nat)^n ∣ 2 * (x / 9) + 1) ↔ ∀ i, i < n → digit3 x (i + 2) = 1 := by
  have h := op114_pe_row_factor_precision n (x / 9)
  have h9 : x / 9 = x / 3 / 3 := by rw [Nat.div_div_eq_div_mul]
  have hd : ∀ i, digit3 (x / 9) i = digit3 x (i + 2) := by
    intro i
    rw [h9, op114_pe_digit_div_three, op114_pe_digit_div_three]
  simp only [hd] at h
  exact h

/-- Moving a factor across a product of two powers of three. -/
theorem op114_pe_mul_factor (k q n : Nat) :
    ((3:Nat)^k * (3:Nat)^n) * q = (3:Nat)^k * (q * (3:Nat)^n) := by
  rw [Nat.mul_assoc ((3:Nat)^k) ((3:Nat)^n) q, Nat.mul_comm ((3:Nat)^n) q]

/-- Cancellation of the automatic factor in the naturals. -/
theorem op114_pe_dvd_cancel_pow (F n k : Nat) :
    ((3:Nat)^(k+n) ∣ (3:Nat)^k * F) ↔ ((3:Nat)^n ∣ F) := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h
    rw [Nat.pow_add] at hq
    refine ⟨q, ?_⟩
    apply Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 3))
    rw [hq, op114_pe_mul_factor, Nat.mul_comm ((3:Nat)^n) q]
  · intro h
    obtain ⟨q, hq⟩ := h
    refine ⟨q, ?_⟩
    rw [Nat.pow_add, hq, op114_pe_mul_factor, Nat.mul_comm ((3:Nat)^n) q]

/-- **THE NEW PRECISION OF THE WITNESS IS A NATURAL DIVISIBILITY.**  Beyond the automatic
`3^(s+3)`, the witness of the core `v` carries exactly the powers of the row factor
`2 * (v * c s / 9) + 1`. -/
theorem op114_pe_witness_precision_nat (v : Nat) (s n : Nat) (hs : 1 ≤ s) :
    ((3 : Int)^(s+3+n) ∣ GSTWorldtraceMahler.worldtraceWitness v s)
      ↔ ((3:Nat)^n ∣ 2 * (v * GSTTowerFire.c s / 9) + 1) := by
  rw [op114_pe_witness_row_form v s hs]
  have heq : (3 : Int)^(s+3) * (2 * ((v * GSTTowerFire.c s / 9 : Nat) : Int) + 1)
      = (((3:Nat)^(s+3) * (2 * (v * GSTTowerFire.c s / 9) + 1) : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int, Int.natCast_pow]
  have hpow : (3 : Int)^(s+3+n) = (((3:Nat)^(s+3+n) : Nat) : Int) := rfl
  rw [heq, hpow, Int.natCast_dvd_natCast]
  exact op114_pe_dvd_cancel_pow _ n (s + 3)

/-- **THE NEW PRECISION IS THE RUN OF ONES IN THE WORLDTRACE PRODUCT.**  For every core `v`
and sheet `s ≥ 1`: the witness carries `3^(s+3+n)` exactly when the ternary digits
`2, 3, …, n+1` of the Worldtrace product `v * c s` are all ones. -/
theorem op114_pe_witness_precision (v : Nat) (s n : Nat) (hs : 1 ≤ s) :
    ((3 : Int)^(s+3+n) ∣ GSTWorldtraceMahler.worldtraceWitness v s)
      ↔ ∀ i, i < n → digit3 (v * GSTTowerFire.c s) (i + 2) = 1 := by
  rw [op114_pe_witness_precision_nat v s n hs]
  exact op114_pe_row_factor_precision_from_two _ n

/-! ## 3. The prefaced tower read: rows of the power are rows of the product -/

/-- Multiplicative gluing lemmas (core arithmetic). -/
theorem op114_pe_sq (X c : Nat) : (X * c) * (X * c) = X * (X * (c * c)) := by
  simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem op114_pe_cube (X c : Nat) : (X * c) * (X * c) * (X * c) = X * (X * (X * (c * c * c))) := by
  simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem op114_pe_mul_sq (p X c : Nat) : p * ((X * c) * (X * c)) = X * (X * (p * (c * c))) := by
  simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem op114_pe_mul_cube (p X c r : Nat) :
    p * ((X * c) * (X * c) * (X * c) * r) = X * (X * (X * (p * (c * c * c * r)))) := by
  simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem op114_pe_mul_lin (A u X c : Nat) : A * (u * (X * c)) = X * (A * u * c) := by
  simp only [Nat.mul_comm, Nat.mul_left_comm]

/-- Regrouping the three storeys of the exact top split under one prefaced factor. -/
theorem op114_pe_regroup (X P Q S A : Nat) :
    X * P + X * (X * Q) + X * (X * (X * S)) + A = X * (P + X * (Q + X * S)) + A := by
  rw [Nat.mul_add X P (X * (Q + X * S)), ← Nat.mul_assoc X X (Q + X * S),
    Nat.mul_add (X * X) Q (X * S), Nat.mul_assoc X X Q, Nat.mul_assoc X X (X * S)]
  omega

/-- **THE PREFACED TOWER READ.**  For `k ≤ s` and a trunk `T` with `4^T < 3^(s+1)`, row
`s+1+k` of `4^(T + 3^s * u)` is row `k` of the Worldtrace product `4^T * u * c s`: the rows
`s+1 .. 2s+1` of the power are the rows `0 .. s` of the product (one storey of the exact
top split; `pair_read_formula` is `k = 2`, `tower_digit_read` is `T = 0`). -/
theorem op114_pe_prefaced_tower_read (T u s k : Nat) (hk : k ≤ s) (hT : 4^T < 3^(s+1)) :
    digit3 (4^(T + 3^s * u)) (s+1+k) = digit3 (4^T * u * GSTTowerFire.c s) k := by
  obtain ⟨R, hR⟩ := GSTWorldtraceArithmetic.one_add_pow_three_term (3^(s+1) * GSTTowerFire.c s) u
  have htow : 4^(3^s) = 1 + 3^(s+1) * GSTTowerFire.c s := GSTTowerFire.four_pow_three_pow_eq s
  have hB : 4^T * (Nat.choose u 2 * (3^(s+1) * GSTTowerFire.c s) * (3^(s+1) * GSTTowerFire.c s))
      = 3^(s+1) * (3^(s+1) * (4^T * (Nat.choose u 2 * (GSTTowerFire.c s * GSTTowerFire.c s)))) := by
    rw [Nat.mul_assoc (Nat.choose u 2) (3^(s+1) * GSTTowerFire.c s) (3^(s+1) * GSTTowerFire.c s),
      ← Nat.mul_assoc (4^T) (Nat.choose u 2)
        ((3^(s+1) * GSTTowerFire.c s) * (3^(s+1) * GSTTowerFire.c s)),
      op114_pe_mul_sq (4^T * Nat.choose u 2) (3^(s+1)) (GSTTowerFire.c s)]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hC : 4^T * ((3^(s+1) * GSTTowerFire.c s) * (3^(s+1) * GSTTowerFire.c s)
            * (3^(s+1) * GSTTowerFire.c s) * R)
      = 3^(s+1) * (3^(s+1) * (3^(s+1) * (4^T * (GSTTowerFire.c s * GSTTowerFire.c s
            * GSTTowerFire.c s * R)))) := by
    rw [op114_pe_mul_cube (4^T) (3^(s+1)) (GSTTowerFire.c s) R]
  -- the exact top split: trunk, linear storey, quadratic storey, cubic remainder
  have key : 4^(T + 3^s * u)
      = 3^(s+1) * (4^T * u * GSTTowerFire.c s)
        + 3^(s+1) * (3^(s+1) * (4^T * (Nat.choose u 2 * (GSTTowerFire.c s * GSTTowerFire.c s))))
        + 3^(s+1) * (3^(s+1) * (3^(s+1) * (4^T * (GSTTowerFire.c s * GSTTowerFire.c s
              * GSTTowerFire.c s * R))))
        + 4^T := by
    rw [Nat.pow_add, Nat.pow_mul, htow, hR]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    rw [op114_pe_mul_lin (4^T) u (3^(s+1)) (GSTTowerFire.c s), hB, hC]
    omega
  rw [key, op114_pe_regroup, GSTTowerFire.prefaced_digit _ (4^T) s k hT]
  refine digit3_eq_of_mod_next _ _ k ?_
  have hsplit : (3:Nat)^(s+1) = (3:Nat)^(k+1) * (3:Nat)^(s-k) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  -- the quadratic and cubic storeys vanish modulo `3^(k+1)` (they carry `3^(s+1)`, `k + 1 ≤ s + 1`)
  have hmul : (3:Nat)^(s+1) * ((4^T * (Nat.choose u 2 * (GSTTowerFire.c s * GSTTowerFire.c s)))
        + 3^(s+1) * (4^T * (GSTTowerFire.c s * GSTTowerFire.c s * GSTTowerFire.c s * R)))
      = (3:Nat)^(k+1) * ((3:Nat)^(s-k) * ((4^T * (Nat.choose u 2 * (GSTTowerFire.c s * GSTTowerFire.c s)))
        + 3^(s+1) * (4^T * (GSTTowerFire.c s * GSTTowerFire.c s * GSTTowerFire.c s * R)))) := by
    rw [hsplit, Nat.mul_assoc]
  rw [hmul, Nat.add_mul_mod_self_left]

/-! ## 4. THE WORLDTRACE WITNESS LAW: quietness ties to the exact new precision -/

/-- **THE WORLDTRACE WITNESS LAW.**  Let `K = T + 3^s * u` with `s ≥ 1` and a trunk `T` with
`4^T < 3^(s+1)`, and let `v = 4^T * u` be its trunk-branch core.  For every `n ≤ s - 1`:
the witness `W_s(v)` carries the automatic factor `3^(s+3)` and `n` further powers of three
(`3^(s+3+n)`) exactly when the rows `s+3, …, s+2+n` of `4^K` all read digit one.  Automatic part:
`n = 0` (op114_pe_witness_automatic).  New part: `n ≥ 1`, decided row by row. -/
theorem op114_pe_worldtrace_witness_law (T u s n : Nat) (hs : 1 ≤ s) (hn : n + 1 ≤ s)
    (hT : 4^T < 3^(s+1)) :
    ((3 : Int)^(s+3+n) ∣ GSTWorldtraceMahler.worldtraceWitness (4^T * u) s)
      ↔ ∀ i, i < n → digit3 (4^(T + 3^s * u)) (s + 3 + i) = 1 := by
  rw [op114_pe_witness_precision (4^T * u) s n hs]
  constructor
  · intro h i hi
    rw [show s + 3 + i = s + 1 + (i + 2) from by omega,
      op114_pe_prefaced_tower_read T u s (i + 2) (by omega) hT]
    exact h i hi
  · intro h i hi
    rw [← op114_pe_prefaced_tower_read T u s (i + 2) (by omega) hT,
      show s + 1 + (i + 2) = s + 3 + i from by omega]
    exact h i hi

/-- **THE WITNESS ROW DICHOTOMY.**  Under quietness of `4^K` at the first witness row `s+3`, the
new precision of `W_s(v)` is decided by that single row: digit one gives exactly one further
power of three (`3^(s+4)` divides the witness), digit zero gives none. -/
theorem op114_pe_witness_row_dichotomy (T u s : Nat) (hs : 2 ≤ s) (hT : 4^T < 3^(s+1))
    (hq : digit3 (4^(T + 3^s * u)) (s + 3) ≠ 2) :
    (digit3 (4^(T + 3^s * u)) (s + 3) = 1
        ∧ (3 : Int)^(s+4) ∣ GSTWorldtraceMahler.worldtraceWitness (4^T * u) s)
      ∨ (digit3 (4^(T + 3^s * u)) (s + 3) = 0
        ∧ ¬ (3 : Int)^(s+4) ∣ GSTWorldtraceMahler.worldtraceWitness (4^T * u) s) := by
  have hlt : digit3 (4^(T + 3^s * u)) (s + 3) < 3 := by
    unfold digit3
    exact Nat.mod_lt _ (by decide)
  have hlaw := op114_pe_worldtrace_witness_law T u s 1 (by omega) (by omega) hT
  have hrow : ∀ i, i < 1 → digit3 (4^(T + 3^s * u)) (s + 3 + i) = 1 →
      digit3 (4^(T + 3^s * u)) (s + 3) = 1 := by
    intro i hi h
    rw [show s + 3 + i = s + 3 from by omega] at h
    exact h
  have hrow' : digit3 (4^(T + 3^s * u)) (s + 3) = 1 →
      ∀ i, i < 1 → digit3 (4^(T + 3^s * u)) (s + 3 + i) = 1 := by
    intro h i hi
    rw [show s + 3 + i = s + 3 from by omega]
    exact h
  rcases Nat.lt_or_ge (digit3 (4^(T + 3^s * u)) (s + 3)) 1 with h0 | h1
  · right
    refine ⟨by omega, ?_⟩
    intro hc
    have h := hrow 0 (by omega) ((hlaw.mp hc) 0 (by omega))
    omega
  · left
    have h1' : digit3 (4^(T + 3^s * u)) (s + 3) = 1 := by omega
    exact ⟨h1', hlaw.mpr (hrow' h1')⟩

/-- **QUIETNESS UP TO ROW R AND THE EXACT NEW PRECISION.**  With `K = T + 3^s * u` quiet up to
row `s + 4 + n` (and `n + 2 ≤ s`): the witness `W_s(v)` carries exactly `n + 1` new powers of
three beyond the automatic `3^(s+3)` — `3^(s+4+n)` divides it and `3^(s+5+n)` does not — exactly
when the rows `s+3, …, s+3+n` of `4^K` all read digit one and row `s+4+n` reads digit zero
(the window condition is `n + 3 ≤ s`). -/
theorem op114_pe_quiet_precision_exact (T u s n : Nat) (hs : 1 ≤ s) (hT : 4^T < 3^(s+1))
    (hq : op114_pe_quietTo (T + 3^s * u) (s + 3 + n + 1)) (hn : n + 3 ≤ s) :
    ((3 : Int)^(s+3+n+1) ∣ GSTWorldtraceMahler.worldtraceWitness (4^T * u) s
        ∧ ¬ (3 : Int)^(s+3+n+2) ∣ GSTWorldtraceMahler.worldtraceWitness (4^T * u) s)
      ↔ ((∀ i, i ≤ n → digit3 (4^(T + 3^s * u)) (s + 3 + i) = 1)
          ∧ digit3 (4^(T + 3^s * u)) (s + 3 + n + 1) = 0) := by
  have hlaw1 := op114_pe_worldtrace_witness_law T u s (n + 1) hs (by omega) hT
  have hlaw2 := op114_pe_worldtrace_witness_law T u s (n + 2) hs (by omega) hT
  have hlt : digit3 (4^(T + 3^s * u)) (s + 3 + n + 1) < 3 := by
    unfold digit3
    exact Nat.mod_lt _ (by decide)
  have hq' := hq (s + 3 + n + 1) (by omega)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => hlaw1.mp h1 i (by omega), ?_⟩
    have hnot1 : digit3 (4^(T + 3^s * u)) (s + 3 + n + 1) ≠ 1 := by
      intro hc
      apply h2
      apply hlaw2.mpr
      intro i hi
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · exact hlaw1.mp h1 i (by omega)
      · rw [show s + 3 + i = s + 3 + n + 1 from by omega]
        exact hc
    omega
  · rintro ⟨h1, h0⟩
    refine ⟨hlaw1.mpr (fun i hi => h1 i (by omega)), ?_⟩
    intro hc
    have h := hlaw2.mp hc (n + 1) (by omega)
    rw [show s + 3 + (n + 1) = s + 3 + n + 1 from by omega] at h
    omega

/-! ## 5. Witness rows: the kill zone, the repository fire laws, multiple witnesses -/

/-- Row two of a number is a digit two exactly when its residue mod 27 lands in the kill zone
(`digit3_row_two_of_residue`, read through a residue proxy). -/
theorem op114_pe_row_two_quiet_iff (x r : Nat) (h : x % 27 = r % 27) :
    digit3 x 2 ≠ 2 ↔ r % 27 < 18 := by
  have hlt : r % 27 < 27 := Nat.mod_lt _ (by decide)
  unfold digit3
  constructor
  · intro hne
    rcases Nat.lt_or_ge (r % 27) 18 with hlt18 | hge
    · exact hlt18
    · exact absurd (by omega : x / 9 % 3 = 2) hne
  · intro hlt18 h2
    omega

/-- Rows two and three of a number are both digits two when its residue mod 81 (read through a
residue proxy) is at least 72. -/
theorem op114_pe_rows_two_three_of_residue (x r : Nat) (h : x % 81 = r % 81) (hge : 72 ≤ r % 81) :
    digit3 x 2 = 2 ∧ digit3 x 3 = 2 := by
  have hlt : r % 81 < 81 := Nat.mod_lt _ (by decide)
  unfold digit3
  constructor <;> omega

/-- The Worldtrace product's residue mod 27 is the trunk-branch residue
(`pair_residue_mod27`, GSTWorldtraceArithmetic.lean L792, at `j = s - 1`). -/
theorem op114_pe_product_residue_mod27 (T u s : Nat) (hs : 3 ≤ s) :
    (4^T * u * GSTTowerFire.c s) % 27 = (4^T * u * 16) % 27 := by
  have h := GSTWorldtraceArithmetic.pair_residue_mod27 T u (s - 1) (by omega)
  rw [show s - 1 + 1 = s from by omega] at h
  exact h

/-- **THE WITNESS ROW KILLS.**  If the trunk-branch residue lands in the kill zone, row `s+3`
of the power is a digit two (`digit3_row_two_of_residue`) — and the witness `W_s(v)` has no
precision beyond the automatic part. -/
theorem op114_pe_witness_row_kill (T u s : Nat) (hs : 3 ≤ s) (hT : 4^T < 3^(s+1))
    (hkill : 18 ≤ (4^T * u * 16) % 27) :
    digit3 (4^(T + 3^s * u)) (s + 3) = 2 ∧
    ¬ (3 : Int)^(s+4) ∣ GSTWorldtraceMahler.worldtraceWitness (4^T * u) s := by
  have hr : 18 ≤ (4^T * u * GSTTowerFire.c s) % 27 := by
    rw [op114_pe_product_residue_mod27 T u s hs]
    exact hkill
  have hd : digit3 (4^(T + 3^s * u)) (s + 3) = 2 := by
    rw [show s + 3 = s + 1 + 2 from by omega, op114_pe_prefaced_tower_read T u s 2 (by omega) hT]
    exact GSTWorldtraceArithmetic.digit3_row_two_of_residue _ hr
  refine ⟨hd, ?_⟩
  intro hc
  have h := (op114_pe_worldtrace_witness_law T u s 1 (by omega) (by omega) hT).mp hc 0 (by omega)
  rw [show s + 3 + 0 = s + 3 from by omega] at h
  omega

/-- **THE WITNESS ROW IS QUIET EXACTLY OUTSIDE THE KILL ZONE.** -/
theorem op114_pe_witness_row_quiet_iff (T u s : Nat) (hs : 3 ≤ s) (hT : 4^T < 3^(s+1)) :
    digit3 (4^(T + 3^s * u)) (s + 3) ≠ 2 ↔ (4^T * u * 16) % 27 < 18 := by
  rw [show s + 3 = s + 1 + 2 from by omega, op114_pe_prefaced_tower_read T u s 2 (by omega) hT]
  exact op114_pe_row_two_quiet_iff _ _ (op114_pe_product_residue_mod27 T u s hs)

/-- The kill through the repository's kill chain (no22_of_digit_two). -/
theorem op114_pe_witness_row_kills (T u s : Nat) (hs : 3 ≤ s) (hT : 4^T < 3^(s+1))
    (hkill : 18 ≤ (4^T * u * 16) % 27) :
    noTernaryTwo (4^(T + 3^s * u)) = false :=
  GSTClimbInfiniteFamily.no22_of_digit_two _ _ (op114_pe_witness_row_kill T u s hs hT hkill).1

/-- **THE REPOSITORY FIRE AND THE WITNESS READ AGREE.**  `pair_read_fire_general` at `j = s - 1 ≥ 4`
and the prefaced tower read name the same digit of the same row `s+3`. -/
theorem op114_pe_pair_read_agrees (T u s : Nat) (hs : 5 ≤ s) (hT : 4^T < 3^(s+1)) :
    digit3 (4^(T + 3^s * u)) (s + 3) = digit3 (4^T * u * GSTTowerFire.c s) 2 ∧
    (18 ≤ (4^T * u * 16) % 27 → digit3 (4^(T + 3^s * u)) (s + 3) = 2) := by
  refine ⟨?_, ?_⟩
  · rw [show s + 3 = s + 1 + 2 from by omega]
    exact op114_pe_prefaced_tower_read T u s 2 (by omega) hT
  · intro hkill
    have h := GSTWorldtraceArithmetic.pair_read_fire_general T u (s - 1) (by omega)
      (by rw [show s - 1 + 2 = s + 1 from by omega]; exact hT) hkill
    rw [show s - 1 + 1 = s from by omega, show s - 1 + 4 = s + 3 from by omega] at h
    exact h

/-- **TWO DIFFERENT WITNESS ROWS FORCE THE SAME DIGIT TWO.**  If the trunk-branch residue
modulo 81 is at least 72, rows `s+3` and `s+4` of the power are both digits two (the kill
zone of `digit3_row_two_of_residue` at precision four). -/
theorem op114_pe_double_witness_row (T u s : Nat) (hs : 3 ≤ s) (hT : 4^T < 3^(s+1))
    (h : 72 ≤ (4^T * u * 16) % 81) :
    digit3 (4^(T + 3^s * u)) (s + 3) = 2 ∧ digit3 (4^(T + 3^s * u)) (s + 4) = 2 := by
  have h81 : (4^T * u * GSTTowerFire.c s) % 81 = (4^T * u * 16) % 81 := by
    rw [Nat.mul_mod (4^T * u) (GSTTowerFire.c s) 81, GSTTowerFire.c_mod81 s hs,
      Nat.mul_mod (4^T * u) 16 81]
  obtain ⟨h2, h3⟩ := op114_pe_rows_two_three_of_residue (4^T * u * GSTTowerFire.c s) (4^T * u * 16) h81 h
  constructor
  · rw [show s + 3 = s + 1 + 2 from by omega, op114_pe_prefaced_tower_read T u s 2 (by omega) hT]
    exact h2
  · rw [show s + 4 = s + 1 + 3 from by omega, op114_pe_prefaced_tower_read T u s 3 (by omega) hT]
    exact h3

/-- **MULTIPLE SIMULTANEOUS WORLDTRACE WITNESSES.**  One exponent read on two sheets `s1 ≠ s2`
with both trunk-branch residues in the kill zone has a digit two at two different rows. -/
theorem op114_pe_two_sheets_two_witness_rows (T1 u1 s1 T2 u2 s2 : Nat) (hs1 : 3 ≤ s1) (hs2 : 3 ≤ s2)
    (hne : s1 ≠ s2) (hT1 : 4^T1 < 3^(s1+1)) (hT2 : 4^T2 < 3^(s2+1))
    (h1 : 18 ≤ (4^T1 * u1 * 16) % 27) (h2 : 18 ≤ (4^T2 * u2 * 16) % 27)
    (hK : T1 + 3^s1 * u1 = T2 + 3^s2 * u2) :
    digit3 (4^(T1 + 3^s1 * u1)) (s1 + 3) = 2 ∧
    digit3 (4^(T1 + 3^s1 * u1)) (s2 + 3) = 2 ∧ s1 + 3 ≠ s2 + 3 := by
  obtain ⟨hd1, _⟩ := op114_pe_witness_row_kill T1 u1 s1 hs1 hT1 h1
  obtain ⟨hd2, _⟩ := op114_pe_witness_row_kill T2 u2 s2 hs2 hT2 h2
  rw [← hK] at hd2
  exact ⟨hd1, hd2, by omega⟩

/-! ## 6. Quietness corollaries through the repository's own fire laws -/

/-- **QUIETNESS AT ROW TWO** (`digit3_row_two_of_residue`): a power quiet up to row two has its
residue below the kill zone. -/
theorem op114_pe_quiet_row_two (K : Nat) (hq : op114_pe_quietTo K 2) : (4^K) % 27 < 18 := by
  rcases Nat.lt_or_ge ((4^K) % 27) 18 with h | h
  · exact h
  · exact absurd (GSTWorldtraceArithmetic.digit3_row_two_of_residue (4^K) h) (hq 2 (by omega))

/-- **QUIETNESS AT ROW EIGHT READS THE QUARTIC BLADE** (`wt_row_eight_read`). -/
theorem op114_pe_quiet_row_eight (m : Nat) (hq : op114_pe_quietTo (1 + 3*m) 8) :
    digit3 (4 + 252*m + 15876*Nat.choose m 2 + 1000188*Nat.choose m 3
      + 63011844*Nat.choose m 4) 8 ≠ 2 := by
  rw [← GSTWorldtraceArithmetic.wt_row_eight_read m]
  exact hq 8 (by omega)

/-- **QUIETNESS FORCES THE DUST FAMILY** — the family clause of the one-lane case map
(GSTTailFOneLane.lean L129), obtained from its three fire laws alone. -/
theorem op114_pe_quiet_dust_family (s core : Nat) (hcore : ¬ 3 ∣ core)
    (hq : op114_pe_quietTo (3^s * core) (max (s + 2) 2)) :
    core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7) := by
  have h3 : core % 3 = 1 := by
    have hlt : core % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases Nat.lt_or_ge (core % 3) 1 with h | h
    · exact absurd ((Nat.dvd_iff_mod_eq_zero).mpr (show core % 3 = 0 from by omega)) hcore
    · rcases Nat.lt_or_ge (core % 3) 2 with h2 | h2
      · omega
      · exact absurd (GSTTailFOneLane.one_lane_fire_of_mod3_two s core (by omega))
          (hq (s + 1) (by omega))
  have h9 : core % 9 = 1 ∨ core % 9 = 4 ∨ core % 9 = 7 := by
    have hlt : core % 9 < 9 := Nat.mod_lt _ (by decide)
    omega
  rcases h9 with h | h | h
  · rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · exact Or.inr (Or.inl ⟨hs0, h⟩)
    · exact absurd (GSTTailFOneLane.one_lane_fire_of_tower_mod9_one s core hs0 h) (hq (s + 2) (by omega))
  · exact Or.inl h
  · rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · have hf : digit3 (4^(3^s * core)) 2 = 2 :=
        GSTTailFOneLane.one_lane_row2_fire (3^s * core) (by rw [hs0, Nat.pow_zero, Nat.one_mul]; exact h)
      exact absurd hf (hq 2 (by omega))
    · exact Or.inr (Or.inr ⟨hs0, h⟩)

/-- Every positive exponent that is quiet up to row `max (s + 2) 2` on its own sheet `s` carries
the dust certificate of the one-lane case map. -/
theorem op114_pe_quiet_exponent_family (K : Nat) (hK : 0 < K)
    (hq : ∀ s core, K = 3^s * core → ¬ 3 ∣ core → op114_pe_quietTo K (max (s + 2) 2)) :
    ∃ s core, K = 3^s * core ∧ ¬ 3 ∣ core ∧
      (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) := by
  obtain ⟨s, core, hKsc, hcore⟩ := GSTTailFOneLane.one_lane_three_free_decomposition K hK
  exact ⟨s, core, hKsc, hcore,
    op114_pe_quiet_dust_family s core hcore (by rw [← hKsc]; exact hq s core hKsc hcore)⟩

/-! ## 7. The dust chart: an unlimited window -/

theorem op114_pe_c_one : GSTTowerFire.c 1 = 7 := by decide

/-- **THE DUST CHART IS A PREFACED WORLDTRACE PRODUCT.**  By `wt_rebase` and the exact tail
`64^m = 1 + 63 * H m` (S5WorldtraceTailLaw), `4^(1+3m) = 4 * 64^m = 4 + 252 * H m` with
`H m = (64^m - 1)/63`, and `252 * H m = 9 * (4 * H m * c 1)`.
So every row `2 + k` of the dust power is row `k` of the Worldtrace product `4 * H m * c 1` —
the read is exact at every row (no window). -/
theorem op114_pe_dust_rows_exact (m k : Nat) :
    digit3 (4^(1 + 3*m)) (2 + k) = digit3 (4 * op114_s5_wtTail m * GSTTowerFire.c 1) k := by
  have hchart : 4^(1 + 3*m) = 3^(1+1) * (4 * op114_s5_wtTail m * GSTTowerFire.c 1) + 4 := by
    -- `wt_rebase` and the exact tail `64^m = 1 + 63 * H m` give the dust chart `4 + 252 * H m`
    rw [GSTWorldtraceArithmetic.wt_rebase m, op114_s5_wtTail_eq m, op114_pe_c_one,
      Nat.mul_assoc 4 (op114_s5_wtTail m) 7,
      Nat.mul_comm (op114_s5_wtTail m) 7, ← Nat.mul_assoc 4 7 (op114_s5_wtTail m),
      show (4:Nat) * 7 = 28 from rfl, ← Nat.mul_assoc (3^(1+1)) 28 (op114_s5_wtTail m),
      show (3:Nat)^(1+1) = 9 from rfl, show (9:Nat) * 28 = 252 from rfl]
    omega
  rw [show 2 + k = 1 + 1 + k from by omega, hchart]
  exact GSTTowerFire.prefaced_digit _ 4 1 k (by decide)

/-- **THE DUST WITNESS LAW (unlimited window).**  For the dust exponent `1 + 3m` the core
`4 * H m` at sheet one has: `3^(4+n)` divides its witness exactly when rows `4, …, 3+n` of the
power all read digit one — at every depth `n`. -/
theorem op114_pe_dust_witness_law (m n : Nat) :
    ((3 : Int)^(4+n) ∣ GSTWorldtraceMahler.worldtraceWitness (4 * op114_s5_wtTail m) 1)
      ↔ ∀ i, i < n → digit3 (4^(1 + 3*m)) (4 + i) = 1 := by
  rw [show 4 + n = 1 + 3 + n from by omega, op114_pe_witness_precision _ 1 n (by omega)]
  constructor
  · intro h i hi
    rw [show 4 + i = 2 + (i + 2) from by omega, op114_pe_dust_rows_exact m (i + 2)]
    exact h i hi
  · intro h i hi
    rw [← op114_pe_dust_rows_exact m (i + 2), show 2 + (i + 2) = 4 + i from by omega]
    exact h i hi

/-! ## 8. Counterexample: quietness alone does not force new precision -/

/-- **QUIETNESS DOES NOT FORCE NEW PRECISION (closed numerals).**  `K = 63 = 3^2 * 7`: `4^63` is
quiet at every row `0..9`, yet its witness `W_2(7)` carries the automatic `3^(2+3)` and nothing
more, because row `s + 3 = 5` reads digit zero. -/
theorem op114_pe_quiet_does_not_force_precision :
    (∀ r, r < 10 → digit3 (4^(3^2 * 7)) r ≠ 2) ∧
    digit3 (4^(3^2 * 7)) 5 = 0 ∧
    (3 : Int)^(2+3) ∣ GSTWorldtraceMahler.worldtraceWitness 7 2 ∧
    ¬ (3 : Int)^(2+4) ∣ GSTWorldtraceMahler.worldtraceWitness 7 2 := by
  refine ⟨?_, ?_, op114_pe_witness_automatic 7 2 (by omega), ?_⟩
  · decide
  · decide
  · intro h
    have hrow : digit3 (4^(3^2 * 7)) 5 ≠ 1 := by decide
    have hl := (op114_pe_worldtrace_witness_law 0 7 2 1 (by omega) (by omega)
      (by decide : (4:Nat)^0 < 3^(2+1))).mp h 0 (by omega)
    rw [show 2 + 3 + 0 = 5 from by omega, show 0 + 3^2 * 7 = 3^2 * 7 from by omega] at hl
    exact hrow hl

#print axioms op114_pe_quietTo
#print axioms op114_pe_head_is_product_residue
#print axioms op114_pe_witness_row_form
#print axioms op114_pe_witness_automatic
#print axioms op114_pe_automatic_split
#print axioms op114_pe_automatic_floor_sharp
#print axioms op114_pe_three_dvd_two_add_one
#print axioms op114_pe_digit_div_three
#print axioms op114_pe_row_factor_precision
#print axioms op114_pe_row_factor_precision_from_two
#print axioms op114_pe_mul_factor
#print axioms op114_pe_dvd_cancel_pow
#print axioms op114_pe_witness_precision_nat
#print axioms op114_pe_witness_precision
#print axioms op114_pe_sq
#print axioms op114_pe_cube
#print axioms op114_pe_mul_sq
#print axioms op114_pe_mul_cube
#print axioms op114_pe_mul_lin
#print axioms op114_pe_regroup
#print axioms op114_pe_prefaced_tower_read
#print axioms op114_pe_worldtrace_witness_law
#print axioms op114_pe_witness_row_dichotomy
#print axioms op114_pe_quiet_precision_exact
#print axioms op114_pe_row_two_quiet_iff
#print axioms op114_pe_rows_two_three_of_residue
#print axioms op114_pe_product_residue_mod27
#print axioms op114_pe_witness_row_kill
#print axioms op114_pe_witness_row_quiet_iff
#print axioms op114_pe_witness_row_kills
#print axioms op114_pe_pair_read_agrees
#print axioms op114_pe_double_witness_row
#print axioms op114_pe_two_sheets_two_witness_rows
#print axioms op114_pe_quiet_row_two
#print axioms op114_pe_quiet_row_eight
#print axioms op114_pe_quiet_dust_family
#print axioms op114_pe_quiet_exponent_family
#print axioms op114_pe_c_one
#print axioms op114_pe_dust_rows_exact
#print axioms op114_pe_dust_witness_law
#print axioms op114_pe_quiet_does_not_force_precision
