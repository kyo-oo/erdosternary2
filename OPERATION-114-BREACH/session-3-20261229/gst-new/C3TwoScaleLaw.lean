-- Operation 114, seat C2 (wave 20, round 3; session 3): THE TWO-SCALE ATTACK, RE-INSTALLED AND PUSHED.
-- Re-installs seat A3's two-scale law (its file did not reach 0 errors) as a green file and extends it.
-- Repository mathematics only (GST framework): BX1's repunit family Z_m, its geometric law / odometer /
-- isometry / lift law, SZ2's digit laws, MY49's digit congruence, PF's ×4 cell laws, A4's core-Lean minus-half
-- path (re-proved here against op114_bx1_Z), B1's digit laws of the all-ones words (re-proved here).
-- Every theorem has a `-- LABEL:` line (RESTATEMENT (of which) / NEW).  Tactics: exact, apply, refine, obtain,
-- induction, rw, simp only (core lemmas), omega, split, decide on closed numerals.  No sorry / admit / axiom /
-- native_decide / set_option.  No Mathlib lemma is used.
-- CONTENTS:
--   §0 A3's multiplicative laws of Z_m (re-instated)          §1 the shift law 3Q + c
--   §2 THE EXACT TWO-SCALE TRANSFER at 3m, 3m+1, 3m+2 (both trees) and the perturbation Y P_m = Y + K 3^(2s+2)
--   §3 stability up to row 2s+2, the first perturbed row (d + 1), the exact step at row 2s+3, closure fails (40 -> 120)
--   §4 classes and lifts (explicit two-lift law, both trees), rows at 3m+1, THE ×64 AUTOMATON for any constant 64 W + b
--   §5 the chain R r = (3^r - 1)/2: the refined lift-the-exponent fact (quotient ≡ 1 [MOD 3]), the minus-half path
--   §6 the chain in both trees: infinite path (A4's open corollary), the row-r digit, exact depth, WHERE m -> 3m+1 PRESERVES survival
--   §7 A3's ×4 cell laws and the forcing configuration (repaired)
-- THE TARGET (every 4^K, K ≥ 5, has a ternary digit 2) IS NOT PROVED HERE.
import ErdosTernary2
import PFDivisionFCarryGeometryLaw
import MY11CardinalChainLaw
import MY34BackwardQuietLaw
import MY49QuietTilingLaw
import SZ2QuietPassLaw
import BX1RepunitReductionLaw

open GSTCanonicalSevenAxisBridge (digit3 carry4)

/-! ## 0. The multiplicative laws of the repunit family (seat A3's §1, re-installed) -/

/-- `Z_(2m) = (64^m + 1) Z_m`.  LABEL: RESTATEMENT of A3 `op114_a3_Z_two_mul` (NEW from BX1 `op114_bx1_Z_add`). -/
-- LABEL: RESTATEMENT of A3 op114_a3_Z_two_mul (BX1 op114_bx1_Z_add)
theorem op114_c3_Z_two_mul (m : Nat) : op114_bx1_Z (2 * m) = 64 ^ m * op114_bx1_Z m + op114_bx1_Z m := by
  have h := op114_bx1_Z_add m m
  rw [Nat.two_mul]
  exact h

/-- **Z_(3m) = Z_m · (64^(2m) + 64^m + 1)** — the repunit factorisation of the index triple.
LABEL: RESTATEMENT of A3 `op114_a3_Z_three_mul` (BX1 geometric law). -/
-- LABEL: RESTATEMENT of A3 op114_a3_Z_three_mul
theorem op114_c3_Z_three_mul (m : Nat) :
    op114_bx1_Z (3 * m) = op114_bx1_Z m * (64 ^ (2 * m) + 64 ^ m + 1) := by
  have h3 := op114_bx1_Z_add m (2 * m)
  have hidx : m + 2 * m = 3 * m := by omega
  rw [hidx] at h3
  rw [h3, op114_c3_Z_two_mul m, Nat.mul_add, Nat.two_mul m, Nat.pow_add]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_one, Nat.one_mul]

/-- The unit square.  LABEL: RESTATEMENT of A3 `op114_a3_S_unit` (core arithmetic). -/
-- LABEL: RESTATEMENT of A3 op114_a3_S_unit (core arithmetic)
theorem op114_c3_S_unit (x : Nat) :
    (9 * x + 1) * (9 * x + 1) + (9 * x + 1) + 1 = 3 * (1 + 9 * x + 27 * (x * x)) := by
  have hsq : 9 * x * (9 * x) = 81 * (x * x) := by
    rw [Nat.mul_assoc 9 x (9 * x), ← Nat.mul_assoc x 9 x, Nat.mul_comm x 9, Nat.mul_assoc 9 x x,
      Nat.mul_assoc 9 9 (x * x)]
  have h1 : (9 * x + 1) * (9 * x + 1) = 81 * (x * x) + 18 * x + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    rw [hsq]
    omega
  rw [h1]
  omega

/-- **THE INDEX-TRIPLE UNIT FORM**: `Z_(3m) = 3 · Z_m · (1 + 9 Z_m + 27 Z_m²)` — the index triple is a shift
by one row (the factor 3) times the unit factor `1 + 9 Z_m + 27 Z_m²`.
LABEL: RESTATEMENT of A3 `op114_a3_Z_three_mul_unit`. -/
-- LABEL: RESTATEMENT of A3 op114_a3_Z_three_mul_unit
theorem op114_c3_Z_three_mul_unit (m : Nat) :
    op114_bx1_Z (3 * m) = 3 * op114_bx1_Z m * (1 + 9 * op114_bx1_Z m + 27 * (op114_bx1_Z m * op114_bx1_Z m)) := by
  have h := op114_bx1_Z_pow m
  have h2 : 64 ^ (2 * m) = 64 ^ m * 64 ^ m := by rw [Nat.two_mul, Nat.pow_add]
  rw [op114_c3_Z_three_mul m, h2, ← h, op114_c3_S_unit (op114_bx1_Z m)]
  rw [Nat.mul_left_comm, Nat.mul_assoc]

/-- Rows `0, 1` of `Z_(3m) / 3` are rows `0, 1` of `Z_m`.  LABEL: RESTATEMENT of A3 `op114_a3_Z_three_mul_rows`. -/
-- LABEL: RESTATEMENT of A3 op114_a3_Z_three_mul_rows
theorem op114_c3_Z_three_mul_rows (m : Nat) : op114_bx1_Z (3 * m) / 3 % 9 = op114_bx1_Z m % 9 := by
  have hdiv : op114_bx1_Z (3 * m) / 3 = op114_bx1_Z m * (1 + 9 * op114_bx1_Z m + 27 * (op114_bx1_Z m * op114_bx1_Z m)) := by
    rw [op114_c3_Z_three_mul_unit m, Nat.mul_assoc 3 (op114_bx1_Z m) _, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have hinner : (1 + 9 * op114_bx1_Z m + 27 * (op114_bx1_Z m * op114_bx1_Z m)) % 9 = 1 % 9 := by omega
  rw [hdiv, Nat.mul_mod, hinner, (by decide : (1 : Nat) % 9 = 1)]
  try rw [Nat.mul_one]
  try rw [Nat.mod_mod]

-- LABEL: RESTATEMENT of A3 op114_a3_Z_three_mul_mod
theorem op114_c3_Z_three_mul_mod (m : Nat) : op114_bx1_Z (3 * m) % 3 = 0 := by
  rw [op114_c3_Z_three_mul_unit m, Nat.mul_assoc 3 (op114_bx1_Z m) _]
  omega

/-- **THE REPUNIT DIVISIBILITY.**  `Z_b ∣ Z_(a b)` for all `a`, `b`.
LABEL: RESTATEMENT of A3 `op114_a3_Z_dvd` (BX1 geometric law, induction on `a`). -/
-- LABEL: RESTATEMENT of A3 op114_a3_Z_dvd
theorem op114_c3_Z_dvd : ∀ a b, op114_bx1_Z b ∣ op114_bx1_Z (a * b) := by
  intro a
  induction a with
  | zero =>
      intro b
      rw [Nat.zero_mul, op114_bx1_Z_zero]
      exact Nat.dvd_zero _
  | succ a ih =>
      intro b
      obtain ⟨k, hk⟩ := ih b
      have h := op114_bx1_Z_add b (a * b)
      have hidx : b + a * b = (a + 1) * b := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hidx] at h
      rw [h, hk]
      refine ⟨64 ^ b * k + 1, ?_⟩
      rw [Nat.mul_left_comm, Nat.mul_add]
      try rw [Nat.mul_one]

/-- **THE UNIT STEP.**  `Z_(m + 3^r) = Z_m + 3^r · u` with `u ≡ 1 [MOD 3]`.
LABEL: RESTATEMENT of A3 `op114_a3_unit_step` (BX1 lift + unit). -/
-- LABEL: RESTATEMENT of A3 op114_a3_unit_step
theorem op114_c3_unit_step (m r : Nat) :
    ∃ u, op114_bx1_Z (m + 3 ^ r) = op114_bx1_Z m + 3 ^ r * u ∧ u % 3 = 1 := by
  obtain ⟨c, hc, hc3⟩ : ∃ c, op114_bx1_Z (3 ^ r) = 3 ^ r * c ∧ c % 3 = 1 :=
    ⟨_, by have hp := op114_bx1_Z_pow_three r 1 (by decide); rw [Nat.one_mul] at hp; exact hp,
      by have := op114_bx1_coeff_mod r 1; omega⟩
  have h := op114_bx1_Z_add m (3 ^ r)
  refine ⟨64 ^ m * c, ?_, ?_⟩
  · rw [h, hc, Nat.mul_left_comm]
    omega
  · rw [Nat.mul_mod, Nat.pow_mod, hc3, show (64 : Nat) % 3 = 1 from rfl, Nat.one_pow, Nat.mul_one]
    try decide

/-! ## 1. The shift law: the rows of `3 · Q + c` -/

/-- **THE SHIFT LAW.**  For `c < 3` and `p ≥ 1`: row `p` of `3 Q + c` is row `p - 1` of `Q`.
LABEL: NEW (core arithmetic: `(3Q + c) / 3 = Q`, `Nat.div_div_eq_div_mul`). -/
-- LABEL: NEW (core arithmetic)
theorem op114_c3_digit_three_mul_add (Q c p : Nat) (hc : c < 3) (hp : 1 ≤ p) :
    digit3 (3 * Q + c) p = digit3 Q (p - 1) := by
  unfold digit3
  have e1 : 3 ^ p = 3 ^ (p - 1 + 1) := by congr 1; omega
  rw [Nat.pow_succ, Nat.mul_comm] at e1
  have h3 : (3 * Q + c) / 3 = Q := by omega
  rw [e1, ← Nat.div_div_eq_div_mul, h3]

/-- Row `0` of `3 Q + c` is `c [MOD 3]`.  LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem op114_c3_digit_three_mul_add_zero (Q c : Nat) : digit3 (3 * Q + c) 0 = c % 3 := by
  unfold digit3
  simp only [Nat.pow_zero, Nat.div_one]
  omega

/-- **QUIETNESS SHIFTS.**  For `c ≠ 2` (`c < 3`): `3 Q + c` is quiet below row `r + 1` iff `Q` is quiet below row `r`.
LABEL: NEW (op114_c3_digit_three_mul_add + op114_c3_digit_three_mul_add_zero). -/
-- LABEL: NEW (op114_c3_digit_three_mul_add)
theorem op114_c3_quiet_three_mul_add (Q c r : Nat) (hc : c < 3) (hc2 : c ≠ 2) :
    sz2QuietBelow (3 * Q + c) (r + 1) ↔ sz2QuietBelow Q r := by
  constructor
  · intro h
    intro q hq
    have h1 : 1 ≤ q + 1 := by omega
    have hq1 := h (q + 1) (by omega)
    rw [op114_c3_digit_three_mul_add Q c (q + 1) hc h1, Nat.add_sub_cancel] at hq1
    exact hq1
  · intro h q hq
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · rw [h0, op114_c3_digit_three_mul_add_zero]
      omega
    · rw [op114_c3_digit_three_mul_add Q c q hc hpos]
      have : q - 1 < r := by omega
      exact h (q - 1) this

/-- The multiple of three: `3 Q` is quiet below row `r + 1` iff `Q` is quiet below row `r`.
LABEL: NEW (op114_c3_quiet_three_mul_add at `c = 0`). -/
-- LABEL: NEW (op114_c3_quiet_three_mul_add)
theorem op114_c3_quiet_three_mul (Q r : Nat) : sz2QuietBelow (3 * Q) (r + 1) ↔ sz2QuietBelow Q r := by
  rw [show (3 : Nat) * Q = 3 * Q + 0 by omega]
  exact op114_c3_quiet_three_mul_add Q 0 r (by decide) (by decide)

/-- The `3 Q + 1` form: quiet below row `r + 1` iff `Q` is quiet below row `r`.
LABEL: NEW (op114_c3_quiet_three_mul_add at `c = 1`). -/
-- LABEL: NEW (op114_c3_quiet_three_mul_add)
theorem op114_c3_quiet_three_mul_one (Q r : Nat) : sz2QuietBelow (3 * Q + 1) (r + 1) ↔ sz2QuietBelow Q r :=
  op114_c3_quiet_three_mul_add Q 1 r (by decide) (by decide)

/-- The `3 Q + 2` form is loud at row `0`.  LABEL: NEW (op114_c3_digit_three_mul_add_zero). -/
-- LABEL: NEW (op114_c3_digit_three_mul_add_zero)
theorem op114_c3_not_quiet_three_mul_two (Q : Nat) : ¬ sz2QuietBelow (3 * Q + 2) 1 := by
  intro h
  have := h 0 (by omega)
  rw [op114_c3_digit_three_mul_add_zero] at this
  omega

/-- Congruent numbers have equal rows: if `x ≡ y [MOD 3^n]` then rows `< n` agree.
LABEL: RESTATEMENT of MY49 `my49_digit3_congr` (below-row form). -/
-- LABEL: RESTATEMENT of MY49 my49_digit3_congr
theorem op114_c3_quiet_congr (x y n : Nat) (h : x % 3 ^ n = y % 3 ^ n) :
    sz2QuietBelow x n ↔ sz2QuietBelow y n := by
  constructor <;> intro hq q hq'
  · rw [← my49_digit3_congr x y n q h hq']; exact hq q hq'
  · rw [← my49_digit3_congr y x n q (by rw [h]) hq']; exact hq q hq'

/-- Rows that agree below `r` give the same quietness below `r`.  LABEL: NEW (definitional). -/
-- LABEL: NEW (definitional)
theorem op114_c3_quiet_of_rows (x y r : Nat) (h : ∀ q, q < r → digit3 x q = digit3 y q) :
    sz2QuietBelow x r ↔ sz2QuietBelow y r :=
  ⟨fun hq q hq' => by rw [← h q hq']; exact hq q hq', fun hq q hq' => by rw [h q hq']; exact hq q hq'⟩

/-! ## 2. THE EXACT TWO-SCALE TRANSFER: `m ↦ 3m`, `3m+1`, `3m+2`, both trees -/

/-- The unit factor of the index triple: `P_m = 1 + 9 Z_m + 27 Z_m²`, so that `Z_(3m) = 3 · Z_m · P_m`. -/
def op114_c3_P (m : Nat) : Nat := 1 + 9 * op114_bx1_Z m + 27 * (op114_bx1_Z m * op114_bx1_Z m)

/-- `Z_(3m) = 3 · (Z_m · P_m)`: the index triple is ONE ROW SHIFT times the perturbed state `Z_m P_m`.
LABEL: RESTATEMENT of op114_c3_Z_three_mul_unit (definitional). -/
-- LABEL: RESTATEMENT of op114_c3_Z_three_mul_unit
theorem op114_c3_Z_three_div (m : Nat) :
    op114_bx1_Z (3 * m) = 3 * (op114_bx1_Z m * op114_c3_P m) := by
  have h : op114_c3_P m = 1 + 9 * op114_bx1_Z m + 27 * (op114_bx1_Z m * op114_bx1_Z m) := rfl
  rw [h, op114_c3_Z_three_mul_unit m, Nat.mul_assoc]

/-- **THE EXACT TRANSFER AT ×3, A-TREE.**  For all `m`, `r`: `Z_(3m)` is quiet below row `r + 1` iff the perturbed
state `Z_m · P_m` is quiet below row `r`.  LABEL: NEW (shift law + the unit form of the index triple). -/
-- LABEL: NEW (op114_c3_Z_three_div + op114_c3_quiet_three_mul)
theorem op114_c3_transfer_three_A (m r : Nat) :
    sz2QuietBelow (op114_bx1_Z (3 * m)) (r + 1) ↔ sz2QuietBelow (op114_bx1_Z m * op114_c3_P m) r := by
  rw [op114_c3_Z_three_div m]
  exact op114_c3_quiet_three_mul _ r

/-- **THE EXACT TRANSFER AT ×3, B-TREE.**  For all `m`, `r`: `4 Z_(3m)` is quiet below row `r + 1` iff
`4 (Z_m · P_m)` is quiet below row `r`.  LABEL: NEW (shift law + the unit form of the index triple). -/
-- LABEL: NEW (op114_c3_Z_three_div + op114_c3_quiet_three_mul)
theorem op114_c3_transfer_three_B (m r : Nat) :
    sz2QuietBelow (4 * op114_bx1_Z (3 * m)) (r + 1) ↔ sz2QuietBelow (4 * (op114_bx1_Z m * op114_c3_P m)) r := by
  have h : 4 * op114_bx1_Z (3 * m) = 3 * (4 * (op114_bx1_Z m * op114_c3_P m)) := by
    rw [op114_c3_Z_three_div m]; omega
  rw [h]
  exact op114_c3_quiet_three_mul _ r

/-- The `3m + 1` index in `3 Q + 1` form: `Z_(3m+1) = 3 · (64 · Z_m P_m + 2) + 1`.
LABEL: NEW (BX1 `op114_bx1_Z_succ` + the unit form). -/
-- LABEL: NEW (op114_bx1_Z_succ + op114_c3_Z_three_div)
theorem op114_c3_Z_three_one (m : Nat) :
    op114_bx1_Z (3 * m + 1) = 3 * (64 * (op114_bx1_Z m * op114_c3_P m) + 2) + 1 := by
  have h := op114_bx1_Z_succ (3 * m)
  rw [op114_c3_Z_three_div m] at h
  omega

/-- **THE EXACT TRANSFER AT ×3+1, A-TREE.**  For all `m`, `r`: `Z_(3m+1)` is quiet below row `r + 1` iff
`64 · Z_m P_m + 2` is quiet below row `r`.  LABEL: NEW (shift law + the ×64 step). -/
-- LABEL: NEW (op114_c3_Z_three_one + op114_c3_quiet_three_mul_one)
theorem op114_c3_transfer_three_one_A (m r : Nat) :
    sz2QuietBelow (op114_bx1_Z (3 * m + 1)) (r + 1) ↔
      sz2QuietBelow (64 * (op114_bx1_Z m * op114_c3_P m) + 2) r := by
  rw [op114_c3_Z_three_one m]
  exact op114_c3_quiet_three_mul_one _ r

/-- `4 Z_(3m+1) = 3 · (4 · (64 · Z_m P_m + 2) + 1) + 1`.  LABEL: NEW (op114_c3_Z_three_one). -/
-- LABEL: NEW (op114_c3_Z_three_one)
theorem op114_c3_four_Z_three_one (m : Nat) :
    4 * op114_bx1_Z (3 * m + 1) = 3 * (4 * (64 * (op114_bx1_Z m * op114_c3_P m) + 2) + 1) + 1 := by
  rw [op114_c3_Z_three_one m]; omega

/-- **THE EXACT TRANSFER AT ×3+1, B-TREE.**  For all `m`, `r`: `4 Z_(3m+1)` is quiet below row `r + 1` iff
`4 (64 · Z_m P_m + 2) + 1` is quiet below row `r`.  LABEL: NEW (shift law + the ×64 step). -/
-- LABEL: NEW (op114_c3_four_Z_three_one + op114_c3_quiet_three_mul_one)
theorem op114_c3_transfer_three_one_B (m r : Nat) :
    sz2QuietBelow (4 * op114_bx1_Z (3 * m + 1)) (r + 1) ↔
      sz2QuietBelow (4 * (64 * (op114_bx1_Z m * op114_c3_P m) + 2) + 1) r := by
  rw [op114_c3_four_Z_three_one m]
  exact op114_c3_quiet_three_mul_one _ r

/-- The `3m + 2` index in `3 Q + 2` form: `Z_(3m+2) = 3 · (64 (64 · Z_m P_m + 2) + 23) + 2`.
LABEL: NEW (BX1 `op114_bx1_Z_succ` twice). -/
-- LABEL: NEW (op114_bx1_Z_succ + op114_c3_Z_three_one)
theorem op114_c3_Z_three_two (m : Nat) :
    op114_bx1_Z (3 * m + 2) = 3 * (64 * (64 * (op114_bx1_Z m * op114_c3_P m) + 2) + 23) + 2 := by
  have h1 := op114_c3_Z_three_one m
  have h2 := op114_bx1_Z_succ (3 * m + 1)
  rw [show 3 * m + 2 = 3 * m + 1 + 1 by omega]
  omega

/-- **THE DEAD CLASS (A-TREE).**  `Z_(3m+2)` has a digit 2 at row 0: `3m + 2` is in neither survivor tree.
LABEL: RESTATEMENT of A3 `op114_a3_dead_class` (quiet-below form). -/
-- LABEL: RESTATEMENT of A3 op114_a3_dead_class
theorem op114_c3_dead_A (m : Nat) : ¬ sz2QuietBelow (op114_bx1_Z (3 * m + 2)) 1 := by
  rw [op114_c3_Z_three_two m]
  exact op114_c3_not_quiet_three_mul_two _

/-- **THE DEAD CLASS (B-TREE).**  `4 Z_(3m+2)` has a digit 2 at row 0.
LABEL: RESTATEMENT of A3 `op114_a3_dead_class` (digit form). -/
-- LABEL: RESTATEMENT of A3 op114_a3_dead_class
theorem op114_c3_dead_B (m : Nat) : digit3 (4 * op114_bx1_Z (3 * m + 2)) 0 = 2 := by
  have h : 4 * op114_bx1_Z (3 * m + 2) =
      3 * (4 * (64 * (64 * (op114_bx1_Z m * op114_c3_P m) + 2) + 23) + 2) + 2 := by
    rw [op114_c3_Z_three_two m]; omega
  rw [h, op114_c3_digit_three_mul_add_zero]

/-- A3's residue form of the dead class: `Z_(3m+2) ≡ 2` and `4 Z_(3m+2) ≡ 2 [MOD 3]`.
LABEL: RESTATEMENT of A3 `op114_a3_dead_class` (BX1 isometry at `L = 1`). -/
-- LABEL: RESTATEMENT of A3 op114_a3_dead_class
theorem op114_c3_dead_class (m : Nat) :
    op114_bx1_Z (3 * m + 2) % 3 = 2 ∧ (4 * op114_bx1_Z (3 * m + 2)) % 3 = 2 := by
  have h := op114_bx1_Z_isometry 1 (3 * m + 2) 2
  have hm : (3 * m + 2) % 3 ^ 1 = 2 % 3 ^ 1 := by omega
  have h' := h.mpr hm
  have h2 : op114_bx1_Z 2 % 3 = 2 := by decide
  rw [show (3 : Nat) ^ 1 = 3 from rfl] at h'
  omega

/-- A five-factor product rearrangement (core arithmetic).  LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem op114_c3_prod (a b c e : Nat) : (a * b) * ((a * c) * (9 * e)) = (b * c * e) * (a * a * 9) := by
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- **THE PERTURBATION IS A HIGH-POWER MULTIPLE.**  If `3^s ∣ m` and `3^s ∣ Y`, then `Y · P_m = Y + K · 3^(2s+2)`
with `K ≡ (Y / 3^s) · (Z_m / 3^s) [MOD 3]`: the perturbed state `Y P_m` agrees with `Y` on rows `0 .. 2s+1`.
LABEL: NEW (unit form of the index triple + BX1 `op114_bx1_Z_dvd_iff`). -/
-- LABEL: NEW (core arithmetic)
theorem op114_c3_fac (X : Nat) : X * (9 + 27 * X) = 9 * X + 27 * (X * X) := by
  rw [Nat.mul_add, Nat.mul_comm X 9, ← Nat.mul_assoc X 27 X, Nat.mul_comm X 27, Nat.mul_assoc 27 X X]

-- LABEL: NEW (op114_c3_Z_three_div + op114_bx1_Z_dvd_iff)
theorem op114_c3_perturb (m s Y : Nat) (hm : 3 ^ s ∣ m) (hY : 3 ^ s ∣ Y) :
    ∃ K, Y * op114_c3_P m = Y + K * 3 ^ (2 * s + 2) ∧
      K % 3 = (Y / 3 ^ s) * (op114_bx1_Z m / 3 ^ s) % 3 := by
  obtain ⟨y, hy⟩ := hY
  obtain ⟨u, hu⟩ := (op114_bx1_Z_dvd_iff s m).mpr hm
  have hpos : 0 < 3 ^ s := op114_my11_pow3_pos s
  have hpow : 3 ^ (2 * s + 2) = 3 ^ s * 3 ^ s * 9 := by
    rw [Nat.two_mul, Nat.pow_add, show (3 : Nat) ^ (2 : Nat) = 9 from rfl, Nat.pow_add]
  have hy1 : 3 ^ s * y / 3 ^ s = y := Nat.mul_div_cancel_left _ hpos
  have hu1 : 3 ^ s * u / 3 ^ s = u := Nat.mul_div_cancel_left _ hpos
  have he : 3 ^ (s + 1) * u = 3 * (3 ^ s * u) := by
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ s) 3, Nat.mul_assoc 3 (3 ^ s) u]
  have hunit : 9 + 27 * (3 ^ s * u) = 9 * (1 + 3 ^ (s + 1) * u) := by
    rw [Nat.mul_add, Nat.mul_one, he, ← Nat.mul_assoc 9 3 (3 ^ s * u), show (9 : Nat) * 3 = 27 from rfl]
  have hfac : 9 * (3 ^ s * u) + 27 * (3 ^ s * u * (3 ^ s * u)) = 3 ^ s * u * (9 + 27 * (3 ^ s * u)) :=
    (op114_c3_fac (3 ^ s * u)).symm
  have h1 : (1 + 3 ^ (s + 1) * u) % 3 = 1 := by
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide)]
  refine ⟨y * u * (1 + 3 ^ (s + 1) * u), ?_, ?_⟩
  · rw [show op114_c3_P m = 1 + 9 * op114_bx1_Z m + 27 * (op114_bx1_Z m * op114_bx1_Z m) from rfl, hy, hu,
      Nat.mul_add (3 ^ s * y) (1 + 9 * (3 ^ s * u)) (27 * (3 ^ s * u * (3 ^ s * u))),
      Nat.mul_add (3 ^ s * y) 1 (9 * (3 ^ s * u)), Nat.mul_one,
      Nat.add_assoc (3 ^ s * y) (3 ^ s * y * (9 * (3 ^ s * u))) (3 ^ s * y * (27 * (3 ^ s * u * (3 ^ s * u)))),
      ← Nat.mul_add (3 ^ s * y) (9 * (3 ^ s * u)) (27 * (3 ^ s * u * (3 ^ s * u))),
      hfac, hunit, op114_c3_prod (3 ^ s) y u (1 + 3 ^ (s + 1) * u), hpow]
  · rw [hy, hu, hy1, hu1]
    calc y * u * (1 + 3 ^ (s + 1) * u) % 3 = (y * u % 3 * ((1 + 3 ^ (s + 1) * u) % 3)) % 3 := Nat.mul_mod _ _ _
      _ = y * u % 3 := by rw [h1, Nat.mul_one, Nat.mod_mod]

/-- **ROWS `0 .. 2s+1` OF THE PERTURBED STATE ARE THE ROWS OF `Y`.**
LABEL: NEW (op114_c3_perturb + SZ2 `sz2_digit_add_pow_lt`). -/
-- LABEL: NEW (op114_c3_perturb + sz2_digit_add_pow_lt)
theorem op114_c3_rows_perturb (m s Y : Nat) (hm : 3 ^ s ∣ m) (hY : 3 ^ s ∣ Y) :
    ∀ q, q < 2 * s + 2 → digit3 (Y * op114_c3_P m) q = digit3 Y q := by
  obtain ⟨K, hK, _⟩ := op114_c3_perturb m s Y hm hY
  intro q hq
  rw [hK]
  exact sz2_digit_add_pow_lt Y K (2 * s + 2) q hq

/-- **THE FIRST PERTURBED ROW.**  Row `2s+2` of `Y P_m` is row `2s+2` of `Y` advanced by `(Y/3^s)(Z_m/3^s) [MOD 3]`.
LABEL: NEW (op114_c3_perturb + SZ2 `sz2_digit_add_pow`). -/
-- LABEL: NEW (op114_c3_perturb + sz2_digit_add_pow)
theorem op114_c3_perturb_digit (m s Y : Nat) (hm : 3 ^ s ∣ m) (hY : 3 ^ s ∣ Y) :
    digit3 (Y * op114_c3_P m) (2 * s + 2) =
      (digit3 Y (2 * s + 2) + (Y / 3 ^ s) * (op114_bx1_Z m / 3 ^ s)) % 3 := by
  obtain ⟨K, hK, hK3⟩ := op114_c3_perturb m s Y hm hY
  rw [hK, sz2_digit_add_pow, Nat.add_mod (digit3 Y (2 * s + 2)) K 3, hK3,
    Nat.add_mod (digit3 Y (2 * s + 2)) (Y / 3 ^ s * (op114_bx1_Z m / 3 ^ s)) 3]

/-! ## 3. STABILITY AT ×3 AND THE FIRST PERTURBED ROW -/

/-- Rows `0 .. 2s+1` of `Z_m P_m` are the rows of `Z_m`.  LABEL: NEW (op114_c3_rows_perturb). -/
-- LABEL: NEW (op114_c3_rows_perturb + op114_bx1_Z_dvd_iff)
theorem op114_c3_rows_perturb_A (m s : Nat) (hm : 3 ^ s ∣ m) :
    ∀ q, q < 2 * s + 2 → digit3 (op114_bx1_Z m * op114_c3_P m) q = digit3 (op114_bx1_Z m) q :=
  op114_c3_rows_perturb m s _ hm ((op114_bx1_Z_dvd_iff s m).mpr hm)

/-- `3^s ∣ Z_m` implies `3^s ∣ 4 Z_m`.  LABEL: NEW (definitional). -/
-- LABEL: NEW (definitional)
theorem op114_c3_four_Z_dvd (m s : Nat) (hm : 3 ^ s ∣ m) : 3 ^ s ∣ 4 * op114_bx1_Z m := by
  obtain ⟨u, hu⟩ := (op114_bx1_Z_dvd_iff s m).mpr hm
  refine ⟨4 * u, ?_⟩
  rw [hu, ← Nat.mul_assoc (3 ^ s) 4 u, Nat.mul_comm (3 ^ s) 4, ← Nat.mul_assoc 4 (3 ^ s) u]

/-- **STABILITY AT ×3, A-TREE.**  If `3^s ∣ m` and `r ≤ 2s + 2`, then `Z_(3m)` is quiet below row `r + 1` iff
`Z_m` is quiet below row `r`: the index triple is depth-preserving up to the perturbation row `2s + 3`.
LABEL: NEW (op114_c3_transfer_three_A + op114_c3_rows_perturb). -/
-- LABEL: NEW (op114_c3_transfer_three_A + op114_c3_rows_perturb)
theorem op114_c3_stable_A (m s r : Nat) (hm : 3 ^ s ∣ m) (hr : r ≤ 2 * s + 2) :
    sz2QuietBelow (op114_bx1_Z (3 * m)) (r + 1) ↔ sz2QuietBelow (op114_bx1_Z m) r := by
  rw [op114_c3_transfer_three_A m r]
  exact op114_c3_quiet_of_rows _ _ r (fun q hq => op114_c3_rows_perturb_A m s hm q (by omega))

/-- **STABILITY AT ×3, B-TREE.**  If `3^s ∣ m` and `r ≤ 2s + 2`, then `4 Z_(3m)` is quiet below row `r + 1` iff
`4 Z_m` is quiet below row `r`.  LABEL: NEW (op114_c3_transfer_three_B + op114_c3_rows_perturb). -/
-- LABEL: NEW (op114_c3_transfer_three_B + op114_c3_rows_perturb)
theorem op114_c3_stable_B (m s r : Nat) (hm : 3 ^ s ∣ m) (hr : r ≤ 2 * s + 2) :
    sz2QuietBelow (4 * op114_bx1_Z (3 * m)) (r + 1) ↔ sz2QuietBelow (4 * op114_bx1_Z m) r := by
  rw [op114_c3_transfer_three_B m r, ← Nat.mul_assoc 4 (op114_bx1_Z m) (op114_c3_P m)]
  exact op114_c3_quiet_of_rows _ _ r
    (fun q hq => op114_c3_rows_perturb m s _ hm (op114_c3_four_Z_dvd m s hm) q (by omega))

/-- The unit of the class: if `3^s ∣ m` and `3^(s+1) ∤ m`, then `Z_m / 3^s` is not divisible by 3.
LABEL: NEW (BX1 `op114_bx1_dvd_pow_mul` + `op114_bx1_Z_dvd_iff`). -/
-- LABEL: NEW (op114_bx1_dvd_pow_mul + op114_bx1_Z_dvd_iff)
theorem op114_c3_unit_ne_zero (m s : Nat) (h1 : 3 ^ s ∣ m) (h2 : ¬ 3 ^ (s + 1) ∣ m) :
    (op114_bx1_Z m / 3 ^ s) % 3 ≠ 0 := by
  intro h0
  apply h2
  have hZs : 3 ^ s ∣ op114_bx1_Z m := (op114_bx1_Z_dvd_iff s m).mpr h1
  have hd : 3 ∣ op114_bx1_Z m / 3 ^ s := Nat.dvd_of_mod_eq_zero h0
  have hZ : 3 ^ (s + 1) ∣ op114_bx1_Z m := by
    have hsplit : op114_bx1_Z m = 3 ^ s * (op114_bx1_Z m / 3 ^ s) := (Nat.mul_div_cancel' hZs).symm
    rw [hsplit]
    exact (op114_bx1_dvd_pow_mul s _).mpr hd
  exact (op114_bx1_Z_dvd_iff (s + 1) m).mp hZ

/-- **THE FIRST PERTURBED ROW, A-TREE.**  If `s = v₃(m)` (that is, `3^s ∣ m`, `3^(s+1) ∤ m`), row `2s+2` of
`Z_m P_m` is row `2s+2` of `Z_m` advanced by one: `(d + 1) [MOD 3]`.
LABEL: NEW (op114_c3_perturb_digit + op114_c3_unit_ne_zero). -/
-- LABEL: NEW (op114_c3_perturb_digit + op114_c3_unit_ne_zero)
theorem op114_c3_first_row_A (m s : Nat) (h1 : 3 ^ s ∣ m) (h2 : ¬ 3 ^ (s + 1) ∣ m) :
    digit3 (op114_bx1_Z m * op114_c3_P m) (2 * s + 2) = (digit3 (op114_bx1_Z m) (2 * s + 2) + 1) % 3 := by
  rw [op114_c3_perturb_digit m s _ h1 ((op114_bx1_Z_dvd_iff s m).mpr h1)]
  have hu := op114_c3_unit_ne_zero m s h1 h2
  have hlt : op114_bx1_Z m / 3 ^ s % 3 < 3 := Nat.mod_lt _ (by decide)
  have hmul : op114_bx1_Z m / 3 ^ s * (op114_bx1_Z m / 3 ^ s) % 3 = 1 := by
    rw [Nat.mul_mod]
    rcases (by omega : op114_bx1_Z m / 3 ^ s % 3 = 1 ∨ op114_bx1_Z m / 3 ^ s % 3 = 2) with h | h
    · rw [h]; try omega
    · rw [h]; try omega
  rw [Nat.add_mod, hmul]
  omega

/-- **THE FIRST PERTURBED ROW, B-TREE.**  Under the same hypotheses, row `2s+2` of `4 Z_m P_m` is row `2s+2` of
`4 Z_m` advanced by one: `(d + 1) [MOD 3]`.  LABEL: NEW (op114_c3_perturb_digit + op114_c3_unit_ne_zero). -/
-- LABEL: NEW (op114_c3_perturb_digit + op114_c3_unit_ne_zero)
theorem op114_c3_first_row_B (m s : Nat) (h1 : 3 ^ s ∣ m) (h2 : ¬ 3 ^ (s + 1) ∣ m) :
    digit3 (4 * op114_bx1_Z m * op114_c3_P m) (2 * s + 2) = (digit3 (4 * op114_bx1_Z m) (2 * s + 2) + 1) % 3 := by
  obtain ⟨u, hu⟩ := (op114_bx1_Z_dvd_iff s m).mpr h1
  have hpos : 0 < 3 ^ s := op114_my11_pow3_pos s
  have hdiv : 4 * op114_bx1_Z m / 3 ^ s = 4 * u := by
    rw [hu, ← Nat.mul_assoc 4 (3 ^ s) u, Nat.mul_comm 4 (3 ^ s), Nat.mul_assoc (3 ^ s) 4 u,
      Nat.mul_div_cancel_left _ hpos]
  have hu1 : op114_bx1_Z m / 3 ^ s = u := by rw [hu, Nat.mul_div_cancel_left _ hpos]
  have hu0 : u % 3 ≠ 0 := by
    rw [← hu1]; exact op114_c3_unit_ne_zero m s h1 h2
  have hlt : u % 3 < 3 := Nat.mod_lt _ (by decide)
  have hmul : 4 * u * u % 3 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod]
    rcases (by omega : u % 3 = 1 ∨ u % 3 = 2) with h | h
    · rw [h]; try omega
    · rw [h]; try omega
  rw [op114_c3_perturb_digit m s _ h1 (op114_c3_four_Z_dvd m s h1), hdiv, hu1, Nat.add_mod, hmul]
  omega

/-- **THE EXACT TWO-SCALE STEP AT ×3, A-TREE.**  If `s = v₃(m)` and `Z_m` is quiet below row `2s+3`, then
`Z_(3m)` is quiet below row `2s + 4` iff row `2s + 2` of `Z_m` is `0` (the first row where the index triple can
kill is row `2s + 3` of `Z_(3m)`, the image of row `2s + 2` of `Z_m`).
LABEL: NEW (op114_c3_transfer_three_A + op114_c3_first_row_A + op114_c3_rows_perturb_A). -/
-- LABEL: NEW (op114_c3_transfer_three_A + op114_c3_first_row_A)
theorem op114_c3_exact_three_A (m s : Nat) (h1 : 3 ^ s ∣ m) (h2 : ¬ 3 ^ (s + 1) ∣ m)
    (hr : sz2QuietBelow (op114_bx1_Z m) (2 * s + 3)) :
    sz2QuietBelow (op114_bx1_Z (3 * m)) (2 * s + 4) ↔ digit3 (op114_bx1_Z m) (2 * s + 2) = 0 := by
  rw [op114_c3_transfer_three_A m (2 * s + 3)]
  constructor
  · intro h
    have hd := h (2 * s + 2) (by omega)
    rw [op114_c3_first_row_A m s h1 h2] at hd
    have hd2 := hr (2 * s + 2) (by omega)
    have dlt := op114_pf_digit3_lt_three (op114_bx1_Z m) (2 * s + 2)
    omega
  · intro h0 q hq
    rcases Nat.lt_or_ge q (2 * s + 2) with hqlt | hqge
    · rw [op114_c3_rows_perturb_A m s h1 q hqlt]
      exact hr q (by omega)
    · have hqe : q = 2 * s + 2 := by omega
      subst hqe
      rw [op114_c3_first_row_A m s h1 h2, h0]
      omega

/-- **THE EXACT TWO-SCALE STEP AT ×3, B-TREE.**  If `s = v₃(m)` and `4 Z_m` is quiet below row `2s+3`, then
`4 Z_(3m)` is quiet below row `2s + 4` iff row `2s + 2` of `4 Z_m` is `0`.
LABEL: NEW (op114_c3_transfer_three_B + op114_c3_first_row_B + op114_c3_rows_perturb). -/
-- LABEL: NEW (op114_c3_transfer_three_B + op114_c3_first_row_B)
theorem op114_c3_exact_three_B (m s : Nat) (h1 : 3 ^ s ∣ m) (h2 : ¬ 3 ^ (s + 1) ∣ m)
    (hr : sz2QuietBelow (4 * op114_bx1_Z m) (2 * s + 3)) :
    sz2QuietBelow (4 * op114_bx1_Z (3 * m)) (2 * s + 4) ↔ digit3 (4 * op114_bx1_Z m) (2 * s + 2) = 0 := by
  rw [op114_c3_transfer_three_B m (2 * s + 3), ← Nat.mul_assoc 4 (op114_bx1_Z m) (op114_c3_P m)]
  constructor
  · intro h
    have hd := h (2 * s + 2) (by omega)
    rw [op114_c3_first_row_B m s h1 h2] at hd
    have hd2 := hr (2 * s + 2) (by omega)
    have dlt := op114_pf_digit3_lt_three (4 * op114_bx1_Z m) (2 * s + 2)
    omega
  · intro h0 q hq
    rcases Nat.lt_or_ge q (2 * s + 2) with hqlt | hqge
    · rw [op114_c3_rows_perturb m s _ h1 (op114_c3_four_Z_dvd m s h1) q hqlt]
      exact hr q (by omega)
    · have hqe : q = 2 * s + 2 := by omega
      subst hqe
      rw [op114_c3_first_row_B m s h1 h2, h0]
      omega

/-- **THE KILLING ROW AT ×3, A-TREE.**  If `s = v₃(m)`, `Z_m` is quiet below row `2s+2` and its row `2s+2`
is `1`, then `Z_(3m)` is quiet below row `2s + 2` and has a digit 2 at row `2s + 3`.
LABEL: NEW (the first perturbed row + shift law). -/
-- LABEL: NEW (op114_c3_first_row_A + op114_c3_digit_three_mul_add)
theorem op114_c3_kill_three_A (m s : Nat) (h1 : 3 ^ s ∣ m) (h2 : ¬ 3 ^ (s + 1) ∣ m)
    (hr : sz2QuietBelow (op114_bx1_Z m) (2 * s + 2)) (hd : digit3 (op114_bx1_Z m) (2 * s + 2) = 1) :
    sz2QuietBelow (op114_bx1_Z (3 * m)) (2 * s + 2) ∧ digit3 (op114_bx1_Z (3 * m)) (2 * s + 3) = 2 := by
  refine ⟨fun q hq => ?_, ?_⟩
  · have h := (op114_c3_stable_A m s (2 * s + 1) h1 (by omega)).mpr (fun q hq' => hr q (by omega))
    exact h q hq
  · rw [op114_c3_Z_three_div m,
      show (3 : Nat) * (op114_bx1_Z m * op114_c3_P m) = 3 * (op114_bx1_Z m * op114_c3_P m) + 0 by omega,
      op114_c3_digit_three_mul_add _ 0 (2 * s + 3) (by decide) (by omega), show 2 * s + 3 - 1 = 2 * s + 2 by omega,
      op114_c3_first_row_A m s h1 h2, hd]
    try rfl

/-- **THE KILLING ROW AT ×3, B-TREE.**  The same for `4 Z`.  LABEL: NEW (the first perturbed row + shift law). -/
-- LABEL: NEW (op114_c3_first_row_B + op114_c3_digit_three_mul_add)
theorem op114_c3_kill_three_B (m s : Nat) (h1 : 3 ^ s ∣ m) (h2 : ¬ 3 ^ (s + 1) ∣ m)
    (hr : sz2QuietBelow (4 * op114_bx1_Z m) (2 * s + 2)) (hd : digit3 (4 * op114_bx1_Z m) (2 * s + 2) = 1) :
    sz2QuietBelow (4 * op114_bx1_Z (3 * m)) (2 * s + 2) ∧ digit3 (4 * op114_bx1_Z (3 * m)) (2 * s + 3) = 2 := by
  refine ⟨fun q hq => ?_, ?_⟩
  · have h := (op114_c3_stable_B m s (2 * s + 1) h1 (by omega)).mpr (fun q hq' => hr q (by omega))
    exact h q hq
  · have h : 4 * op114_bx1_Z (3 * m) = 3 * (4 * op114_bx1_Z m * op114_c3_P m) := by
      rw [op114_c3_Z_three_div m, Nat.mul_left_comm 4 3 (op114_bx1_Z m * op114_c3_P m),
      Nat.mul_assoc 4 (op114_bx1_Z m) (op114_c3_P m)]
    rw [h, show (3 : Nat) * (4 * op114_bx1_Z m * op114_c3_P m) = 3 * (4 * op114_bx1_Z m * op114_c3_P m) + 0 by omega,
      op114_c3_digit_three_mul_add _ 0 (2 * s + 3) (by decide) (by omega), show 2 * s + 3 - 1 = 2 * s + 2 by omega,
      op114_c3_first_row_B m s h1 h2, hd]
    try rfl

/-- **CLOSURE UNDER `m ↦ 3m` FAILS IN BOTH TREES** (kernel numerals): `40` is a survivor at depth 3 (rows
`1, 0, 1`), and `3 · 40 = 120` dies at row 3 in both trees.  Corrects A3's `op114_a3_closure_three_mul_fails`
(whose first conjunct `sz2QuietBelow (Z 13) 4` is false: `Z_13` has a digit 2 at row 3).
LABEL: NEW (op114_c3_kill_three_A/B at `s = 0`, `m = 40`). -/
-- LABEL: NEW (op114_c3_kill_three_A + op114_c3_kill_three_B)
theorem op114_c3_closure_fails :
    sz2QuietBelow (op114_bx1_Z 40) 3 ∧ ¬ sz2QuietBelow (op114_bx1_Z 120) 4 ∧
      sz2QuietBelow (4 * op114_bx1_Z 40) 3 ∧ ¬ sz2QuietBelow (4 * op114_bx1_Z 120) 4 := by
  have hA : sz2QuietBelow (op114_bx1_Z 40) 3 := by
    show ∀ p, p < 3 → digit3 (op114_bx1_Z 40) p ≠ 2
    decide
  have hB : sz2QuietBelow (4 * op114_bx1_Z 40) 3 := by
    show ∀ p, p < 3 → digit3 (4 * op114_bx1_Z 40) p ≠ 2
    decide
  have hd : digit3 (op114_bx1_Z 40) 2 = 1 := by decide
  have hdB : digit3 (4 * op114_bx1_Z 40) 2 = 1 := by decide
  refine ⟨hA, ?_, hB, ?_⟩
  · intro hc
    have h := op114_c3_kill_three_A 40 0 (by decide) (by decide) (fun q hq => hA q (by omega))
      (show digit3 (op114_bx1_Z 40) (2 * 0 + 2) = 1 from hd)
    rw [show (3 : Nat) * 40 = 120 from rfl] at h
    exact hc (2 * 0 + 3) (by decide : 2 * 0 + 3 < 4) h.2
  · intro hc
    have h := op114_c3_kill_three_B 40 0 (by decide) (by decide) (fun q hq => hB q (by omega))
      (show digit3 (4 * op114_bx1_Z 40) (2 * 0 + 2) = 1 from hdB)
    rw [show (3 : Nat) * 40 = 120 from rfl] at h
    exact hc (2 * 0 + 3) (by decide : 2 * 0 + 3 < 4) h.2

/-- A3's instance, corrected: `Z_13` is quiet below row `3` (rows `1, 0, 1`) and `Z_39` has a digit 2 at row `3`.
LABEL: NEW (op114_c3_kill_three_A at `s = 0`, `m = 13`; kernel numerals). -/
-- LABEL: NEW (op114_c3_kill_three_A)
theorem op114_c3_thirteen_forty :
    sz2QuietBelow (op114_bx1_Z 13) 3 ∧ digit3 (op114_bx1_Z 39) 3 = 2 := by
  have hA : sz2QuietBelow (op114_bx1_Z 13) 3 := by
    show ∀ p, p < 3 → digit3 (op114_bx1_Z 13) p ≠ 2
    decide
  refine ⟨hA, ?_⟩
  have h := op114_c3_kill_three_A 13 0 (by decide) (by decide) (fun q hq => hA q (by omega))
    (show digit3 (op114_bx1_Z 13) (2 * 0 + 2) = 1 from by decide)
  rw [show 39 = 3 * 13 from rfl]
  exact h.2

/-! ## 4. Classes and lifts (the trees as trees of classes) -/

/-- **THE A-TREE IS A TREE OF CLASSES** (below-row form of BX1 `op114_bx1_quiet_periodic`): quietness of `Z_m`
below row `r` depends only on `m [MOD 3^r]`.  LABEL: RESTATEMENT of BX1 `op114_bx1_quiet_periodic` (odometer form). -/
-- LABEL: RESTATEMENT of BX1 op114_bx1_quiet_periodic
theorem op114_c3_class_A (m k r : Nat) :
    sz2QuietBelow (op114_bx1_Z (m + k * 3 ^ r)) r ↔ sz2QuietBelow (op114_bx1_Z m) r := by
  have h := op114_bx1_odometer r k m
  refine op114_c3_quiet_of_rows _ _ r (fun q hq => ?_)
  rw [my49_digit3_congr _ _ (r + 1) q h (by omega), sz2_digit_add_pow_lt (op114_bx1_Z m) k r q hq]

/-- **THE B-TREE IS A TREE OF CLASSES** (below-row form of BX1 `op114_bx1_quiet_four_periodic`).
LABEL: RESTATEMENT of BX1 `op114_bx1_quiet_four_periodic` (odometer form). -/
-- LABEL: RESTATEMENT of BX1 op114_bx1_quiet_four_periodic
theorem op114_c3_class_B (m k r : Nat) :
    sz2QuietBelow (4 * op114_bx1_Z (m + k * 3 ^ r)) r ↔ sz2QuietBelow (4 * op114_bx1_Z m) r := by
  have hod := op114_bx1_odometer r k m
  have h4a : (4 * op114_bx1_Z (m + k * 3 ^ r)) % 3 ^ (r + 1) = (4 * (op114_bx1_Z m + k * 3 ^ r)) % 3 ^ (r + 1) := by
    rw [Nat.mul_mod 4 (op114_bx1_Z (m + k * 3 ^ r)) (3 ^ (r + 1)),
      Nat.mul_mod 4 (op114_bx1_Z m + k * 3 ^ r) (3 ^ (r + 1)), hod]
  have h4b : 4 * (op114_bx1_Z m + k * 3 ^ r) = 4 * op114_bx1_Z m + (4 * k) * 3 ^ r := by
    rw [Nat.mul_add, ← Nat.mul_assoc 4 k (3 ^ r)]
  have h4 : (4 * op114_bx1_Z (m + k * 3 ^ r)) % 3 ^ (r + 1) = (4 * op114_bx1_Z m + (4 * k) * 3 ^ r) % 3 ^ (r + 1) := by
    rw [h4a, h4b]
  refine op114_c3_quiet_of_rows _ _ r (fun q hq => ?_)
  rw [my49_digit3_congr _ _ (r + 1) q h4 (by omega), sz2_digit_add_pow_lt (4 * op114_bx1_Z m) (4 * k) r q hq]

/-- **THE LIFT LAW OF THE A-TREE, EXPLICIT.**  If `Z_m` is quiet below row `r` and `t < 3`, then `Z_(m + t·3^r)`
is quiet below row `r + 1` iff `(digit_r(Z_m) + t) % 3 ≠ 2`: among the three lifts exactly two survive.
LABEL: RESTATEMENT of BX1 `op114_bx1_lift_digits` / `op114_bx1_two_lifts` (explicit form). -/
-- LABEL: RESTATEMENT of BX1 op114_bx1_lift_digits
theorem op114_c3_lift_A (r t m : Nat) (ht : t < 3) (h : sz2QuietBelow (op114_bx1_Z m) r) :
    sz2QuietBelow (op114_bx1_Z (m + t * 3 ^ r)) (r + 1) ↔ (digit3 (op114_bx1_Z m) r + t) % 3 ≠ 2 := by
  obtain ⟨hrows, hrow⟩ := op114_bx1_lift_digits r t m
  constructor
  · intro hq
    have hr := hq r (by omega)
    rw [hrow] at hr
    exact hr
  · intro hd q hq
    rcases Nat.lt_or_ge q r with hlt | hge
    · rw [hrows q hlt]; exact h q hlt
    · have hqe : q = r := by omega
      subst hqe
      rw [hrow]
      exact hd

/-- **THE LIFT LAW OF THE B-TREE, EXPLICIT.**  If `4 Z_m` is quiet below row `r` and `t < 3`, then
`4 Z_(m + t·3^r)` is quiet below row `r + 1` iff `(digit_r(4 Z_m) + t) % 3 ≠ 2`.
LABEL: NEW (BX1 odometer on `4 Z` + SZ2 `sz2_digit_add_pow`). -/
-- LABEL: NEW (op114_bx1_odometer + sz2_digit_add_pow)
theorem op114_c3_lift_B (r t m : Nat) (h : sz2QuietBelow (4 * op114_bx1_Z m) r) :
    sz2QuietBelow (4 * op114_bx1_Z (m + t * 3 ^ r)) (r + 1) ↔ (digit3 (4 * op114_bx1_Z m) r + t) % 3 ≠ 2 := by
  have hod := op114_bx1_odometer r t m
  have h4a : (4 * op114_bx1_Z (m + t * 3 ^ r)) % 3 ^ (r + 1) = (4 * (op114_bx1_Z m + t * 3 ^ r)) % 3 ^ (r + 1) := by
    rw [Nat.mul_mod 4 (op114_bx1_Z (m + t * 3 ^ r)) (3 ^ (r + 1)),
      Nat.mul_mod 4 (op114_bx1_Z m + t * 3 ^ r) (3 ^ (r + 1)), hod]
  have h4b : 4 * (op114_bx1_Z m + t * 3 ^ r) = 4 * op114_bx1_Z m + (4 * t) * 3 ^ r := by
    rw [Nat.mul_add, ← Nat.mul_assoc 4 t (3 ^ r)]
  have h4 : (4 * op114_bx1_Z (m + t * 3 ^ r)) % 3 ^ (r + 1) = (4 * op114_bx1_Z m + (4 * t) * 3 ^ r) % 3 ^ (r + 1) := by
    rw [h4a, h4b]
  constructor
  · intro hq
    have hr := hq r (by omega)
    rw [my49_digit3_congr _ _ (r + 1) r h4 (by omega), sz2_digit_add_pow] at hr
    omega
  · intro hd q hq
    rcases Nat.lt_or_ge q r with hlt | hge
    · have hdigit : digit3 (4 * op114_bx1_Z (m + t * 3 ^ r)) q = digit3 (4 * op114_bx1_Z m) q := by
        rw [my49_digit3_congr _ _ (r + 1) q h4 (by omega), sz2_digit_add_pow_lt (4 * op114_bx1_Z m) (4 * t) r q hlt]
      rw [hdigit]
      exact h q hlt
    · have hqe : q = r := by omega
      rw [hqe, my49_digit3_congr _ _ (r + 1) r h4 (by omega), sz2_digit_add_pow]
      omega

/-- `Z_m ≡ m [MOD 3]`.  LABEL: NEW (BX1 isometry at `L = 1`). -/
-- LABEL: NEW (op114_bx1_Z_isometry)
theorem op114_c3_Z_mod_three (m : Nat) : op114_bx1_Z m % 3 = m % 3 := by
  have h := op114_bx1_Z_isometry 1 m (m % 3)
  have hm : m % 3 ^ 1 = (m % 3) % 3 ^ 1 := by rw [Nat.pow_one, Nat.mod_mod]
  rw [Nat.pow_one] at h
  have h' := h.mpr hm
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h0 | h0 | h0
  · rw [h0] at h' ⊢; exact h'.trans (by decide)
  · rw [h0] at h' ⊢; exact h'.trans (by decide)
  · rw [h0] at h' ⊢; exact h'.trans (by decide)

/-- **THE FIRST TWO ROWS AT ×3+1.**  `Z_(3m+1)` has rows `1, (m + 2) [MOD 3]`; so it is quiet below row 2
iff `m ≢ 0 [MOD 3]`.  LABEL: NEW (op114_c3_Z_three_one + op114_c3_Z_mod_three). -/
-- LABEL: NEW (op114_c3_Z_three_one + op114_c3_Z_mod_three)
theorem op114_c3_three_one_depth_two_A (m : Nat) :
    digit3 (op114_bx1_Z (3 * m + 1)) 0 = 1 ∧ digit3 (op114_bx1_Z (3 * m + 1)) 1 = (m % 3 + 2) % 3 ∧
      (sz2QuietBelow (op114_bx1_Z (3 * m + 1)) 2 ↔ m % 3 ≠ 0) := by
  have h := op114_c3_Z_three_one m
  have hrow0 := op114_c3_digit_three_mul_add_zero (64 * (op114_bx1_Z m * op114_c3_P m) + 2) 1
  have hrow1 := op114_c3_digit_three_mul_add (64 * (op114_bx1_Z m * op114_c3_P m) + 2) 1 1 (by decide) (by decide)
  have hp := op114_c3_rows_perturb_A m 0 (by rw [Nat.pow_zero]; exact Nat.one_dvd m) 0 (by decide)
  have hw : digit3 (64 * (op114_bx1_Z m * op114_c3_P m) + 2) 0 = (op114_bx1_Z m % 3 + 2) % 3 := by
    unfold digit3 at hp ⊢
    simp only [Nat.pow_zero, Nat.div_one] at hp ⊢
    omega
  have hm := op114_c3_Z_mod_three m
  have h1 : digit3 (op114_bx1_Z (3 * m + 1)) 1 = (m % 3 + 2) % 3 := by
    rw [h, hrow1, show (1 : Nat) - 1 = 0 from rfl, hw, hm]
  refine ⟨by rw [h, hrow0]; try rfl, h1, ?_⟩
  constructor
  · intro hq
    have h2 := hq 1 (by decide)
    rw [h1] at h2
    omega
  · intro hm0 q hq
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · rw [h, hrow0]; exact (by decide : (1 : Nat) % 3 ≠ 2)
    · rw [h1]; omega

/-- **THE FIRST TWO ROWS AT ×3+1, B-TREE.**  `4 Z_(3m+1)` has rows `1, m [MOD 3]`; so it is quiet below row 2
iff `m ≢ 2 [MOD 3]` — in particular for every B-survivor `m` at depth 1.  LABEL: NEW (op114_c3_four_Z_three_one). -/
-- LABEL: NEW (op114_c3_four_Z_three_one + op114_c3_Z_mod_three)
theorem op114_c3_three_one_depth_two_B (m : Nat) :
    digit3 (4 * op114_bx1_Z (3 * m + 1)) 0 = 1 ∧ digit3 (4 * op114_bx1_Z (3 * m + 1)) 1 = m % 3 ∧
      (sz2QuietBelow (4 * op114_bx1_Z (3 * m + 1)) 2 ↔ m % 3 ≠ 2) := by
  have h := op114_c3_four_Z_three_one m
  have hrow0 := op114_c3_digit_three_mul_add_zero (4 * (64 * (op114_bx1_Z m * op114_c3_P m) + 2) + 1) 1
  have hrow1 :=
    op114_c3_digit_three_mul_add (4 * (64 * (op114_bx1_Z m * op114_c3_P m) + 2) + 1) 1 1 (by decide) (by decide)
  have hp := op114_c3_rows_perturb_A m 0 (by rw [Nat.pow_zero]; exact Nat.one_dvd m) 0 (by decide)
  have hw : digit3 (4 * (64 * (op114_bx1_Z m * op114_c3_P m) + 2) + 1) 0 = op114_bx1_Z m % 3 := by
    unfold digit3 at hp ⊢
    simp only [Nat.pow_zero, Nat.div_one] at hp ⊢
    omega
  have hm := op114_c3_Z_mod_three m
  have h1 : digit3 (4 * op114_bx1_Z (3 * m + 1)) 1 = m % 3 := by
    rw [h, hrow1, show (1 : Nat) - 1 = 0 from rfl, hw, hm]
  refine ⟨by rw [h, hrow0]; try rfl, h1, ?_⟩
  constructor
  · intro hq
    have h2 := hq 1 (by decide)
    rw [h1] at h2
    omega
  · intro hm0 q hq
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · rw [h, hrow0]; exact (by decide : (1 : Nat) % 3 ≠ 2)
    · rw [h1]; omega

/-! ## 5. THE ×64 AUTOMATON for an arbitrary constant: `W ↦ 64 W + b` -/

/-- The raw coefficient of `64 W + b` at row `p` (rows `p ≥ 3`: `64 = 1 + 9 + 54`). -/
def op114_c3_raw (W p : Nat) : Nat := digit3 W p + digit3 W (p - 2) + 2 * digit3 W (p - 3)

/-- The ×64 carry at row `p` in closed form (the part of `(64 W + b) / 3^p` not carried by the rows of `W`). -/
def op114_c3_c64 (W b p : Nat) : Nat :=
  (64 * W + b) / 3 ^ p - (W / 3 ^ p + W / 3 ^ (p - 2) + 2 * (W / 3 ^ (p - 3)))

/-- `W / 3^k = 3 (W / 3^(k+1)) + digit_k W`.  LABEL: RESTATEMENT of A3 `op114_a3_div_pow` (core arithmetic). -/
-- LABEL: RESTATEMENT of A3 op114_a3_div_pow
theorem op114_c3_div_pow (W k : Nat) : W / 3 ^ k = 3 * (W / 3 ^ (k + 1)) + digit3 W k := by
  have h := Nat.div_add_mod (W / 3 ^ k) 3
  have hdd : W / 3 ^ k / 3 = W / 3 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  rw [hdd] at h
  unfold digit3
  omega

/-- **THE ×64 CARRY, CLOSED FORM, ANY CONSTANT.**  For `p ≥ 3` and every `b`:
`(64 W + b) / 3^p = c_p + (W / 3^p + W / 3^(p-2) + 2 W / 3^(p-3))`.
LABEL: RESTATEMENT of A3 `op114_a3_c64_div`, generalised from `b = 7` to arbitrary `b`. -/
-- LABEL: RESTATEMENT of A3 op114_a3_c64_div (generalised to arbitrary b)
theorem op114_c3_c64_div (W b p : Nat) (hp : 3 ≤ p) :
    (64 * W + b) / 3 ^ p = op114_c3_c64 W b p + (W / 3 ^ p + W / 3 ^ (p - 2) + 2 * (W / 3 ^ (p - 3))) := by
  have h1 : 3 ^ p * (W / 3 ^ p) = W - W % 3 ^ p := Nat.eq_sub_of_add_eq (Nat.div_add_mod W (3 ^ p))
  have h2 : 3 ^ (p - 2) * (W / 3 ^ (p - 2)) = W - W % 3 ^ (p - 2) :=
    Nat.eq_sub_of_add_eq (Nat.div_add_mod W (3 ^ (p - 2)))
  have h3 : 3 ^ (p - 3) * (W / 3 ^ (p - 3)) = W - W % 3 ^ (p - 3) :=
    Nat.eq_sub_of_add_eq (Nat.div_add_mod W (3 ^ (p - 3)))
  have e2' : 3 ^ ((p - 2) + 2) = 3 ^ (p - 2) * 3 ^ 2 := Nat.pow_add _ _ _
  have e3' : 3 ^ ((p - 3) + 3) = 3 ^ (p - 3) * 3 ^ 3 := Nat.pow_add _ _ _
  rw [show (p - 2) + 2 = p by omega] at e2'
  rw [show (p - 3) + 3 = p by omega] at e3'
  have hp2 : 3 ^ p = 9 * 3 ^ (p - 2) := by rw [Nat.mul_comm]; exact e2'
  have hp3 : 3 ^ p = 27 * 3 ^ (p - 3) := by rw [Nat.mul_comm]; exact e3'
  have e2 : 3 ^ p * (W / 3 ^ (p - 2)) = 9 * (W - W % 3 ^ (p - 2)) := by rw [hp2, Nat.mul_assoc, h2]
  have e3' : 3 ^ p * (W / 3 ^ (p - 3)) = 27 * (W - W % 3 ^ (p - 3)) := by rw [hp3, Nat.mul_assoc, h3]
  have e3 : 3 ^ p * (2 * (W / 3 ^ (p - 3))) = 54 * (W - W % 3 ^ (p - 3)) := by
    rw [Nat.mul_left_comm, e3']
    omega
  have key : 3 ^ p * (W / 3 ^ p + W / 3 ^ (p - 2) + 2 * (W / 3 ^ (p - 3))) ≤ 64 * W + b := by
    rw [Nat.mul_add, Nat.mul_add, h1, e2, e3]
    omega
  have hle : W / 3 ^ p + W / 3 ^ (p - 2) + 2 * (W / 3 ^ (p - 3)) ≤ (64 * W + b) / 3 ^ p :=
    (Nat.le_div_iff_mul_le (op114_my11_pow3_pos p)).mpr (by rw [Nat.mul_comm] at key; exact key)
  unfold op114_c3_c64
  omega

/-- **THE ×64 DIGIT LAW, ANY CONSTANT.**  For `p ≥ 3` and every `b`:
`digit_p (64 W + b) = (c_p + d_p + d_(p-2) + 2 d_(p-3)) [MOD 3]`.
LABEL: RESTATEMENT of A3 `op114_a3_x64_digit`, generalised to arbitrary `b` (arbitrary input `W`). -/
-- LABEL: RESTATEMENT of A3 op114_a3_x64_digit (generalised to arbitrary b)
theorem op114_c3_x64_digit (W b p : Nat) (hp : 3 ≤ p) :
    digit3 (64 * W + b) p = (op114_c3_c64 W b p + op114_c3_raw W p) % 3 := by
  unfold digit3 op114_c3_raw
  rw [op114_c3_c64_div W b p hp, op114_c3_div_pow W p, op114_c3_div_pow W (p - 2), op114_c3_div_pow W (p - 3)]
  omega

/-- **THE ×64 CARRY LAW, ANY CONSTANT.**  For `p ≥ 3` and every `b`:
`c_(p+1) = (c_p + d_p + d_(p-2) + 2 d_(p-3)) / 3`.
LABEL: RESTATEMENT of A3 `op114_a3_x64_carry`, generalised to arbitrary `b`. -/
-- LABEL: RESTATEMENT of A3 op114_a3_x64_carry (generalised to arbitrary b)
theorem op114_c3_x64_carry (W b p : Nat) (hp : 3 ≤ p) :
    op114_c3_c64 W b (p + 1) = (op114_c3_c64 W b p + op114_c3_raw W p) / 3 := by
  have hdiv : (64 * W + b) / 3 ^ (p + 1) = ((64 * W + b) / 3 ^ p) / 3 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have h := op114_c3_c64_div W b p hp
  have h' := op114_c3_c64_div W b (p + 1) (by omega)
  rw [op114_c3_div_pow W p, op114_c3_div_pow W (p - 2), op114_c3_div_pow W (p - 3),
    show p - 2 + 1 = p - 1 by omega, show p - 3 + 1 = p - 2 by omega] at h
  rw [show p + 1 - 2 = p - 1 by omega, show p + 1 - 3 = p - 2 by omega] at h'
  unfold op114_c3_raw
  omega

/-- **THE CARRY STATES OF THE ×64 AUTOMATON ARE `{0, 1, 2, 3}`** for every input `W` and every constant `b < 27`
(and `c_3 ≤ 2`; `c_3 ≤ 1` for `b ≤ 7`, as in A3).  LABEL: RESTATEMENT of A3 `op114_a3_c64_lt_four`, generalised. -/
-- LABEL: RESTATEMENT of A3 op114_a3_c64_lt_four (generalised to arbitrary b < 27)
theorem op114_c3_c64_lt_four (W b : Nat) (hb : b < 27) : ∀ p, op114_c3_c64 W b (p + 3) < 4 := by
  have h3 := op114_c3_c64_div W b 3 (by decide)
  rw [show (3 : Nat) ^ (3 - 2) = 3 from rfl, show (3 : Nat) ^ (3 - 3) = 1 from rfl, Nat.div_one,
    show (3 : Nat) ^ 3 = 27 from rfl] at h3
  have dm1 := Nat.div_add_mod (64 * W + b) 27
  have dm2 := Nat.div_add_mod W 27
  have dm3 := Nat.div_add_mod W 3
  have b1 : (64 * W + b) % 27 < 27 := Nat.mod_lt _ (by decide)
  have b2 : W % 27 < 27 := Nat.mod_lt _ (by decide)
  have b3 : W % 3 < 3 := Nat.mod_lt _ (by decide)
  have base : op114_c3_c64 W b 3 ≤ 2 := by omega
  intro p
  induction p with
  | zero =>
      have h1 : op114_c3_c64 W b (0 + 3) ≤ 2 := by simpa using base
      omega
  | succ p ih =>
      have hr : op114_c3_raw W (p + 3) ≤ 8 := by
        unfold op114_c3_raw
        have a := op114_pf_digit3_lt_three W (p + 3)
        have b := op114_pf_digit3_lt_three W (p + 3 - 2)
        have c := op114_pf_digit3_lt_three W (p + 3 - 3)
        omega
      show op114_c3_c64 W b (p + 3 + 1) < 4
      rw [op114_c3_x64_carry W b (p + 3) (by omega)]
      omega

/-! ## 6. THE CHAIN `1, 4, 13, 40, 121, …`: the minus-half path `(3^r − 1) / 2` -/

/-- `R n = 1 + 3 + … + 3^(n-1)`, so `2 R n + 1 = 3^n`: the all-ones word of length `n` (ternary), the `n`-th
element of the chain `1, 4, 13, 40, 121, …` (`R (n+1) = 3 R n + 1`).  LABEL: RESTATEMENT of B1 `op114_b1_R`. -/
def op114_c3_R : Nat → Nat
  | 0 => 0
  | n + 1 => 3 * op114_c3_R n + 1

/-- `S r = 1 + 9 + … + 9^(r-1)`, so `8 S r + 1 = 9^r`: the representative of `−1/8` (trits `1, 0, 1, 0, …`).
LABEL: RESTATEMENT of B1 `op114_b1_S`. -/
def op114_c3_S : Nat → Nat
  | 0 => 0
  | r + 1 => 9 * op114_c3_S r + 1

/-- **THE CHAIN IS THE ORBIT OF `1` UNDER `m ↦ 3m + 1`**, and `R n = (3^n − 1) / 2`.
LABEL: RESTATEMENT of B1 `op114_b1_R_closed` (B1: `2 R n + 1 = 3^n`). -/
-- LABEL: RESTATEMENT of B1 op114_b1_R_closed
theorem op114_c3_R_closed (n : Nat) : 2 * op114_c3_R n + 1 = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show 2 * (3 * op114_c3_R n + 1) + 1 = 3 ^ (n + 1)
      calc 2 * (3 * op114_c3_R n + 1) + 1 = 3 * (2 * op114_c3_R n + 1) := by omega
        _ = 3 * 3 ^ n := by rw [ih]
        _ = 3 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm (3 ^ n) 3]

/-- `R n = (3^n − 1) / 2`: the chain is `(3^n − 1) / 2`.  LABEL: NEW (op114_c3_R_closed). -/
-- LABEL: NEW (op114_c3_R_closed)
theorem op114_c3_R_eq_div (n : Nat) : (3 ^ n - 1) / 2 = op114_c3_R n := by
  have h := op114_c3_R_closed n
  have hpos : 0 < 3 ^ n := op114_my11_pow3_pos n
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : (0 : Nat) < 2)]

/-- The chain step `R (r + 1) = 3 R r + 1` (definitional).  LABEL: RESTATEMENT of B1 `op114_b1_R_succ`. -/
-- LABEL: RESTATEMENT of B1 op114_b1_R_succ
theorem op114_c3_R_succ (r : Nat) : op114_c3_R (r + 1) = 3 * op114_c3_R r + 1 := rfl

/-- `8 S r + 1 = 9^r`.  LABEL: RESTATEMENT of B1 `op114_b1_S_closed`. -/
-- LABEL: RESTATEMENT of B1 op114_b1_S_closed
theorem op114_c3_S_closed (r : Nat) : 8 * op114_c3_S r + 1 = 9 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      show 8 * (9 * op114_c3_S r + 1) + 1 = 9 ^ (r + 1)
      rw [Nat.pow_succ, Nat.mul_comm (9 ^ r) 9]
      calc 8 * (9 * op114_c3_S r + 1) + 1 = 9 * (8 * op114_c3_S r + 1) := by omega
        _ = 9 * 9 ^ r := by rw [ih]

/-- `4 S r = R (2 r)`: four times the representative of `−1/8` is the all-ones word of length `2r` (`−1/2`).
LABEL: RESTATEMENT of B1 `op114_b1_four_S`. -/
-- LABEL: RESTATEMENT of B1 op114_b1_four_S
theorem op114_c3_four_S (r : Nat) : 4 * op114_c3_S r = op114_c3_R (2 * r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have h2r : 2 * (r + 1) = 2 * r + 2 := by omega
      rw [h2r]
      have e1 : op114_c3_R (2 * r + 2) = 3 * op114_c3_R (2 * r + 1) + 1 := rfl
      have e2 : op114_c3_R (2 * r + 1) = 3 * op114_c3_R (2 * r) + 1 := rfl
      have hS : op114_c3_S (r + 1) = 9 * op114_c3_S r + 1 := rfl
      rw [e1, e2, hS, ← ih]
      omega

/-- **THE ALL-ONES WORD**: every row below `n` of `R n` is `1`.  LABEL: RESTATEMENT of B1 `op114_b1_R_digits`. -/
-- LABEL: RESTATEMENT of B1 op114_b1_R_digits
theorem op114_c3_R_digits (n : Nat) : ∀ q, q < n → digit3 (op114_c3_R n) q = 1 := by
  induction n with
  | zero => intro q hq; omega
  | succ n ih =>
      have hR : op114_c3_R (n + 1) = 3 * op114_c3_R n + 1 := rfl
      intro q hq
      rcases Nat.eq_zero_or_pos q with h0 | hpos
      · rw [h0, hR, op114_c3_digit_three_mul_add_zero]; try rfl
      · have hq' : q = (q - 1) + 1 := by omega
        rw [hq', hR, op114_c3_digit_three_mul_add _ 1 ((q - 1) + 1) (by decide) (by omega), Nat.add_sub_cancel]
        exact ih (q - 1) (by omega)

/-- **THE TRITS OF `−1/8`**: row `q` of `S r` is `1` if `q` is even and `0` if `q` is odd, for `q < 2r`.
LABEL: RESTATEMENT of B1 `op114_b1_S_digits`. -/
-- LABEL: RESTATEMENT of B1 op114_b1_S_digits
theorem op114_c3_S_digits (r : Nat) : ∀ q, q < 2 * r → digit3 (op114_c3_S r) q = if q % 2 = 0 then 1 else 0 := by
  induction r with
  | zero => intro q hq; omega
  | succ r ih =>
      have hrows := op114_bx1_rows_one_add_nine (op114_c3_S r)
      have hS : op114_c3_S (r + 1) = 1 + 9 * op114_c3_S r := by
        show 9 * op114_c3_S r + 1 = 1 + 9 * op114_c3_S r
        omega
      intro q hq
      rw [hS]
      rcases Nat.eq_zero_or_pos q with h0 | hpos
      · rw [h0, hrows.1]
        try rfl
      · rcases Nat.eq_zero_or_pos (q - 1) with h1 | hpos1
        · have : q = 1 := by omega
          subst this
          rw [hrows.2.1]
          try rfl
        · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
          rw [hrows.2.2, ih q' (by omega)]
          have : (q' + 2) % 2 = q' % 2 := by omega
          rw [this]

/-- `2 ∣ 3^r − 1`.  LABEL: RESTATEMENT of A4 `op114_a4_odd_pow_three` (core arithmetic). -/
-- LABEL: RESTATEMENT of A4 op114_a4_odd_pow_three
theorem op114_c3_odd_pow_three (r : Nat) : 2 ∣ 3 ^ r - 1 := by
  induction r with
  | zero => decide
  | succ k ihk =>
      rw [Nat.pow_succ]
      generalize hP : 3 ^ k = P at ihk ⊢
      omega

/-- `(y + 2) ((y + 1) y + 1) = (y + 1)^3 + 1`.  LABEL: RESTATEMENT of A4 `op114_a4_cubic` (core arithmetic). -/
-- LABEL: RESTATEMENT of A4 op114_a4_cubic
theorem op114_c3_cubic (y : Nat) : (y + 2) * ((y + 1) * y + 1) = (y + 1) ^ 3 + 1 := by
  have h : (y + 1) ^ 3 = (y + 1) * (y + 1) * (y + 1) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [h]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]
  omega

/-- `2^(2n+1) ≡ 2 [MOD 3]`.  LABEL: RESTATEMENT of A4 (inside `op114_a4_pow_two_pow_three_dvd`). -/
-- LABEL: RESTATEMENT of A4 op114_a4_pow_two_pow_three_dvd (inner induction)
theorem op114_c3_two_pow_odd (n : Nat) : 2 ^ (2 * n + 1) % 3 = 2 := by
  induction n with
  | zero => decide
  | succ k ihk =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, Nat.pow_add, Nat.mul_mod, ihk]
      try rfl

/-- An associative-commutative rearrangement (core arithmetic).  LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem op114_c3_ac4 (a u b v : Nat) : (a * u) * (b * v) = (a * b) * (u * v) := by
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- **THE REFINED LIFT-THE-EXPONENT FACT.**  For every `r`: `2^(3^(r+1)) + 1 = 3^(r+2) · w` with `w ≡ 1 [MOD 3]`.
(A4 proves the divisibility; the unit `w ≡ 1 [MOD 3]` is what fixes row `r` of the chain.)
LABEL: NEW (A4 `op114_a4_pow_two_pow_three_dvd` refined: the quotient is `≡ 1 [MOD 3]`). -/
-- LABEL: NEW (refinement of A4 op114_a4_pow_two_pow_three_dvd)
theorem op114_c3_two_pow_dvd (r : Nat) :
    ∃ w, 2 ^ (3 ^ (r + 1)) + 1 = 3 ^ (r + 2) * w ∧ w % 3 = 1 := by
  induction r with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ r ih =>
      obtain ⟨u, hu, hu3⟩ := ih
      have hpos : 0 < 3 ^ (r + 1) := op114_my11_pow3_pos (r + 1)
      have hk : 3 ^ (r + 1) = 2 * ((3 ^ (r + 1) - 1) / 2) + 1 := by
        rw [Nat.mul_div_cancel' (op114_c3_odd_pow_three (r + 1)), Nat.sub_add_cancel hpos]
      have hodd : 2 ^ (3 ^ (r + 1)) % 3 = 2 := by
        rw [hk]; exact op114_c3_two_pow_odd ((3 ^ (r + 1) - 1) / 2)
      obtain ⟨x, hx⟩ : ∃ x, 2 ^ (3 ^ (r + 1)) = x := ⟨_, rfl⟩
      rw [hx] at hodd
      obtain ⟨k, hk2⟩ : ∃ k, x = 3 * k + 2 := ⟨x / 3, by omega⟩
      have hy : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      obtain ⟨y, hy⟩ := hy
      have hcub : x ^ 3 + 1 = (x + 1) * (x * (x - 1) + 1) := by
        rw [hy, show y + 1 + 1 = y + 2 from rfl, Nat.add_sub_cancel]
        exact (op114_c3_cubic y).symm
      have hv : x * (x - 1) + 1 = 3 * (3 * k * k + 3 * k + 1) := by
        rw [hk2, show 3 * k + 2 - 1 = 3 * k + 1 by omega]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
        rw [Nat.mul_mul_mul_comm 3 k 3 k, Nat.mul_assoc 3 k k]
        omega
      have hu' : x + 1 = 3 ^ (r + 2) * u := by rw [← hx]; exact hu
      have hexp : 2 ^ (3 ^ (r + 1 + 1)) = x ^ 3 := by rw [Nat.pow_succ, Nat.pow_mul, hx]
      have hp3 : 3 ^ (r + 2) * 3 = 3 ^ (r + 3) := by rw [← Nat.pow_succ]; try rfl
      refine ⟨u * (3 * k * k + 3 * k + 1), ?_, ?_⟩
      · rw [hexp]
        rw [hcub]
        rw [hv]
        rw [hu']
        rw [op114_c3_ac4 (3 ^ (r + 2)) u 3 (3 * k * k + 3 * k + 1), ← hp3]
        try rfl
      · rw [Nat.mul_mod, hu3]
        have hV : (3 * k * k + 3 * k + 1) % 3 = 1 := by rw [Nat.mul_assoc 3 k k]; omega
        rw [hV]
        skip

/-- If `a ≡ 2 [MOD 3]` and `3 ∣ a b`, then `3 ∣ b`.  LABEL: RESTATEMENT of B1 `op114_b1_three_dvd_right`. -/
-- LABEL: RESTATEMENT of B1 op114_b1_three_dvd_right
theorem op114_c3_three_dvd_right (a b : Nat) (ha : a % 3 = 2) (h : 3 ∣ a * b) : 3 ∣ b := by
  have hm : (a * b) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod, ha] at hm
  have hb := Nat.mod_lt b (show (0 : Nat) < 3 from by decide)
  rcases Nat.eq_zero_or_pos (b % 3) with h0 | hpos
  · exact Nat.dvd_of_mod_eq_zero h0
  · omega

/-- The power version: if `a ≡ 2 [MOD 3]` and `3^(N+1) ∣ a b`, then `3^(N+1) ∣ b`.
LABEL: RESTATEMENT of B1 `op114_b1_three_pow_dvd_right`. -/
-- LABEL: RESTATEMENT of B1 op114_b1_three_pow_dvd_right
theorem op114_c3_three_pow_dvd_right (N : Nat) (a b : Nat) (ha : a % 3 = 2) (h : 3 ^ (N + 1) ∣ a * b) :
    3 ^ (N + 1) ∣ b := by
  induction N with
  | zero =>
      have h3 : 3 ∣ a * b := by simpa only [Nat.zero_add, Nat.pow_one] using h
      simpa only [Nat.zero_add, Nat.pow_one] using op114_c3_three_dvd_right a b ha h3
  | succ N ih =>
      have hN : 3 ^ (N + 1) ∣ a * b := by
        obtain ⟨k, hk⟩ := h
        refine ⟨3 * k, ?_⟩
        rw [show 3 ^ (N + 1) * (3 * k) = 3 ^ (N + 2) * k from by
          rw [show (3 : Nat) ^ (N + 2) = 3 ^ (N + 1) * 3 from Nat.pow_succ 3 (N + 1)]; ac_rfl]
        simpa only [Nat.add_assoc, show (1 : Nat) + 1 = 2 from rfl] using hk
      have hb := ih hN
      obtain ⟨c, hc⟩ := hb
      have hcan : 3 ^ (N + 2) ∣ 3 ^ (N + 1) * (a * c) := by
        rw [← show a * b = 3 ^ (N + 1) * (a * c) from by rw [hc]; ac_rfl]
        exact h
      have hdiv := Nat.dvd_of_mul_dvd_mul_left (show 0 < 3 ^ (N + 1) from Nat.pow_pos (by decide)) hcan
      have hc3 : 3 ∣ c := op114_c3_three_dvd_right a c ha hdiv
      obtain ⟨d, hd⟩ := hc3
      subst hc
      subst hd
      have heq : 3 ^ (N + 1) * (3 * d) = 3 ^ (N + 2) * d := by
        rw [show (3 : Nat) ^ (N + 2) = 3 ^ (N + 1) * 3 from Nat.pow_succ 3 (N + 1)]
        ac_rfl
      rw [heq]
      exact Nat.dvd_mul_right (3 ^ (N + 2)) d

/-- **THE MINUS-HALF PATH** (A4's theorem, with the unit): for every `r ≥ 1`, `8 Z_(R r) + 1 = 3^r · w` with
`w ≡ 1 [MOD 3]`; in particular `3^r ∣ 8 Z_(R r) + 1`, i.e. `Z_(R r) ≡ −1/8 [MOD 3^r]`.
LABEL: RESTATEMENT of A4 `op114_a4_minus_half_path` (refined: the quotient is a unit `≡ 1 [MOD 3]`). -/
-- LABEL: RESTATEMENT of A4 op114_a4_minus_half_path (refined)
theorem op114_c3_minus_half (r : Nat) :
    ∃ w, 8 * op114_bx1_Z (op114_c3_R r) + 1 = 3 ^ r * w ∧ w % 3 = 1 := by
  obtain ⟨w, hw, hw3⟩ := op114_c3_two_pow_dvd r
  have hR : 2 * op114_c3_R r + 1 = 3 ^ r := op114_c3_R_closed r
  have hexp : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
  have hp2 : 3 ^ (r + 2) = 9 * 3 ^ r := by
    rw [show r + 2 = r + 1 + 1 from rfl, Nat.pow_succ, hexp]
    omega
  have e : 3 * 3 ^ r = 6 * op114_c3_R r + 3 := by rw [← hR]; omega
  have hkey : 2 ^ (3 ^ (r + 1)) = 8 * 64 ^ (op114_c3_R r) := by
    rw [hexp, e, Nat.pow_add, Nat.mul_comm (2 ^ (6 * op114_c3_R r)) (2 ^ (3 : Nat)), Nat.pow_mul]
    try rw [show (2 : Nat) ^ 3 = 8 by decide, show (2 : Nat) ^ 6 = 64 by decide]
  rw [hkey, ← op114_bx1_Z_pow, hp2, Nat.mul_assoc 9 (3 ^ r) w] at hw
  refine ⟨w, ?_, hw3⟩
  apply Nat.mul_right_cancel (show (0 : Nat) < 9 by decide)
  omega

/-! ## 7. THE CHAIN IN THE TWO TREES: depth, the row-`r` digit, and where `m ↦ 3m + 1` preserves survival -/

/-- A divisibility `3^n ∣ a x + c` passes to the residue `x % 3^n`.  LABEL: NEW (core arithmetic). -/
-- LABEL: NEW (core arithmetic)
theorem op114_c3_dvd_mod (n a c x : Nat) (h : 3 ^ n ∣ a * x + c) : 3 ^ n ∣ a * (x % 3 ^ n) + c := by
  apply Nat.dvd_of_mod_eq_zero
  have hs := Nat.mod_add_div x (3 ^ n)
  have heq : a * (x % 3 ^ n + 3 ^ n * (x / 3 ^ n)) + c = a * (x % 3 ^ n) + c + a * (x / 3 ^ n) * 3 ^ n := by
    rw [Nat.mul_add, Nat.mul_comm (3 ^ n) (x / 3 ^ n), ← Nat.mul_assoc a (x / 3 ^ n) (3 ^ n)]
    omega
  rw [hs] at heq
  calc (a * (x % 3 ^ n) + c) % 3 ^ n = (a * (x % 3 ^ n) + c + a * (x / 3 ^ n) * 3 ^ n) % 3 ^ n := by
          rw [Nat.add_mul_mod_self_right]
    _ = (a * x + c) % 3 ^ n := by rw [heq]
    _ = 0 := Nat.mod_eq_zero_of_dvd h

/-- One direction of the cancellation (residue form), for `x ≤ y`.  LABEL: NEW (B1 `op114_c3_three_pow_dvd_right`). -/
-- LABEL: NEW (op114_c3_three_pow_dvd_right)
theorem op114_c3_eq_of_dvd_le (n a c x y : Nat) (ha : a % 3 = 2) (hx : 3 ^ n ∣ a * x + c) (hy : 3 ^ n ∣ a * y + c)
    (hxy : x ≤ y) (hylt : y < 3 ^ n) : x = y := by
  have hpos : 0 < 3 ^ n := op114_my11_pow3_pos n
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  have hle : a * x ≤ a * y := Nat.mul_le_mul_left a hxy
  have hpq : p ≤ q := Nat.le_of_mul_le_mul_left (by omega) hpos
  have hd : 3 ^ n ∣ a * (y - x) := by
    refine ⟨q - p, ?_⟩
    rw [Nat.mul_sub (3 ^ n) q p, Nat.mul_sub a y x]
    omega
  have hd' : 3 ^ n ∣ y - x := by
    rcases Nat.eq_zero_or_pos n with h0 | hnpos
    · rw [h0, Nat.pow_zero]; exact Nat.one_dvd _
    · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
      exact op114_c3_three_pow_dvd_right N a (y - x) ha hd
  have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd' (by omega)
  omega

/-- **THE CANCELLATION LEMMA (RESIDUE FORM).**  If `a ≡ 2 [MOD 3]`, `3^n ∣ a x + c`, `3^n ∣ a y + c` and
`x, y < 3^n`, then `x = y`.  LABEL: NEW (B1 `op114_c3_three_pow_dvd_right`). -/
-- LABEL: NEW (op114_c3_three_pow_dvd_right)
theorem op114_c3_eq_of_dvd (n a c x y : Nat) (ha : a % 3 = 2) (hx : 3 ^ n ∣ a * x + c) (hy : 3 ^ n ∣ a * y + c)
    (hxlt : x < 3 ^ n) (hylt : y < 3 ^ n) : x = y := by
  rcases Nat.lt_or_ge x y with hlt | hge
  · exact op114_c3_eq_of_dvd_le n a c x y ha hx hy (by omega) hylt
  · exact (op114_c3_eq_of_dvd_le n a c y x ha hy hx hge hxlt).symm

/-- **(d) THE MINUS-HALF PATH IS AN INFINITE PATH OF BOTH TREES.**  For every `r ≥ 1` the chain element
`R r = (3^r − 1) / 2` is a survivor of the A-tree and of the B-tree at depth `r`: `Z_(R r)` has trits
`1, 0, 1, 0, …` and `4 Z_(R r)` has trits `1, 1, 1, …` below row `r`.  (This is the corollary that
A4's `A4MinusHalfPath.lean` left open — there it was known only for `r ∈ {3, 4, 5, 6}`, by computation.)
LABEL: NEW (op114_c3_minus_half + op114_c3_eq_of_dvd + the digit laws of `S` and `R`). -/
-- LABEL: NEW (op114_c3_minus_half + op114_c3_eq_of_dvd + op114_c3_S_digits + op114_c3_R_digits)
theorem op114_c3_chain_quiet (r : Nat) (hr : 1 ≤ r) :
    sz2QuietBelow (op114_bx1_Z (op114_c3_R r)) r ∧ sz2QuietBelow (4 * op114_bx1_Z (op114_c3_R r)) r := by
  obtain ⟨w, hw, hw3⟩ := op114_c3_minus_half r
  have hpos : 0 < 3 ^ r := op114_my11_pow3_pos r
  have hS : 3 ^ r ∣ 8 * op114_c3_S r + 1 := by
    rw [op114_c3_S_closed]
    have h9 : (9 : Nat) ^ r = 3 ^ (2 * r) := by rw [show (9 : Nat) = 3 ^ 2 from rfl, ← Nat.pow_mul]
    rw [h9]
    exact Nat.pow_dvd_pow 3 (by omega : r ≤ 2 * r)
  have hz := op114_c3_dvd_mod r 8 1 (op114_bx1_Z (op114_c3_R r)) ⟨w, hw⟩
  have hs := op114_c3_dvd_mod r 8 1 (op114_c3_S r) hS
  have hlt1 : op114_bx1_Z (op114_c3_R r) % 3 ^ r < 3 ^ r := Nat.mod_lt _ hpos
  have hlt2 : op114_c3_S r % 3 ^ r < 3 ^ r := Nat.mod_lt _ hpos
  have heq : op114_bx1_Z (op114_c3_R r) % 3 ^ r = op114_c3_S r % 3 ^ r :=
    op114_c3_eq_of_dvd r 8 1 _ _ (by decide) hz hs hlt1 hlt2
  have heq4 : (4 * op114_bx1_Z (op114_c3_R r)) % 3 ^ r = (4 * op114_c3_S r) % 3 ^ r := by
    rw [Nat.mul_mod 4 (op114_bx1_Z (op114_c3_R r)) (3 ^ r), Nat.mul_mod 4 (op114_c3_S r) (3 ^ r), heq]
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [my49_digit3_congr _ _ r q heq hq, op114_c3_S_digits r q (by omega)]
    split <;> decide
  · rw [my49_digit3_congr _ _ r q heq4 hq, op114_c3_four_S, op114_c3_R_digits (2 * r) q (by omega)]
    exact (by decide : (1 : Nat) ≠ 2)

/-- **THE ROW `r` OF THE CHAIN ELEMENT.**  For `r ≥ 1`: row `r` of `Z_(R r)` is `2` if `r` is odd and `0` if
`r` is even; row `r` of `4 Z_(R r)` is `0`.
LABEL: NEW (op114_c3_minus_half with the unit `≡ 1 [MOD 3]` + op114_c3_eq_of_dvd at modulus `3^(r+1)`). -/
-- LABEL: NEW (op114_c3_minus_half + op114_c3_eq_of_dvd + sz2_digit_add_pow)
theorem op114_c3_chain_row (r : Nat) (hr : 1 ≤ r) :
    digit3 (op114_bx1_Z (op114_c3_R r)) r = (if r % 2 = 0 then 0 else 2) ∧
      digit3 (4 * op114_bx1_Z (op114_c3_R r)) r = 0 := by
  obtain ⟨w, hw, hw3⟩ := op114_c3_minus_half r
  obtain ⟨k, hk⟩ : ∃ k, w = 1 + 3 * k := ⟨(w - 1) / 3, by omega⟩
  have hpow : 3 ^ r * 3 = 3 ^ (r + 1) := Nat.pow_succ 3 r
  have hpm : 3 * 3 ^ r = 3 ^ (r + 1) := by rw [← hpow]; omega
  have hZ : 8 * op114_bx1_Z (op114_c3_R r) + 1 = 3 ^ r + 3 ^ (r + 1) * k := by
    rw [hw, hk, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc (3 ^ r) 3 k, hpow]
  have h1 : 3 ^ r = 3 ^ (r - 1 + 1) := by congr 1; omega
  rw [Nat.pow_succ, Nat.mul_comm] at h1
  have hJ : 3 ^ r + 16 = 1 + 3 * (3 ^ (r - 1) + 5) := by
    rw [h1]; omega
  obtain ⟨j, hj⟩ : ∃ j, 8 * (op114_c3_S r + 2 * 3 ^ r) + 1 = 3 ^ r + 3 ^ (r + 1) * j := by
    refine ⟨3 ^ (r - 1) + 5, ?_⟩
    have h9 : (9 : Nat) ^ r = 3 ^ r * 3 ^ r := by
      rw [show (9 : Nat) = 3 ^ 2 from rfl, ← Nat.pow_mul, Nat.two_mul, Nat.pow_add]
    have e1 : 8 * (op114_c3_S r + 2 * 3 ^ r) + 1 = (8 * op114_c3_S r + 1) + 16 * 3 ^ r := by omega
    have e2 : 3 ^ r * 3 ^ r + 16 * 3 ^ r = 3 ^ r * (3 ^ r + 16) := by rw [Nat.mul_add]; omega
    rw [e1, op114_c3_S_closed r, h9, e2, hJ, Nat.mul_add, Nat.mul_one,
      ← Nat.mul_assoc (3 ^ r) 3 (3 ^ (r - 1) + 5), hpow]
  have hC1 : 3 ^ (r + 1) ∣ 8 * op114_bx1_Z (op114_c3_R r) + (1 + 2 * 3 ^ r) := by
    refine ⟨k + 1, ?_⟩
    rw [Nat.mul_add (3 ^ (r + 1)) k 1, Nat.mul_one (3 ^ (r + 1))]
    omega
  have hC2 : 3 ^ (r + 1) ∣ 8 * (op114_c3_S r + 2 * 3 ^ r) + (1 + 2 * 3 ^ r) := by
    refine ⟨j + 1, ?_⟩
    rw [Nat.mul_add (3 ^ (r + 1)) j 1, Nat.mul_one (3 ^ (r + 1))]
    omega
  have hpos : 0 < 3 ^ (r + 1) := op114_my11_pow3_pos (r + 1)
  have hx := op114_c3_dvd_mod (r + 1) 8 (1 + 2 * 3 ^ r) (op114_bx1_Z (op114_c3_R r)) hC1
  have hy := op114_c3_dvd_mod (r + 1) 8 (1 + 2 * 3 ^ r) (op114_c3_S r + 2 * 3 ^ r) hC2
  have hlt1 : op114_bx1_Z (op114_c3_R r) % 3 ^ (r + 1) < 3 ^ (r + 1) := Nat.mod_lt _ hpos
  have hlt2 : (op114_c3_S r + 2 * 3 ^ r) % 3 ^ (r + 1) < 3 ^ (r + 1) := Nat.mod_lt _ hpos
  have heq : op114_bx1_Z (op114_c3_R r) % 3 ^ (r + 1) = (op114_c3_S r + 2 * 3 ^ r) % 3 ^ (r + 1) :=
    op114_c3_eq_of_dvd (r + 1) 8 (1 + 2 * 3 ^ r) _ _ (by decide) hx hy hlt1 hlt2
  have heq4 : (4 * op114_bx1_Z (op114_c3_R r)) % 3 ^ (r + 1) =
      (4 * (op114_c3_S r + 2 * 3 ^ r)) % 3 ^ (r + 1) := by
    rw [Nat.mul_mod 4 (op114_bx1_Z (op114_c3_R r)) (3 ^ (r + 1)),
      Nat.mul_mod 4 (op114_c3_S r + 2 * 3 ^ r) (3 ^ (r + 1)), heq]
  have hSd : digit3 (op114_c3_S r) r = if r % 2 = 0 then 1 else 0 := op114_c3_S_digits r r (by omega)
  constructor
  · rw [my49_digit3_congr _ _ (r + 1) r heq (by omega), sz2_digit_add_pow, hSd]
    split <;> decide
  · rw [my49_digit3_congr _ _ (r + 1) r heq4 (by omega),
      show 4 * (op114_c3_S r + 2 * 3 ^ r) = 4 * op114_c3_S r + 8 * 3 ^ r by rw [Nat.mul_add]; omega,
      sz2_digit_add_pow, op114_c3_four_S, op114_c3_R_digits (2 * r) r (by omega)]
    try rfl

/-- **THE CLASS FORM OF THE A-TREE** (the constant on the left).  LABEL: NEW (op114_c3_class_A). -/
-- LABEL: NEW (op114_c3_class_A)
theorem op114_c3_class_A' (m k r : Nat) :
    sz2QuietBelow (op114_bx1_Z (m + 3 ^ r * k)) r ↔ sz2QuietBelow (op114_bx1_Z m) r := by
  rw [Nat.mul_comm]
  exact op114_c3_class_A m k r

/-- **THE EXACT DEPTH OF THE CHAIN ELEMENTS.**  (i) `4 Z_(R r)` survives depth `r + 1` for every `r ≥ 1`;
(ii) `Z_(R r)` survives depth `r + 1` when `r` is even; (iii) `Z_(R r)` has a digit 2 at row `r` when `r` is odd,
so its A-depth is exactly `r`.  (The depth beyond row `r + 1` is NOT computed here: by exact search it is
`r + 4` for even `r ≥ 4` and for `4 Z_(R r)` with odd `r ≥ 3` — EVIDENCE only, see the report.)
LABEL: NEW (op114_c3_chain_quiet + op114_c3_chain_row). -/
-- LABEL: NEW (op114_c3_chain_quiet + op114_c3_chain_row)
theorem op114_c3_chain_depth (r : Nat) (hr : 1 ≤ r) :
    sz2QuietBelow (4 * op114_bx1_Z (op114_c3_R r)) (r + 1) ∧
      (r % 2 = 0 → sz2QuietBelow (op114_bx1_Z (op114_c3_R r)) (r + 1)) ∧
      (r % 2 = 1 → digit3 (op114_bx1_Z (op114_c3_R r)) r = 2) := by
  obtain ⟨hA, hB⟩ := op114_c3_chain_quiet r hr
  obtain ⟨hrow, hrow4⟩ := op114_c3_chain_row r hr
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · rcases Nat.lt_or_ge q r with hlt | hge
    · exact hB q hlt
    · have hq' : q = r := by omega
      rw [hq', hrow4]
      exact fun h2 => (by decide : (0 : Nat) ≠ 2) h2
  · intro hpar q hq
    rcases Nat.lt_or_ge q r with hlt | hge
    · exact hA q hlt
    · have hq' : q = r := by omega
      rw [hq', hrow, hpar]
      exact fun h2 => (by decide : (0 : Nat) ≠ 2) h2
  · intro hpar
    rw [hrow, hpar]
    rfl

/-- **THE CHAIN IS THE ORBIT OF `1` UNDER `m ↦ 3m + 1`, AND THE STEP PRESERVES SURVIVAL IN BOTH TREES WITH THE
DEPTH ADVANCING BY ONE.**  LABEL: NEW (op114_c3_chain_quiet at `r` and `r + 1`). -/
-- LABEL: NEW (op114_c3_chain_quiet)
theorem op114_c3_chain_step (r : Nat) (hr : 1 ≤ r) :
    3 * op114_c3_R r + 1 = op114_c3_R (r + 1) ∧
      sz2QuietBelow (op114_bx1_Z (op114_c3_R r)) r ∧ sz2QuietBelow (4 * op114_bx1_Z (op114_c3_R r)) r ∧
      sz2QuietBelow (op114_bx1_Z (3 * op114_c3_R r + 1)) (r + 1) ∧
      sz2QuietBelow (4 * op114_bx1_Z (3 * op114_c3_R r + 1)) (r + 1) := by
  refine ⟨op114_c3_R_succ r, (op114_c3_chain_quiet r hr).1, (op114_c3_chain_quiet r hr).2, ?_, ?_⟩
  · rw [← op114_c3_R_succ r]
    exact (op114_c3_chain_quiet (r + 1) (by omega)).1
  · rw [← op114_c3_R_succ r]
    exact (op114_c3_chain_quiet (r + 1) (by omega)).2

/-- Auxiliary induction for the exclusivity theorem.
LABEL: NEW (induction on the depth; op114_c3_lift_A + op114_c3_chain_row + op114_c3_class_A). -/
-- LABEL: NEW (op114_c3_lift_A + op114_c3_chain_row + op114_c3_class_A)
theorem op114_c3_chain_iff_aux : ∀ r : Nat, 1 ≤ r → ∀ m : Nat, sz2QuietBelow (op114_bx1_Z m) r →
    (sz2QuietBelow (op114_bx1_Z (3 * m + 1)) (r + 1) ↔ m % 3 ^ r = op114_c3_R r) := by
  intro r
  induction r with
  | zero => intro hr; omega
  | succ r ih =>
      intro hr m h
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · -- depth 1: rows 0, 1 of Z_(3m+1) are 1, (m + 2) [MOD 3]
        have hrow := h 0 (by decide)
        have hm3 : m % 3 ≠ 2 := by
          have hmod := op114_c3_Z_mod_three m
          unfold digit3 at hrow
          simp only [Nat.pow_zero, Nat.div_one] at hrow
          omega
        rw [(op114_c3_three_one_depth_two_A m).2.2, Nat.zero_add, Nat.pow_one]
        show (m % 3 ≠ 0) ↔ m % 3 = 1
        omega
      · -- depth r + 1 with r ≥ 1
        have hpos : 0 < 3 ^ r := op114_my11_pow3_pos r
        have hRlt1 : op114_c3_R (r + 1) < 3 ^ (r + 1) := by
          have hc := op114_c3_R_closed (r + 1)
          omega
        have hRstep : op114_c3_R r + 3 ^ r = op114_c3_R (r + 1) := by
          have hc := op114_c3_R_closed r
          have hs := op114_c3_R_succ r
          omega
        -- the class of m at depth r + 1 is m' + 3^r t (m' = m % 3^r, t = (m / 3^r) % 3)
        obtain ⟨m', hm'⟩ : ∃ m', m % 3 ^ r = m' := ⟨_, rfl⟩
        obtain ⟨t, ht⟩ : ∃ t, m / 3 ^ r % 3 = t := ⟨_, rfl⟩
        obtain ⟨q, hq⟩ : ∃ q, m / 3 ^ r / 3 = q := ⟨_, rfl⟩
        have hm'lt : m' < 3 ^ r := by
          rw [← hm']; exact Nat.mod_lt _ hpos
        have ht3 : t < 3 := by
          rw [← ht]; exact Nat.mod_lt _ (by decide)
        have hmd : m / 3 ^ r = t + 3 * q := by
          rw [← ht, ← hq]; exact (Nat.mod_add_div (m / 3 ^ r) 3).symm
        have hp1 : 3 ^ r * 3 = 3 ^ (r + 1) := Nat.pow_succ 3 r
        have hp2 : 3 ^ (r + 1) * 3 = 3 ^ (r + 2) := Nat.pow_succ 3 (r + 1)
        have hm : m = m' + 3 ^ r * t + 3 ^ (r + 1) * q := by
          have h1 := Nat.mod_add_div m (3 ^ r)
          rw [hmd, Nat.mul_add, ← Nat.mul_assoc (3 ^ r) 3 q, hp1] at h1
          have h1' : m = m' + (3 ^ r * t + 3 ^ (r + 1) * q) := by rw [← hm']; exact h1.symm
          omega
        have hA' : sz2QuietBelow (op114_bx1_Z (m' + 3 ^ r * t)) (r + 1) := by
          rw [← op114_c3_class_A' (m' + 3 ^ r * t) q (r + 1), ← hm]
          exact h
        have hA'r : sz2QuietBelow (op114_bx1_Z m') r := by
          rw [← op114_c3_class_A' m' t r]
          intro q' hq'
          exact hA' q' (by omega)
        have hthree : 3 * m + 1 = 3 * m' + 1 + 3 ^ (r + 1) * t + 3 ^ (r + 2) * q := by
          rw [hm, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 3 (3 ^ r) t, Nat.mul_comm 3 (3 ^ r),
            ← Nat.mul_assoc 3 (3 ^ (r + 1)) q, Nat.mul_comm 3 (3 ^ (r + 1)), hp1, hp2]
          omega
        constructor
        · intro hB
          have hB' : sz2QuietBelow (op114_bx1_Z (3 * m' + 1 + 3 ^ (r + 1) * t)) (r + 1) := by
            rw [← op114_c3_class_A' (3 * m' + 1 + 3 ^ (r + 1) * t) (3 * q) (r + 1),
              show 3 ^ (r + 1) * (3 * q) = 3 ^ (r + 2) * q by rw [← Nat.mul_assoc, hp2], ← hthree]
            intro q' hq'
            exact hB q' (by omega)
          have hB'' : sz2QuietBelow (op114_bx1_Z (3 * m' + 1)) (r + 1) :=
            (op114_c3_class_A' (3 * m' + 1) t (r + 1)).mp hB'
          have hi := (ih hrpos m' hA'r).mp hB''
          rw [Nat.mod_eq_of_lt hm'lt] at hi
          subst hi
          -- the two lift conditions
          have hlift := op114_c3_lift_A r t (op114_c3_R r) ht3 (op114_c3_chain_quiet r hrpos).1
          have hlift1 :=
            op114_c3_lift_A (r + 1) t (op114_c3_R (r + 1)) ht3 (op114_c3_chain_quiet (r + 1) (by omega)).1
          have hrow := (op114_c3_chain_row r hrpos).1
          have hrow1 := (op114_c3_chain_row (r + 1) (by omega)).1
          have hA2 : sz2QuietBelow (op114_bx1_Z (op114_c3_R r + t * 3 ^ r)) (r + 1) := by
            rw [Nat.mul_comm t (3 ^ r)]
            exact hA'
          have c1 := hlift.mp hA2
          rw [hrow] at c1
          have hB2 : sz2QuietBelow (op114_bx1_Z (op114_c3_R (r + 1) + t * 3 ^ (r + 1))) (r + 2) := by
            rw [op114_c3_R_succ r, Nat.mul_comm t (3 ^ (r + 1)),
              ← op114_c3_class_A' (3 * op114_c3_R r + 1 + 3 ^ (r + 1) * t) q (r + 2), ← hthree]
            exact hB
          have c2 := hlift1.mp hB2
          rw [hrow1] at c2
          have ht1 : t = 1 := by
            split at c1 <;> split at c2 <;> omega
          have hm2 : m = op114_c3_R (r + 1) + 3 ^ (r + 1) * q := by
            rw [hm, ht1, Nat.mul_one, ← hRstep]
          rw [hm2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hRlt1]
        · intro hmR
          obtain ⟨k, hk⟩ : ∃ k, m / 3 ^ (r + 1) = k := ⟨_, rfl⟩
          have hsplit := Nat.mod_add_div m (3 ^ (r + 1))
          rw [hmR, hk] at hsplit
          have hm3 : m = op114_c3_R (r + 1) + 3 ^ (r + 1) * k := hsplit.symm
          have hthree2 : 3 * m + 1 = op114_c3_R (r + 2) + 3 ^ (r + 2) * k := by
            calc 3 * m + 1 = 3 * (op114_c3_R (r + 1) + 3 ^ (r + 1) * k) + 1 := by rw [← hm3]
              _ = (3 * op114_c3_R (r + 1) + 1) + 3 * (3 ^ (r + 1) * k) := by rw [Nat.mul_add]; omega
              _ = op114_c3_R (r + 2) + 3 ^ (r + 2) * k := by
                  rw [← op114_c3_R_succ (r + 1), ← Nat.mul_assoc 3 (3 ^ (r + 1)) k,
                    Nat.mul_comm 3 (3 ^ (r + 1)), hp2]
          rw [hthree2, op114_c3_class_A']
          exact (op114_c3_chain_quiet (r + 2) (by omega)).1

/-- **(c) THE CHAIN IS EXACTLY WHERE `m ↦ 3m + 1` PRESERVES A-SURVIVAL.**  For every `r ≥ 1` and every
A-survivor `m` at depth `r` (`Z_m` quiet below row `r`): `3m + 1` is an A-survivor at depth `r + 1` if and only if
`m ≡ (3^r − 1) / 2 [MOD 3^r]`.  So among the `2^r` survivor classes at depth `r` exactly one is carried to a
survivor class at depth `r + 1` by `m ↦ 3m + 1`: the chain element `1, 4, 13, 40, 121, …`.
LABEL: NEW (op114_c3_chain_iff_aux). -/
-- LABEL: NEW (op114_c3_chain_iff_aux)
theorem op114_c3_chain_iff (r : Nat) (hr : 1 ≤ r) (m : Nat) (h : sz2QuietBelow (op114_bx1_Z m) r) :
    sz2QuietBelow (op114_bx1_Z (3 * m + 1)) (r + 1) ↔ m % 3 ^ r = op114_c3_R r :=
  op114_c3_chain_iff_aux r hr m h

/-- The chain element is below `3^r`, so the class is the element itself: `m = R r` among `m < 3^r`.
LABEL: NEW (op114_c3_chain_iff + op114_c3_R_closed). -/
-- LABEL: NEW (op114_c3_chain_iff + op114_c3_R_closed)
theorem op114_c3_chain_iff_lt (r : Nat) (hr : 1 ≤ r) (m : Nat) (h : sz2QuietBelow (op114_bx1_Z m) r)
    (hm : m < 3 ^ r) :
    sz2QuietBelow (op114_bx1_Z (3 * m + 1)) (r + 1) ↔ m = op114_c3_R r := by
  rw [op114_c3_chain_iff r hr m h, Nat.mod_eq_of_lt hm]

/-! ## 8. The ×4 carry automaton and the forcing configuration (seat A3's §2, re-installed) -/

/-- The ×4 cell law: `digit_p (4R) = (c_p + 4 d_p) [MOD 3]`, `c_(p+1) = (c_p + 4 d_p) / 3`.
LABEL: RESTATEMENT of A3 `op114_a3_x4_cell` = PF `op114_pf_cell_horizontal` + `op114_pf_cell_vertical`. -/
-- LABEL: RESTATEMENT of A3 op114_a3_x4_cell (PF op114_pf_cell_horizontal + op114_pf_cell_vertical)
theorem op114_c3_x4_cell (R p : Nat) :
    digit3 (4 * R) p = (carry4 R p + 4 * digit3 R p) % 3 ∧
      carry4 R (p + 1) = (carry4 R p + 4 * digit3 R p) / 3 :=
  ⟨op114_pf_cell_horizontal R p, op114_pf_cell_vertical R p⟩

/-- **THE FOUR LOUD TRANSITIONS** of the ×4 automaton: `4R` has a digit 2 at row `p` iff the cell
`(carry, digit)` of `R` is one of `(0,2)`, `(1,1)`, `(2,0)`, `(3,2)`.  So on quiet input (`d ∈ {0,1}`) the only
loud cell is `(1,1)` — the factor `11` — and a digit `2` is loud unless the carry is 1.
LABEL: RESTATEMENT of A3 `op114_a3_x4_loud` (NEW from the PF cell law + the PF carry bound). -/
-- LABEL: RESTATEMENT of A3 op114_a3_x4_loud
theorem op114_c3_x4_loud (R p : Nat) : digit3 (4 * R) p = 2 ↔
    (carry4 R p = 0 ∧ digit3 R p = 2) ∨ (carry4 R p = 1 ∧ digit3 R p = 1) ∨
      (carry4 R p = 2 ∧ digit3 R p = 0) ∨ (carry4 R p = 3 ∧ digit3 R p = 2) := by
  rw [op114_pf_cell_horizontal]
  have hc := op114_pf_carry4_lt_four R p
  have hd := op114_pf_digit3_lt_three R p
  omega

/-- **FORCING CONFIGURATION (REPAIRED).**  If the digit `2` of `Z_m` at row `p ≥ 1` is preceded by a `0` (and the
carry into row `p - 1` is in the quiet band), then `4 Z_m` has a digit 2 AT THE SAME ROW `p`.
(A3's proof left the goal `digit3 (Z_m) p = 2` open after `rw [hp']`; here it is closed with `h2`.)
LABEL: RESTATEMENT of A3 `op114_a3_forcing_zero` (PF cell law). -/
-- LABEL: RESTATEMENT of A3 op114_a3_forcing_zero (op114_pf_cell_horizontal + op114_pf_cell_vertical)
theorem op114_c3_forcing_zero (m p : Nat) (hp : 1 ≤ p) (h0 : digit3 (op114_bx1_Z m) (p - 1) = 0)
    (hc : carry4 (op114_bx1_Z m) (p - 1) ≤ 1) (h2 : digit3 (op114_bx1_Z m) p = 2) :
    digit3 (4 * op114_bx1_Z m) p = 2 := by
  have hp' : p - 1 + 1 = p := by omega
  have hv := op114_pf_cell_vertical (op114_bx1_Z m) (p - 1)
  rw [h0] at hv
  have hs : carry4 (op114_bx1_Z m) (p - 1 + 1) = 0 := by omega
  have hf := op114_pf_cell_horizontal (op114_bx1_Z m) (p - 1 + 1)
  rw [hs, hp', h2] at hf
  have hnum : (0 + 4 * 2) % 3 = 2 := by decide
  rw [hnum] at hf
  exact hf

/-- The row-0 case: a digit 2 at row 0 of `Z_m` (the class `m ≡ 2 [MOD 3]`) forces a digit 2 at row 0 of `4 Z_m`.
LABEL: RESTATEMENT of A3 `op114_a3_forcing_row_zero` (PF cell law + PF `op114_pf_carry4_zero`). -/
-- LABEL: RESTATEMENT of A3 op114_a3_forcing_row_zero
theorem op114_c3_forcing_row_zero (m : Nat) (h : digit3 (op114_bx1_Z m) 0 = 2) :
    digit3 (4 * op114_bx1_Z m) 0 = 2 := by
  rw [op114_pf_cell_horizontal, h, op114_pf_carry4_zero]
  try decide

#print axioms op114_c3_Z_two_mul
#print axioms op114_c3_Z_three_mul
#print axioms op114_c3_S_unit
#print axioms op114_c3_Z_three_mul_unit
#print axioms op114_c3_Z_three_mul_rows
#print axioms op114_c3_Z_three_mul_mod
#print axioms op114_c3_Z_dvd
#print axioms op114_c3_unit_step
#print axioms op114_c3_digit_three_mul_add
#print axioms op114_c3_digit_three_mul_add_zero
#print axioms op114_c3_quiet_three_mul_add
#print axioms op114_c3_quiet_three_mul
#print axioms op114_c3_quiet_three_mul_one
#print axioms op114_c3_not_quiet_three_mul_two
#print axioms op114_c3_quiet_congr
#print axioms op114_c3_quiet_of_rows
#print axioms op114_c3_Z_three_div
#print axioms op114_c3_transfer_three_A
#print axioms op114_c3_transfer_three_B
#print axioms op114_c3_Z_three_one
#print axioms op114_c3_transfer_three_one_A
#print axioms op114_c3_four_Z_three_one
#print axioms op114_c3_transfer_three_one_B
#print axioms op114_c3_Z_three_two
#print axioms op114_c3_dead_A
#print axioms op114_c3_dead_B
#print axioms op114_c3_dead_class
#print axioms op114_c3_prod
#print axioms op114_c3_fac
#print axioms op114_c3_perturb
#print axioms op114_c3_rows_perturb
#print axioms op114_c3_perturb_digit
#print axioms op114_c3_rows_perturb_A
#print axioms op114_c3_four_Z_dvd
#print axioms op114_c3_stable_A
#print axioms op114_c3_stable_B
#print axioms op114_c3_unit_ne_zero
#print axioms op114_c3_first_row_A
#print axioms op114_c3_first_row_B
#print axioms op114_c3_exact_three_A
#print axioms op114_c3_exact_three_B
#print axioms op114_c3_kill_three_A
#print axioms op114_c3_kill_three_B
#print axioms op114_c3_closure_fails
#print axioms op114_c3_thirteen_forty
#print axioms op114_c3_class_A
#print axioms op114_c3_class_B
#print axioms op114_c3_lift_A
#print axioms op114_c3_lift_B
#print axioms op114_c3_Z_mod_three
#print axioms op114_c3_three_one_depth_two_A
#print axioms op114_c3_three_one_depth_two_B
#print axioms op114_c3_div_pow
#print axioms op114_c3_c64_div
#print axioms op114_c3_x64_digit
#print axioms op114_c3_x64_carry
#print axioms op114_c3_c64_lt_four
#print axioms op114_c3_R_closed
#print axioms op114_c3_R_eq_div
#print axioms op114_c3_R_succ
#print axioms op114_c3_S_closed
#print axioms op114_c3_four_S
#print axioms op114_c3_R_digits
#print axioms op114_c3_S_digits
#print axioms op114_c3_odd_pow_three
#print axioms op114_c3_cubic
#print axioms op114_c3_two_pow_odd
#print axioms op114_c3_ac4
#print axioms op114_c3_two_pow_dvd
#print axioms op114_c3_three_dvd_right
#print axioms op114_c3_three_pow_dvd_right
#print axioms op114_c3_minus_half
#print axioms op114_c3_dvd_mod
#print axioms op114_c3_eq_of_dvd_le
#print axioms op114_c3_eq_of_dvd
#print axioms op114_c3_chain_quiet
#print axioms op114_c3_chain_row
#print axioms op114_c3_class_A
#print axioms op114_c3_chain_depth
#print axioms op114_c3_chain_step
#print axioms op114_c3_chain_iff_aux
#print axioms op114_c3_chain_iff
#print axioms op114_c3_chain_iff_lt
#print axioms op114_c3_x4_cell
#print axioms op114_c3_x4_loud
#print axioms op114_c3_forcing_zero
#print axioms op114_c3_forcing_row_zero
