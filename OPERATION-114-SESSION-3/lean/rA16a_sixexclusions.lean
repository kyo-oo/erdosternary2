/-
rA16a_sixexclusions.lean — SELECTOR ROUND r16a — THE SIX EXCLUSIONS OF THE MONOLITH IN CORE LEAN
(Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r4a_kill`, `r4d_element`, `r6a_selector`,
`r7b_modpow`, `r8c_omegatail`, `r9z_r10b_rider_lanes`, `rA11a_ustar`, `rA12b_audit`, `rA13a_stream`,
all of them earlier lane modules).  No placeholders, no new axioms, no kernel-bypass tactics, no
`exponentiation.threshold` option.  The kernel evaluates closed constants only; the digits of the
large fixed powers of the receipts are read through the modular arithmetic of the lane
(`R7B.digitMod`, `R7B.quietMod`, `R8C.cutModB`), never by forming the power.

This file ports `GSTSixExclusions.lean` (the user's six-exclusion module, 23 declarations of which 17
proof bodies are placeholders) to the lane.  The monolith's `digit3 x p` is `d p x` (`R8C.digit3_eq`),
its tower coefficient `GSTTowerFire.c s` is the cascade unit `e s` (`R8C.lteCoeff_eq`), and its thin
lock `ThinSolution m u := ∀ k ≥ 1, 3 ^ k ∣ 2 · u · c (k − 1) − m` over ℤ is R6A's `Thin s m' u` with
the sign convention of r6a_selector.lean: the integer rider `+a` is `(s, m') = (0, a)` and `−a` is
`(1, a)`.  So the six riders `{+1, +7, −5, +5, −7, −1}` of the monolith are the pairs
`(0, 1), (0, 7), (1, 5), (0, 5)` (R6A.SixRider) and `(1, 7), (1, 1)` (R6A.PinnedRider).

WHAT IS PROVED (no hypothesis).
  * The three riders `+1, +7, −5` fire at row `σ + 1` of `4 ^ (3 ^ σ · u)`, and this is their first
    digit 2 (`fires_m1_head5`, `fires_m7_head8`, `fires_mm5_head2` and the three `first_two_*`).
  * The rider `+5` fires at row `head7Row σ` (7 at σ = 0, else σ + 2) and this is its first digit 2
    (`fires_m5_head7`, `first_two_m5_head7`); σ = 0 is the kernel receipt of the monolith
    (`4 ^ u ≡ 4 ^ 2215 [MOD 3 ^ 8]`, rows 1 .. 6 clean, row 7 = 2).
  * THE SIX-EXCLUSION LANE OF THE LANE IS PROVED: `six_exclusion_lane : R6A.SixExclusionLane`.  At
    every covered anchor `m = c + 3 ^ k · j` (c ∈ {0, 1, 4}) whose core `j · 4 ^ c` is thin for one of
    the four non-pinned riders, `4 ^ m` carries the digit 2.  Consequently the gate is equivalent to
    the conjunction of the other two lanes (`gate_iff_stair_ustar`).
  * The ghost lock (`ghost_lock_thin`): a ghost ray whose core is not divisible by 3 is the thin
    core of one of the six riders — the rider is read off the first two u*-multiple digits of the
    core.  (The monolith cites this as `ghost_lock_thin` of GSTHypothesisKill.lean, a file that is
    not in this repository.)
  * The clean window of the pins: for `−1` and `−7` at scale σ ≥ 1, rows σ + 1 .. 2 σ + 2 of
    `4 ^ (3 ^ σ · u)` carry no digit 2 (`window_clean_pin_one`, `window_clean_pin_seven`).
  * Kernel receipts: the six level-7 cores, the cores at the levels the receipts need, the rows of
    the receipts `4 ^ 2215`, `4 ^ 16`, `4 ^ 58`, `4 ^ 174`, `4 ^ 90189` (the table
    `fired_classes_table`).
  * Assembly 2 (`full_erdos_of_six_exclusions`): Erdős ternary-2 from the hypotheses below.

WHAT REMAINS (named hypotheses, Section 7).  The deep rows of the two pins.
  `RiderWindow`  — the corrected rider window of the monolith (`rider_window`), in residue form:
                    `8 · windowSecond σ (3 ^ σ · u) + 4 ≡ a² [MOD 3 ^ σ]` for the pin `−a`, a ∈ {1, 7}
                    (the form `rider_window_head4` and the residue form `rider_window_head1` follow).
  `Head4Fire`, `Head4FirstTwo` — the rider `−1` fires at row `head4Row σ` (σ ≥ 4) and this is its
                    first digit 2.
  `Head1Fire`, `Head1FirstTwo` — the rider `−7` fires at row `head1Row σ` (σ ≥ 4) and this is its
                    first digit 2.
  `ResidualGhostCompression` — the monolith's residual input (`GSTWorldtraceMahler`): a shadow above
                    500 has a ghost ray as its three-free core.
  The rows at the small scales are kernel receipts (Section 4 and Section 6): `−1` at σ = 0, 1, 2, 3
  (rows 2, 6, 8, 12), `−7` at σ = 0, 1, 2, 3 (rows 4, 5, 10, 12).

REFUTED FORMS (exact arithmetic, smallest counterexamples).
  * The natural quotient form of the rider window, `∃ t, 8 · windowSecond σ (3 ^ σ · u) + 4 =
    a² + 3 ^ σ · t` (the monolith's `3 ^ σ ∣ 8 · windowSecond − (a² − 4)` read in ℕ): false at
    `(a, σ, u) = (7, 0, riderCore 1 7 20)`, where `windowSecond 0 u = 1` and `12 < 49` (the
    next one is `(7, 2, riderCore 1 7 28)`, `windowSecond 2 u = 0`).  The divisibility of the
    monolith is over ℤ; the residue form above is the exact natural form.

NOTE ON THE TASK DESCRIPTION.  `GSTSixExclusions.lean` contains no "thirty fired classes" table and
no B2/B3/B4 statements; those belong to `GSTTailFFourthDimension.lean` (ported by seat r15a).  The
finite table of this module is the table of its receipts (Section 4): the level-7 cores of the six
riders and the first digit 2 of their powers.

Exact-arithmetic cross-check: `../scripts/r16a_check.py` (all covered anchors c ∈ {0, 1, 4}, k ≤ 12,
j < 3 ^ 6 with 3 ∤ j, all exponents m < 3 ^ 12 through their covered anchors, the rider cores at the
scales σ ≤ 12, the truncated ghost rays u < 3 ^ 9): 1 154 078 matches, 0 mismatches.
-/

import spine
import quiet_tree
import r4a_kill
import r4d_element
import r6a_selector
import r7b_modpow
import r8c_omegatail
import r9z_r10b_rider_lanes
import rA11a_ustar
import rA12b_audit
import rA13a_stream

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace R16A

/-! ### Section 1 — the definitions of the monolith, in core form -/

/-- THE ROW OF THE RIDER `−1` (the monolith's `head4Row`): `3σ + 2` when σ is even, `3σ + 3` when
σ is odd. -/
def head4Row (σ : Nat) : Nat := 3 * σ + 2 + σ % 2

/-- THE ROW OF THE RIDER `+5` (the monolith's `head7Row`): 7 at σ = 0, else `σ + 2`. -/
def head7Row (σ : Nat) : Nat := if σ = 0 then 7 else σ + 2

/-- THE ROW OF THE RIDER `−7` (the monolith's `head1Row`): 4, 5, 10 at σ = 0, 1, 2, else
`3σ + 2 + σ % 2`. -/
def head1Row (σ : Nat) : Nat :=
  if σ = 0 then 4 else if σ = 1 then 5 else if σ = 2 then 10 else 3 * σ + 2 + σ % 2

/-- The law form of `head1Row` from scale 3 on. -/
theorem head1Row_law (σ : Nat) (hσ : 3 ≤ σ) : head1Row σ = 3 * σ + 2 + σ % 2 := by
  unfold head1Row
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem head4Row_zero : head4Row 0 = 2 := by decide
theorem head4Row_one : head4Row 1 = 6 := by decide
theorem head4Row_two : head4Row 2 = 8 := by decide
theorem head4Row_three : head4Row 3 = 12 := by decide
theorem head1Row_three : head1Row 3 = 12 := by decide
theorem head1Row_zero : head1Row 0 = 4 := by decide
theorem head1Row_one : head1Row 1 = 5 := by decide
theorem head1Row_two : head1Row 2 = 10 := by decide

/-- Every law row is at least 1. -/
theorem head4Row_pos (σ : Nat) : 1 ≤ head4Row σ := by unfold head4Row; omega
theorem head7Row_pos (σ : Nat) : 1 ≤ head7Row σ := by
  unfold head7Row
  split <;> omega
theorem head1Row_pos (σ : Nat) : 1 ≤ head1Row σ := by
  unfold head1Row
  by_cases h0 : σ = 0
  · simp [h0]
  · by_cases h1 : σ = 1
    · simp [h1]
    · by_cases h2 : σ = 2
      · simp [h2]
      · rw [if_neg h0, if_neg h1, if_neg h2]
        omega

/-- THE FIRST-ORDER WINDOW of the monolith: the rows from `σ + 1` of `4 ^ K`, after the cut
`3 ^ (σ + 1)`. -/
def windowFirst (σ K : Nat) : Nat := (4 ^ K - 1) / 3 ^ (σ + 1)

/-- THE SECOND-ORDER WINDOW of the monolith: the first-order window after one more cut. -/
def windowSecond (σ K : Nat) : Nat := windowFirst σ K / 3 ^ (σ + 1)

/-- THE GHOST RAY (the monolith's `GSTGhostRay.GhostRay`, with `c = e`): at every level `k ≥ 3` the
product `e (k − 1) · u` lies in the middle third of its residue modulo `3 ^ k`, i.e. its digit
`k − 1` is 1. -/
def GhostRay (u : Nat) : Prop :=
  ∀ k : Nat, 3 ≤ k → 3 ^ (k - 1) ≤ (e (k - 1) * u) % 3 ^ k ∧ (e (k - 1) * u) % 3 ^ k < 2 * 3 ^ (k - 1)

/-! ### Section 2 — the thin lock as a rider core; the half residue and the window digits -/

/-- LEVEL n OF THE THIN LOCK.  A core that is thin for the rider `(s, m')` (sign in {0, 1}) solves
the level-n congruence `2 · u · e (n − 1) ≡ target s m' n (mod 3 ^ n)`. -/
theorem thin_level (s m' u n : Nat) (hs : s = 0 ∨ s = 1) (h : R6A.Thin s m' u) :
    R10B.ThinLevel s m' n u :=
  (R10B.level_iff_core s m' n u).mpr ((R10B.thin_iff_all_levels s m' u hs).mp h n)

/-- THE RESIDUE OF A THIN CORE.  Level by level, a thin core is the rider core. -/
theorem thin_mod (s m' u n : Nat) (hs : s = 0 ∨ s = 1) (h : R6A.Thin s m' u) :
    u % 3 ^ n = R10B.riderCore s m' n :=
  (R10B.thin_iff_all_levels s m' u hs).mp h n

/-- The signs. -/
theorem sign_zero : (0 : Nat) = 0 ∨ (0 : Nat) = 1 := Or.inl rfl
theorem sign_one : (1 : Nat) = 0 ∨ (1 : Nat) = 1 := Or.inr rfl

/-- THE HALF `H n = (3 ^ n + 1) / 2`: the inverse of 2 modulo `3 ^ n`. -/
def half (n : Nat) : Nat := (3 ^ n + 1) / 2

/-- `2 · H n = 3 ^ n + 1`. -/
theorem two_mul_half (n : Nat) : 2 * half n = 3 ^ n + 1 := by
  unfold half
  have h := Nat.div_add_mod (3 ^ n + 1) 2
  have h2 : (3 ^ n + 1) % 2 = 0 := by
    have h := R6C.pow3_odd n
    omega
  omega

/-- THE RESIDUE OF A THIN CORE AT LEVEL n: `u · e (n − 1) ≡ target · H (mod 3 ^ n)`. -/
theorem thin_half_residue (s m' u n : Nat) (h : R10B.ThinLevel s m' n u) :
    (u * e (n - 1)) % 3 ^ n = (R10B.target s m' n * half n) % 3 ^ n := by
  have hH := two_mul_half n
  have hunit : (2 : Nat) % 3 ≠ 0 := by decide
  refine R10B.unit_congr n 2 (u * e (n - 1)) (R10B.target s m' n * half n) hunit ?_
  have h1 : 2 * (u * e (n - 1)) = 2 * u * e (n - 1) := by nring
  have h2 : 2 * (R10B.target s m' n * half n) = R10B.target s m' n + R10B.target s m' n * 3 ^ n := by
    calc 2 * (R10B.target s m' n * half n) = R10B.target s m' n * (2 * half n) := by nring
      _ = R10B.target s m' n * (3 ^ n + 1) := by rw [hH]
      _ = R10B.target s m' n + R10B.target s m' n * 3 ^ n := by nring
  rw [h1, h, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (R10B.target_lt s m' n)]

/-- THE WINDOW DIGIT OF A THIN CORE.  If `u` solves the level-`(i + 1)` congruence of the rider
`(s, m')`, then digit `i` of the u*-multiple `u · u*` is digit `i` of `target s m' (i + 1) · H (i + 1)`. -/
theorem thin_window_digit (s m' u i : Nat) (h : R10B.ThinLevel s m' (i + 1) u) :
    R11A.uStarMulDigit u i = d i (R10B.target s m' (i + 1) * half (i + 1)) := by
  unfold R11A.uStarMulDigit
  have hr := thin_half_residue s m' u (i + 1) h
  simp only [Nat.add_sub_cancel] at hr
  exact digit_eq_of_mod (k := i + 1) (p := i) (Nat.le_refl _) hr

/-- The targets of the riders `+1`, `+7`, `−5` at level 1 are 1. -/
theorem targets_level_one :
    R10B.target 0 1 1 = 1 ∧ R10B.target 0 7 1 = 1 ∧ R10B.target 1 5 1 = 1 := by decide

theorem half_one : half 1 = 2 := by decide

/-- THE HEAD DIGIT.  A core that solves the level-1 congruence of a rider with target 1 carries
the digit 2 in column 0 of its u*-multiple. -/
theorem window_digit_head_two {s m' u : Nat} (hT : R10B.target s m' 1 = 1)
    (h : R10B.ThinLevel s m' 1 u) : R11A.uStarMulDigit u 0 = 2 := by
  have hw := thin_window_digit s m' u 0 h
  simp only [Nat.zero_add] at hw
  rw [hT, half_one] at hw
  rw [hw]
  show d 0 2 = 2
  exact (R6C.digit_zero 2).trans (by decide)

/-- THE RIDER `+5` AT LEVEL 2.  A core that solves the level-2 congruence of `+5` carries the digit
2 in column 1 of its u*-multiple. -/
theorem window_digit_head_seven (u : Nat) (h : R10B.ThinLevel 0 5 2 u) :
    R11A.uStarMulDigit u 1 = 2 := by
  have hw := thin_window_digit 0 5 u 1 h
  have hT : R10B.target 0 5 (1 + 1) = 5 := by decide
  have hH : half (1 + 1) = 5 := by decide
  rw [hT, hH] at hw
  rw [hw]
  unfold d
  decide

/-- The rider `+5` at level 1: the head digit of its core is 1. -/
theorem window_digit_head_seven_zero (u : Nat) (h : R10B.ThinLevel 0 5 1 u) :
    R11A.uStarMulDigit u 0 = 1 := by
  have hw := thin_window_digit 0 5 u 0 h
  simp only [Nat.zero_add] at hw
  have hT : R10B.target 0 5 1 = 2 := by decide
  rw [hT, half_one] at hw
  rw [hw]
  show d 0 4 = 1
  exact (R6C.digit_zero 4).trans (by decide)

/-- The target of the pinned rider `−a` (a ≠ 0) at a level `n` with `a < 3 ^ n` is `3 ^ n − a`.
(The rider `−0` has target 0 at every level, not `3 ^ n`.) -/
theorem target_pin (a n : Nat) (ha : 0 < a) (h : a < 3 ^ n) : R10B.target 1 a n = 3 ^ n - a := by
  rw [R10B.target_one, Nat.mod_eq_of_lt h]
  exact Nat.mod_eq_of_lt (Nat.sub_lt_self h)

/-- THE PIN `−1`: `target · H = rep (2n)`, the repunit of length `2n` (n ≥ 1). -/
theorem pin_one_product (n : Nat) (hn : 1 ≤ n) : R10B.target 1 1 n * half n = R6C.rep (2 * n) := by
  have h1n : 1 < 3 ^ n := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact R10B.one_lt_three_pow_succ n'
  have hT : R10B.target 1 1 n = 3 ^ n - 1 := target_pin 1 n (by decide) h1n
  rw [hT]
  have hH := two_mul_half n
  have key : (3 ^ n - 1) * half n * 2 = 3 ^ n * 3 ^ n - 1 := by
    rw [Nat.mul_assoc, Nat.mul_comm (half n) 2, hH, Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  have key' : 3 ^ n * 3 ^ n - 1 = 2 * ((3 ^ n - 1) * half n) := by
    rw [Nat.mul_comm 2 ((3 ^ n - 1) * half n)]
    exact key.symm
  have hsq : 3 ^ n * 3 ^ n = 3 ^ (2 * n) := by rw [← Nat.pow_add]; congr 1; omega
  -- both sides are the half of `3 ^ (2 * n) - 1`: `2 · x + 1 = 3 ^ (2 * n)` determines x
  have hpos2 : 0 < 3 ^ (2 * n) := three_pow_pos (2 * n)
  have e1 : 2 * ((3 ^ n - 1) * half n) + 1 = 3 ^ (2 * n) := by
    rw [← key', hsq]
    omega
  have e2 : 2 * R6C.rep (2 * n) + 1 = 3 ^ (2 * n) := R6C.two_mul_rep (2 * n)
  generalize hX : (3 ^ n - 1) * half n = X at e1 ⊢
  omega

/-- Column `i < N` of the repunit of length N is 1. -/
theorem digit_rep (N i : Nat) (hi : i < N) : d i (R6C.rep N) = 1 := by
  rw [R6C.rep_digit, if_pos hi]

/-- THE PIN `−1`: every u*-multiple digit of its thin core is 1. -/
theorem window_digit_pin_one (u i : Nat) (h : R10B.ThinLevel 1 1 (i + 1) u) :
    R11A.uStarMulDigit u i = 1 := by
  rw [thin_window_digit 1 1 u i h, pin_one_product (i + 1) (by omega)]
  exact digit_rep (2 * (i + 1)) i (by omega)

/-- THE PIN `−7` AT LEVEL n ≥ 2: `target · H ≡ 1 + 9 · rep (n − 2) (mod 3 ^ n)`, the number with
the digits `1, 0, 1, 1, …, 1` in the columns `0 .. n − 1`. -/
theorem pin_seven_residue (n : Nat) (hn : 2 ≤ n) :
    (R10B.target 1 7 n * half n) % 3 ^ n = (1 + 3 ^ 2 * R6C.rep (n - 2)) % 3 ^ n := by
  have h9 : 9 ≤ 3 ^ n := R1A.three_pow_le (show 2 ≤ n from hn)
  have hT : R10B.target 1 7 n = 3 ^ n - 7 := target_pin 7 n (by decide) (by omega)
  have hH := two_mul_half n
  have hrep := R6C.two_mul_rep (n - 2)
  have hpow : 3 ^ n = 3 ^ 2 * 3 ^ (n - 2) := by rw [← Nat.pow_add]; congr 1; omega
  have h2 : 2 * (1 + 3 ^ 2 * R6C.rep (n - 2)) = 3 ^ n - 7 := by
    have e1 : 3 ^ 2 * (2 * R6C.rep (n - 2) + 1) = 2 * (1 + 3 ^ 2 * R6C.rep (n - 2)) + 7 := by nring
    have e2 : 3 ^ 2 * (2 * R6C.rep (n - 2) + 1) = 3 ^ 2 * 3 ^ (n - 2) := by rw [← hrep]
    have e3 : 3 ^ 2 * 3 ^ (n - 2) = 3 ^ n := hpow.symm
    omega
  have hkey : 2 * (R10B.target 1 7 n * half n) = 2 * (1 + 3 ^ 2 * R6C.rep (n - 2)) + 3 ^ n * (3 ^ n - 7) := by
    have k1 : 2 * (R10B.target 1 7 n * half n) = (3 ^ n - 7) * (2 * half n) := by rw [hT]; nring
    rw [k1, hH]
    have k2 : (3 ^ n - 7) * (3 ^ n + 1) = (3 ^ n - 7) + 3 ^ n * (3 ^ n - 7) := by nring
    rw [k2, h2]
  refine R10B.unit_congr n 2 (R10B.target 1 7 n * half n) (1 + 3 ^ 2 * R6C.rep (n - 2)) (by decide) ?_
  rw [hkey, Nat.add_mul_mod_self_left]

/-- Column 0 of `1 + 9 · rep m` is 1. -/
theorem digit_pin_seven_zero (m : Nat) : d 0 (1 + 3 ^ 2 * R6C.rep m) = 1 := by
  rw [R6C.digit_add_block_lt 1 (R6C.rep m) 2 0 (by decide), R6C.digit_zero] <;> decide

/-- Column 1 of `1 + 9 · rep m` is 0. -/
theorem digit_pin_seven_one (m : Nat) : d 1 (1 + 3 ^ 2 * R6C.rep m) = 0 := by
  rw [R6C.digit_add_block_lt 1 (R6C.rep m) 2 1 (by decide)]
  exact R1A.digit_zero_of_lt (show 1 < 3 ^ 1 from by decide)

/-- Column `i ≥ 2` of `1 + 9 · rep m` is column `i − 2` of `rep m`. -/
theorem digit_pin_seven_high (m i : Nat) (hi : 2 ≤ i) :
    d i (1 + 3 ^ 2 * R6C.rep m) = d (i - 2) (R6C.rep m) := by
  rw [R6C.digit_add_block_ge 1 (R6C.rep m) 2 i (by decide) hi]

/-- THE PIN `−7` AT LEVEL 1: the head digit of its core is 1. -/
theorem window_digit_pin_seven_zero (u : Nat) (h : R10B.ThinLevel 1 7 1 u) :
    R11A.uStarMulDigit u 0 = 1 := by
  have hw := thin_window_digit 1 7 u 0 h
  simp only [Nat.zero_add] at hw
  have hT : R10B.target 1 7 1 = 2 := by decide
  rw [hT, half_one] at hw
  rw [hw]
  show d 0 4 = 1
  exact (R6C.digit_zero 4).trans (by decide)

/-- THE PIN `−7`: the u*-multiple digit of its thin core in column `i ≥ 1` (level `i + 1 ≥ 2`) is
0 in column 1 and 1 otherwise. -/
theorem window_digit_pin_seven (u i : Nat) (hi : 1 ≤ i) (h : R10B.ThinLevel 1 7 (i + 1) u) :
    R11A.uStarMulDigit u i = if i = 1 then 0 else 1 := by
  rw [thin_window_digit 1 7 u i h]
  have hr := pin_seven_residue (i + 1) (by omega)
  rw [digit_eq_of_mod (k := i + 1) (p := i) (Nat.le_refl _) hr]
  rcases Nat.lt_or_ge i 2 with hlt | hge
  · have : i = 1 := by omega
    subst this
    rw [digit_pin_seven_one]
    simp
  · rw [digit_pin_seven_high _ _ hge, R6C.rep_digit, if_pos (by omega), if_neg (by omega)]

/-! ### Section 3 — the window at the anchor 0; the riders `+1`, `+7`, `−5` -/

/-- The anchor 0 is paid at every scale. -/
theorem anchor_zero_paid (k : Nat) : 4 ^ 0 < 3 ^ (k + 1) := by
  rw [Nat.pow_zero]
  exact R10B.one_lt_three_pow_succ k

/-- THE WINDOW AT THE ANCHOR 0 (R13A `spine_window_read_all`): row `σ + 1 + i` of `4 ^ (3 ^ σ · u)`
is digit `i` of the u*-multiple `u · u*` (every `i ≤ σ`). -/
theorem window_zero (σ u i : Nat) (hi : i ≤ σ) :
    d (σ + 1 + i) (4 ^ (3 ^ σ * u)) = R11A.uStarMulDigit u i := by
  have h := R13A.spine_window_read_all 0 σ u (anchor_zero_paid σ) i hi
  simpa only [Nat.zero_add, Nat.pow_zero, Nat.mul_one] using h

/-- The rows `0 .. σ` of `4 ^ (3 ^ σ · u)` are the rows of `4 ^ 0 = 1`: no digit 2. -/
theorem rows_zero (σ u : Nat) : ∀ p : Nat, p ≤ σ → d p (4 ^ (3 ^ σ * u)) ≠ 2 := by
  intro p hp
  have h := theorem_I_low 0 u σ p hp
  simp only [Nat.zero_add, Nat.pow_zero] at h
  rw [h]
  exact R4D.shadow_zero p

/-- m = +1 (head 5): row `σ + 1` of `4 ^ (3 ^ σ · u)` carries the digit 2. -/
theorem fires_m1_head5 (u : Nat) (h : R6A.Thin 0 1 u) (σ : Nat) :
    d (σ + 1) (4 ^ (3 ^ σ * u)) = 2 := by
  have hlev : R10B.ThinLevel 0 1 1 u := thin_level 0 1 u 1 sign_zero h
  have hw := window_zero σ u 0 (Nat.zero_le σ)
  rw [Nat.add_zero, window_digit_head_two targets_level_one.1 hlev] at hw
  exact hw

/-- m = +1: no digit 2 strictly below row `σ + 1`. -/
theorem first_two_m1_head5 (u : Nat) (h : R6A.Thin 0 1 u) (σ : Nat) :
    ∀ p : Nat, p < σ + 1 → d p (4 ^ (3 ^ σ * u)) ≠ 2 := by
  have _h : R6A.Thin 0 1 u := h
  intro p hp
  exact rows_zero σ u p (by omega)

/-- m = +7 (head 8): row `σ + 1` of `4 ^ (3 ^ σ · u)` carries the digit 2. -/
theorem fires_m7_head8 (u : Nat) (h : R6A.Thin 0 7 u) (σ : Nat) :
    d (σ + 1) (4 ^ (3 ^ σ * u)) = 2 := by
  have hlev : R10B.ThinLevel 0 7 1 u := thin_level 0 7 u 1 sign_zero h
  have hw := window_zero σ u 0 (Nat.zero_le σ)
  rw [Nat.add_zero, window_digit_head_two targets_level_one.2.1 hlev] at hw
  exact hw

/-- m = +7: no digit 2 strictly below row `σ + 1`. -/
theorem first_two_m7_head8 (u : Nat) (h : R6A.Thin 0 7 u) (σ : Nat) :
    ∀ p : Nat, p < σ + 1 → d p (4 ^ (3 ^ σ * u)) ≠ 2 := by
  have _h : R6A.Thin 0 7 u := h
  intro p hp
  exact rows_zero σ u p (by omega)

/-- m = −5 (head 2): row `σ + 1` of `4 ^ (3 ^ σ · u)` carries the digit 2. -/
theorem fires_mm5_head2 (u : Nat) (h : R6A.Thin 1 5 u) (σ : Nat) :
    d (σ + 1) (4 ^ (3 ^ σ * u)) = 2 := by
  have hlev : R10B.ThinLevel 1 5 1 u := thin_level 1 5 u 1 sign_one h
  have hw := window_zero σ u 0 (Nat.zero_le σ)
  rw [Nat.add_zero, window_digit_head_two targets_level_one.2.2 hlev] at hw
  exact hw

/-- m = −5: no digit 2 strictly below row `σ + 1`. -/
theorem first_two_mm5_head2 (u : Nat) (h : R6A.Thin 1 5 u) (σ : Nat) :
    ∀ p : Nat, p < σ + 1 → d p (4 ^ (3 ^ σ * u)) ≠ 2 := by
  have _h : R6A.Thin 1 5 u := h
  intro p hp
  exact rows_zero σ u p (by omega)

/-! ### Section 4 — kernel receipts: rider cores at the levels of the receipts, rows of fixed powers -/

/-- A LEVEL RECEIPT THROUGH MODULAR ARITHMETIC.  If the residue `v` of `e n` modulo `3 ^ n` (n ≥ 1;
`e n ≡ e (n − 1)` there by the tower stabilisation) solves `2 · ρ · v ≡ target (mod 3 ^ n)`, then
`ρ` solves the level-n congruence. -/
theorem level_of_mod (s m' n ρ v : Nat) (hn : 1 ≤ n) (hv : e n % 3 ^ n = v)
    (h : (2 * ρ % 3 ^ n * v) % 3 ^ n = R10B.target s m' n) : R10B.ThinLevel s m' n ρ := by
  unfold R10B.ThinLevel
  rw [Nat.mul_mod, ← R10B.e_stab n hn, hv]
  exact h

/-- THE CORE IS THE UNIQUE SOLUTION OF ITS LEVEL.  A number below `3 ^ n` that solves the level-n
congruence is the level-n rider core. -/
theorem core_of_level (s m' n ρ : Nat) (hρ : ρ < 3 ^ n) (h : R10B.ThinLevel s m' n ρ) :
    R10B.riderCore s m' n = ρ := by
  have hcore := (R10B.level_iff_core s m' n ρ).mp h
  rw [Nat.mod_eq_of_lt hρ] at hcore
  exact hcore.symm

/-- `e 6 ≡ 664 [MOD 3 ^ 7]` (the lane's `uStarMod 7 = 664`). -/
theorem e_six_mod_seven : e 6 % 3 ^ 7 = 664 := by
  have h := R11A.uStarMod_eq 7 (by omega)
  rw [show (7 : Nat) - 1 = 6 from rfl, R11A.uStarMod_receipts_seven.2] at h
  exact h.symm

/-- THE SIX LEVEL-7 CORES (the monolith's depth-7 pins), kernel receipts: `+1 ↦ 443`, `+7 ↦ 914`,
`−5 ↦ 2159`, `+5 ↦ 28`, `−7 ↦ 1273`, `−1 ↦ 1744`. -/
theorem riderCore_seven_receipts :
    R10B.riderCore 0 1 7 = 443 ∧ R10B.riderCore 0 7 7 = 914 ∧ R10B.riderCore 1 5 7 = 2159 ∧
      R10B.riderCore 0 5 7 = 28 ∧ R10B.riderCore 1 7 7 = 1273 ∧ R10B.riderCore 1 1 7 = 1744 := by
  refine ⟨core_of_level 0 1 7 443 (by decide) (level_of_mod 0 1 7 443 664 (by omega) e_six_mod_seven (by decide)),
    core_of_level 0 7 7 914 (by decide) (level_of_mod 0 7 7 914 664 (by omega) e_six_mod_seven (by decide)),
    core_of_level 1 5 7 2159 (by decide) (level_of_mod 1 5 7 2159 664 (by omega) e_six_mod_seven (by decide)),
    core_of_level 0 5 7 28 (by decide) (level_of_mod 0 5 7 28 664 (by omega) e_six_mod_seven (by decide)),
    core_of_level 1 7 7 1273 (by decide) (level_of_mod 1 7 7 1273 664 (by omega) e_six_mod_seven (by decide)),
    core_of_level 1 1 7 1744 (by decide) (level_of_mod 1 1 7 1744 664 (by omega) e_six_mod_seven (by decide))⟩

/-- The level-8 core of `+5` is 2215 (the receipt of the row `head7Row 0 = 7`), through
`R8C.cutModB`: `e 7 ≡ 2851 [MOD 3 ^ 8]`. -/
theorem riderCore_eight_receipt : R10B.riderCore 0 5 8 = 2215 :=
  core_of_level 0 5 8 2215 (by decide)
    (level_of_mod 0 5 8 2215 (R8C.cutModB (3 ^ 7) 7 8) (by omega) (R8C.e_mod_modPow 7 8 (by omega))
      (by decide))

/-- The level-3 core of `−1` is 16 (through `R8C.cutModB`: `e 3 ≡ 16 [MOD 27]`). -/
theorem riderCore_three_receipt : R10B.riderCore 1 1 3 = 16 :=
  core_of_level 1 1 3 16 (by decide)
    (level_of_mod 1 1 3 16 (R8C.cutModB (3 ^ 3) 3 3) (by omega)
      (show e 3 % 3 ^ 3 = R8C.cutModB (3 ^ 3) 3 3 from R8C.e_mod_modPow 3 3 (by omega)) (by decide))

/-- The residue `e 8 ≡ 2851 [MOD 3 ^ 9]`, through `R8C.cutModB`. -/
theorem e_eight_mod_nine : e 8 % 3 ^ 9 = R8C.cutModB (3 ^ 8) 8 9 := R8C.e_mod_modPow 8 9 (by omega)

/-- The level-9 core of `−7` is 10021 (the receipt of the row `head1Row 2 = 10`). -/
theorem riderCore_nine_receipt : R10B.riderCore 1 7 9 = 10021 :=
  core_of_level 1 7 9 10021 (by decide)
    (level_of_mod 1 7 9 10021 (R8C.cutModB (3 ^ 8) 8 9) (by omega) e_eight_mod_nine (by decide))

/-- The level-5 core of `−1` is 43 (through `R8C.cutModB`: the level congruence
`2 · 43 · e 5 ≡ target 1 1 5 [MOD 3 ^ 5]`). -/
theorem riderCore_one_one_five : R10B.riderCore 1 1 5 = 43 :=
  core_of_level 1 1 5 43 (by decide)
    (level_of_mod 1 1 5 43 (R8C.cutModB (3 ^ 5) 5 5) (by omega) (R8C.e_mod_modPow 5 5 (by omega))
      (by decide))

/-- The level-6 core of `−1` is 286 (through `R8C.cutModB`). -/
theorem riderCore_one_one_six : R10B.riderCore 1 1 6 = 286 :=
  core_of_level 1 1 6 286 (by decide)
    (level_of_mod 1 1 6 286 (R8C.cutModB (3 ^ 6) 6 6) (by omega) (R8C.e_mod_modPow 6 6 (by omega))
      (by decide))

/-- The level-9 core of `−1` is 12679 (through `R8C.cutModB`). -/
theorem riderCore_one_one_nine : R10B.riderCore 1 1 9 = 12679 :=
  core_of_level 1 1 9 12679 (by decide)
    (level_of_mod 1 1 9 12679 (R8C.cutModB (3 ^ 9) 9 9) (by omega) (R8C.e_mod_modPow 9 9 (by omega))
      (by decide))

/-- A digit of a fixed power through the modular arithmetic of the lane. -/
theorem digit_of_digitMod (K p : Nat) (h : R7B.digitMod K p = 2) : d p (4 ^ K) = 2 :=
  (R7B.digitMod_eq K p).symm.trans h

/-- Clean rows of a fixed power through the modular arithmetic of the lane. -/
theorem rows_clean_of_quietMod (n K : Nat) (h : R7B.quietMod n K = true) :
    ∀ q : Nat, q < n → d q (4 ^ K) ≠ 2 := fun q hq => (R7B.quietMod_iff n K).mp h q hq

/-- THE RECEIPTS OF THE FIXED POWERS (kernel evaluation through `R7B.digitMod`, `R7B.quietMod`):
`4 ^ 2215` is clean in rows 0 .. 6 and fires in row 7; `4 ^ 16` is clean in rows 0, 1 and fires in
row 2; `4 ^ 58` is clean in rows 0 .. 3 and fires in row 4; `4 ^ 174` is clean in rows 0 .. 4 and
fires in row 5; `4 ^ 90189` is clean in rows 0 .. 9 and fires in row 10.  The scales 1, 2, 3 of
the pin `−1` and the scale 3 of the pin `−7`: `4 ^ 129` is clean in rows 0 .. 5 and fires in row 6;
`4 ^ 2574` is clean in rows 0 .. 7 and fires in row 8; `4 ^ 342333` and `4 ^ 270567` are clean in
rows 0 .. 11 and fire in row 12. -/
theorem receipt_m5 : R7B.quietMod 7 2215 = true ∧ R7B.digitMod 2215 7 = 2 := by decide
theorem receipt_mm1 : R7B.quietMod 2 16 = true ∧ R7B.digitMod 16 2 = 2 := by decide
theorem receipt_mm7_0 : R7B.quietMod 4 58 = true ∧ R7B.digitMod 58 4 = 2 := by decide
theorem receipt_mm7_1 : R7B.quietMod 5 174 = true ∧ R7B.digitMod 174 5 = 2 := by decide
theorem receipt_mm7_2 : R7B.quietMod 10 90189 = true ∧ R7B.digitMod 90189 10 = 2 := by decide
theorem receipt_mm1_1 : R7B.quietMod 6 129 = true ∧ R7B.digitMod 129 6 = 2 := by decide
theorem receipt_mm1_2 : R7B.quietMod 8 2574 = true ∧ R7B.digitMod 2574 8 = 2 := by decide
theorem receipt_mm1_3 : R7B.quietMod 12 342333 = true ∧ R7B.digitMod 342333 12 = 2 := by decide
theorem receipt_mm7_3 : R7B.quietMod 12 270567 = true ∧ R7B.digitMod 270567 12 = 2 := by decide

/-- THE TABLE OF THE SIX FIRED CLASSES.  For each rider the level-7 core `ρ` (the residue class of
the thin cores modulo `3 ^ 7`), the clean rows of `4 ^ ρ` below its first digit 2 and that row:
`+1 ↦ 443 ↦ row 1`, `+7 ↦ 914 ↦ row 1`, `−5 ↦ 2159 ↦ row 1`, `+5 ↦ 28 ↦ row 7`, `−7 ↦ 1273 ↦ row 4`,
`−1 ↦ 1744 ↦ row 2` (kernel evaluation through the modular arithmetic of the lane). -/
theorem fired_classes_table :
    (R7B.quietMod 1 443 = true ∧ R7B.digitMod 443 1 = 2) ∧
      (R7B.quietMod 1 914 = true ∧ R7B.digitMod 914 1 = 2) ∧
      (R7B.quietMod 1 2159 = true ∧ R7B.digitMod 2159 1 = 2) ∧
      (R7B.quietMod 7 28 = true ∧ R7B.digitMod 28 7 = 2) ∧
      (R7B.quietMod 4 1273 = true ∧ R7B.digitMod 1273 4 = 2) ∧
      (R7B.quietMod 2 1744 = true ∧ R7B.digitMod 1744 2 = 2) := by decide

/-- Scaling a level-n core receipt: `(3 ^ σ · u) % 3 ^ (n + σ) = 3 ^ σ · ρ` when `u % 3 ^ n = ρ`. -/
theorem mod_scale (u σ n ρ : Nat) (h : u % 3 ^ n = ρ) : (3 ^ σ * u) % 3 ^ (n + σ) = 3 ^ σ * ρ := by
  have hpow : 3 ^ (n + σ) = 3 ^ σ * 3 ^ n := by rw [Nat.pow_add]; nring
  rw [hpow, R8C.mul_mod_mul_left (3 ^ σ) u (3 ^ n) (three_pow_pos σ) (three_pow_pos n), h]

/-- THE ROWS OF A RECEIPT.  If `u % 3 ^ n = ρ`, the rows up to `n + σ` of `4 ^ (3 ^ σ · u)` are the
rows of `4 ^ (3 ^ σ · ρ)`. -/
theorem rows_of_receipt (u σ n ρ p : Nat) (h : u % 3 ^ n = ρ) (hp : p ≤ n + σ) :
    d p (4 ^ (3 ^ σ * u)) = d p (4 ^ (3 ^ σ * ρ)) := by
  rw [R4A.digits_below_mod' (n + σ) (3 ^ σ * u) p (by omega), mod_scale u σ n ρ h]

/-! ### Section 5 — the rider `+5` -/

/-- m = +5 AT SCALE 0: the kernel receipt of the monolith.  A core thin for `+5` is `2215` modulo
`3 ^ 8`, so `4 ^ u` has the rows of `4 ^ 2215`: rows 0 .. 6 carry no digit 2 and row 7 does. -/
theorem fires_m5_head7_zero (u : Nat) (h : R6A.Thin 0 5 u) :
    d 7 (4 ^ (3 ^ 0 * u)) = 2 ∧ ∀ p : Nat, p < 7 → d p (4 ^ (3 ^ 0 * u)) ≠ 2 := by
  have hm : u % 3 ^ 8 = 2215 := by
    rw [thin_mod 0 5 u 8 sign_zero h, riderCore_eight_receipt]
  have h0 : 3 ^ 0 * 2215 = 2215 := by rw [Nat.pow_zero, Nat.one_mul]
  refine ⟨?_, ?_⟩
  · have hr := rows_of_receipt u 0 8 2215 7 hm (by omega)
    rw [h0] at hr
    rw [hr]
    exact digit_of_digitMod 2215 7 receipt_m5.2
  · intro p hp
    have hr := rows_of_receipt u 0 8 2215 p hm (by omega)
    rw [h0] at hr
    rw [hr]
    exact rows_clean_of_quietMod 7 2215 receipt_m5.1 p hp

/-- m = +5 (head 7): row `head7Row σ` of `4 ^ (3 ^ σ · u)` carries the digit 2 (row `σ + 2` from
σ = 1 on, through the window digit 1 of the core; the receipt at σ = 0). -/
theorem fires_m5_head7 (u : Nat) (h : R6A.Thin 0 5 u) (σ : Nat) :
    d (head7Row σ) (4 ^ (3 ^ σ * u)) = 2 := by
  unfold head7Row
  by_cases hσ : σ = 0
  · rw [if_pos hσ, hσ]
    exact (fires_m5_head7_zero u h).1
  · rw [if_neg hσ]
    have hlev : R10B.ThinLevel 0 5 2 u := thin_level 0 5 u 2 sign_zero h
    have hw := window_zero σ u 1 (by omega)
    rw [window_digit_head_seven u hlev] at hw
    rw [show σ + 2 = σ + 1 + 1 from by omega]
    exact hw

/-- m = +5: no digit 2 strictly below row `head7Row σ` (rows `0 .. σ` are those of `4 ^ 0 = 1`,
row `σ + 1` reads the head digit 1; the receipt at σ = 0). -/
theorem first_two_m5_head7 (u : Nat) (h : R6A.Thin 0 5 u) (σ : Nat) :
    ∀ p : Nat, p < head7Row σ → d p (4 ^ (3 ^ σ * u)) ≠ 2 := by
  unfold head7Row
  by_cases hσ : σ = 0
  · rw [if_pos hσ, hσ]
    exact (fires_m5_head7_zero u h).2
  · rw [if_neg hσ]
    intro p hp
    by_cases hpk : p ≤ σ
    · exact rows_zero σ u p hpk
    · have hpe : p = σ + 1 := by omega
      subst hpe
      have hlev : R10B.ThinLevel 0 5 1 u := thin_level 0 5 u 1 sign_zero h
      have hw := window_zero σ u 0 (Nat.zero_le σ)
      rw [Nat.add_zero, window_digit_head_seven_zero u hlev] at hw
      rw [hw]
      decide

/-! ### Section 6 — the pins `−1` and `−7`: the clean window and the receipts -/

/-- The core of the pin `−1` is 1 modulo 3. -/
theorem u_mod_three_pin_one (u : Nat) (h : R6A.Thin 1 1 u) : u % 3 = 1 := by
  have hm := thin_mod 1 1 u 1 sign_one h
  rw [R10B.riderCore_mod_three_receipts.2.2.2.2.2, Nat.pow_one] at hm
  exact hm

/-- The core of the pin `−1` is not divisible by 3. -/
theorem v3_pin_one (u : Nat) (h : R6A.Thin 1 1 u) : v3 u = 0 := by
  have h1 : u % 3 = 1 := u_mod_three_pin_one u h
  exact v3_eq_zero_of_not_dvd (by omega) (fun hc => by have := Nat.mod_eq_zero_of_dvd hc; omega)

/-- The core of the pin `−7` is 1 modulo 3. -/
theorem u_mod_three_pin_seven (u : Nat) (h : R6A.Thin 1 7 u) : u % 3 = 1 := by
  have hm := thin_mod 1 7 u 1 sign_one h
  rw [R10B.riderCore_mod_three_receipts.2.2.2.2.1, Nat.pow_one] at hm
  exact hm

/-- The core of the pin `−7` is not divisible by 3. -/
theorem v3_pin_seven (u : Nat) (h : R6A.Thin 1 7 u) : v3 u = 0 := by
  have h1 : u % 3 = 1 := u_mod_three_pin_seven u h
  exact v3_eq_zero_of_not_dvd (by omega) (fun hc => by have := Nat.mod_eq_zero_of_dvd hc; omega)

/-- THE BREAK ROW AT THE ANCHOR 0.  For a scale σ ≥ 1 and a core `u` that is 1 modulo 3, row
`2σ + 2` of `4 ^ (3 ^ σ · u)` is digit `σ + 1` of `u · u*` plus 2, modulo 3. -/
theorem break_zero (u σ : Nat) (hσ : 1 ≤ σ) (hu : u % 3 = 1) :
    d (2 * σ + 2) (4 ^ (3 ^ σ * u)) = (R11A.uStarMulDigit u (σ + 1) + 2) % 3 := by
  have hu0 : 0 < u := by omega
  have hv : v3 u = 0 := v3_eq_zero_of_not_dvd (by omega) (fun hc => by have := Nat.mod_eq_zero_of_dvd hc; omega)
  have hb := R13A.spine_break_row 0 σ u (anchor_zero_paid σ) hu0 (by rw [hv]; omega)
  simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one, hv, Nat.mul_zero, Nat.add_zero] at hb
  exact hb

/-- THE CLEAN WINDOW OF THE PIN `−1` (scale σ ≥ 1): rows `σ + 1 .. 2σ + 2` of `4 ^ (3 ^ σ · u)`
carry no digit 2 — the window rows read the repunit (digit 1) and the break row reads
`(1 + 2) % 3 = 0`. -/
theorem window_clean_pin_one (u : Nat) (h : R6A.Thin 1 1 u) (σ : Nat) (hσ : 1 ≤ σ) :
    ∀ p : Nat, σ + 1 ≤ p → p ≤ 2 * σ + 2 → d p (4 ^ (3 ^ σ * u)) ≠ 2 := by
  intro p hp1 hp2
  by_cases hp : p ≤ 2 * σ + 1
  · obtain ⟨i, rfl⟩ : ∃ i, p = σ + 1 + i := ⟨p - (σ + 1), by omega⟩
    have hi : i ≤ σ := by omega
    have hlev : R10B.ThinLevel 1 1 (i + 1) u := thin_level 1 1 u (i + 1) sign_one h
    rw [window_zero σ u i hi, window_digit_pin_one u i hlev]
    decide
  · have hp2' : p = 2 * σ + 2 := by omega
    subst hp2'
    rw [break_zero u σ hσ (u_mod_three_pin_one u h)]
    have hlev : R10B.ThinLevel 1 1 (σ + 1 + 1) u := thin_level 1 1 u (σ + 1 + 1) sign_one h
    rw [window_digit_pin_one u (σ + 1) hlev]
    decide

/-- THE CLEAN WINDOW OF THE PIN `−7` (scale σ ≥ 1): rows `σ + 1 .. 2σ + 2` of `4 ^ (3 ^ σ · u)`
carry no digit 2 — the window rows read `1, 0, 1, 1, …, 1` and the break row reads `(1 + 2) % 3 = 0`. -/
theorem window_clean_pin_seven (u : Nat) (h : R6A.Thin 1 7 u) (σ : Nat) (hσ : 1 ≤ σ) :
    ∀ p : Nat, σ + 1 ≤ p → p ≤ 2 * σ + 2 → d p (4 ^ (3 ^ σ * u)) ≠ 2 := by
  intro p hp1 hp2
  by_cases hp : p ≤ 2 * σ + 1
  · obtain ⟨i, rfl⟩ : ∃ i, p = σ + 1 + i := ⟨p - (σ + 1), by omega⟩
    have hi : i ≤ σ := by omega
    by_cases hi0 : i = 0
    · subst hi0
      have hlev : R10B.ThinLevel 1 7 1 u := thin_level 1 7 u 1 sign_one h
      rw [window_zero σ u 0 hi, window_digit_pin_seven_zero u hlev]
      decide
    · have hlev : R10B.ThinLevel 1 7 (i + 1) u := thin_level 1 7 u (i + 1) sign_one h
      rw [window_zero σ u i hi, window_digit_pin_seven u i (by omega) hlev]
      by_cases hi1 : i = 1
      · rw [if_pos hi1]; decide
      · rw [if_neg hi1]; decide
  · have hp2' : p = 2 * σ + 2 := by omega
    subst hp2'
    rw [break_zero u σ hσ (u_mod_three_pin_seven u h)]
    have hlev : R10B.ThinLevel 1 7 (σ + 1 + 1) u := thin_level 1 7 u (σ + 1 + 1) sign_one h
    rw [window_digit_pin_seven u (σ + 1) (by omega) hlev, if_neg (by omega)]
    decide

/-- THE RECEIPT OF THE PIN `−1` AT SCALE 0: a core thin for `−1` is `16` modulo `3 ^ 3`, so
`4 ^ u` has the rows of `4 ^ 16 = 1211₃`: rows 0, 1 are clean and row 2 carries the digit 2. -/
theorem pin_one_receipt (u : Nat) (h : R6A.Thin 1 1 u) :
    d (head4Row 0) (4 ^ (3 ^ 0 * u)) = 2 ∧ ∀ p : Nat, p < head4Row 0 → d p (4 ^ (3 ^ 0 * u)) ≠ 2 := by
  have hm : u % 3 ^ 3 = 16 := by
    rw [thin_mod 1 1 u 3 sign_one h, riderCore_three_receipt]
  have h0 : 3 ^ 0 * 16 = 16 := by rw [Nat.pow_zero, Nat.one_mul]
  rw [head4Row_zero]
  refine ⟨?_, ?_⟩
  · have hr := rows_of_receipt u 0 3 16 2 hm (by omega)
    rw [h0] at hr
    rw [hr]
    exact digit_of_digitMod 16 2 receipt_mm1.2
  · intro p hp
    have hr := rows_of_receipt u 0 3 16 p hm (by omega)
    rw [h0] at hr
    rw [hr]
    exact rows_clean_of_quietMod 2 16 receipt_mm1.1 p hp

/-- THE RECEIPTS OF THE PIN `−7` AT THE SCALES 0, 1, 2: the level-4 core 58 gives the rows of
`4 ^ 58 = 1110 2₃` (rows up to 4) and of `4 ^ 174 = 11000 2₃` (rows up to 5); the level-9 core
10021 gives the rows of `4 ^ 90189` (rows up to 10). -/
theorem pin_seven_receipts (u : Nat) (h : R6A.Thin 1 7 u) :
    (∀ p : Nat, p ≤ 4 → d p (4 ^ (3 ^ 0 * u)) = d p (4 ^ 58)) ∧
      (∀ p : Nat, p ≤ 5 → d p (4 ^ (3 ^ 1 * u)) = d p (4 ^ 174)) ∧
      (∀ p : Nat, p ≤ 11 → d p (4 ^ (3 ^ 2 * u)) = d p (4 ^ 90189)) := by
  have hm4 : u % 3 ^ 4 = 58 := by
    rw [thin_mod 1 7 u 4 sign_one h, R10B.riderCore_four_receipts.2.2.2.2.1]
  have hm9 : u % 3 ^ 9 = 10021 := by
    rw [thin_mod 1 7 u 9 sign_one h, riderCore_nine_receipt]
  have h1 : 3 ^ 1 * 58 = 174 := by decide
  have h2 : 3 ^ 2 * 10021 = 90189 := by decide
  refine ⟨fun p hp => rows_of_receipt u 0 4 58 p hm4 hp, ?_, ?_⟩
  · intro p hp
    have hr := rows_of_receipt u 1 4 58 p hm4 hp
    rw [h1] at hr
    exact hr
  · intro p hp
    have hr := rows_of_receipt u 2 9 10021 p hm9 hp
    rw [h2] at hr
    exact hr

/-- THE RECEIPTS OF THE PIN `−1` AT THE SCALES 1, 2, 3: the level-5 core 43 gives the rows of
`4 ^ 129` (rows up to 6), the level-6 core 286 those of `4 ^ 2574` (rows up to 8), the level-9 core
12679 those of `4 ^ 342333` (rows up to 12). -/
theorem pin_one_receipts (u : Nat) (h : R6A.Thin 1 1 u) :
    (∀ p : Nat, p ≤ 6 → d p (4 ^ (3 ^ 1 * u)) = d p (4 ^ 129)) ∧
      (∀ p : Nat, p ≤ 8 → d p (4 ^ (3 ^ 2 * u)) = d p (4 ^ 2574)) ∧
      (∀ p : Nat, p ≤ 12 → d p (4 ^ (3 ^ 3 * u)) = d p (4 ^ 342333)) := by
  have hm5 : u % 3 ^ 5 = 43 := by
    rw [thin_mod 1 1 u 5 sign_one h, riderCore_one_one_five]
  have hm6 : u % 3 ^ 6 = 286 := by
    rw [thin_mod 1 1 u 6 sign_one h, riderCore_one_one_six]
  have hm9 : u % 3 ^ 9 = 12679 := by
    rw [thin_mod 1 1 u 9 sign_one h, riderCore_one_one_nine]
  have h1 : 3 ^ 1 * 43 = 129 := by decide
  have h2 : 3 ^ 2 * 286 = 2574 := by decide
  have h3 : 3 ^ 3 * 12679 = 342333 := by decide
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hr := rows_of_receipt u 1 5 43 p hm5 hp
    rw [h1] at hr
    exact hr
  · have hr := rows_of_receipt u 2 6 286 p hm6 hp
    rw [h2] at hr
    exact hr
  · have hr := rows_of_receipt u 3 9 12679 p hm9 hp
    rw [h3] at hr
    exact hr

/-- THE RECEIPT OF THE PIN `−7` AT THE SCALE 3: the level-9 core 10021 gives the rows of
`4 ^ 270567` (rows up to 12). -/
theorem pin_seven_receipt_three (u : Nat) (h : R6A.Thin 1 7 u) :
    ∀ p : Nat, p ≤ 12 → d p (4 ^ (3 ^ 3 * u)) = d p (4 ^ 270567) := by
  have hm9 : u % 3 ^ 9 = 10021 := by
    rw [thin_mod 1 7 u 9 sign_one h, riderCore_nine_receipt]
  have h3 : 3 ^ 3 * 10021 = 270567 := by decide
  intro p hp
  have hr := rows_of_receipt u 3 9 10021 p hm9 hp
  rw [h3] at hr
  exact hr

/-- Rows 0 .. 3 of `4 ^ 58` carry no digit 2. -/
theorem rows_receipt_58 : ∀ p : Nat, p < 4 → d p (4 ^ 58) ≠ 2 := fun p hp =>
  rows_clean_of_quietMod 4 58 receipt_mm7_0.1 p hp

/-- Rows 0 .. 4 of `4 ^ 174` carry no digit 2. -/
theorem rows_receipt_174 : ∀ p : Nat, p < 5 → d p (4 ^ 174) ≠ 2 := fun p hp =>
  rows_clean_of_quietMod 5 174 receipt_mm7_1.1 p hp

/-- Rows 0 .. 9 of `4 ^ 90189` carry no digit 2. -/
theorem rows_receipt_90189 : ∀ p : Nat, p < 10 → d p (4 ^ 90189) ≠ 2 := fun p hp =>
  rows_clean_of_quietMod 10 90189 receipt_mm7_2.1 p hp

/-- Rows 0 .. 5 of `4 ^ 129` carry no digit 2. -/
theorem rows_receipt_129 : ∀ p : Nat, p < 6 → d p (4 ^ 129) ≠ 2 := fun p hp =>
  rows_clean_of_quietMod 6 129 receipt_mm1_1.1 p hp

/-- Rows 0 .. 7 of `4 ^ 2574` carry no digit 2. -/
theorem rows_receipt_2574 : ∀ p : Nat, p < 8 → d p (4 ^ 2574) ≠ 2 := fun p hp =>
  rows_clean_of_quietMod 8 2574 receipt_mm1_2.1 p hp

/-- Rows 0 .. 11 of `4 ^ 342333` carry no digit 2. -/
theorem rows_receipt_342333 : ∀ p : Nat, p < 12 → d p (4 ^ 342333) ≠ 2 := fun p hp =>
  rows_clean_of_quietMod 12 342333 receipt_mm1_3.1 p hp

/-- Rows 0 .. 11 of `4 ^ 270567` carry no digit 2. -/
theorem rows_receipt_270567 : ∀ p : Nat, p < 12 → d p (4 ^ 270567) ≠ 2 := fun p hp =>
  rows_clean_of_quietMod 12 270567 receipt_mm7_3.1 p hp

/-! ### Section 7 — the hypotheses: the deep rows of the pins and the rider window -/

/-- HYPOTHESIS (`rider_window` of the monolith, the corrected window `(a² − 4) / 8` of the pin `−a`,
in residue form): for a pin `−a` (a ∈ {1, 7}), a core `u` thin for it and a scale σ,
`8 · windowSecond σ (3 ^ σ · u) + 4` is `a²` modulo `3 ^ σ`.

REFUTED FORM (exact arithmetic, smallest counterexample `(a, σ, u) = (7, 0, riderCore 1 7 20)`):
the divisibility `3 ^ σ ∣ 8 · windowSecond − 45` of the monolith is over ℤ and has no natural
quotient form — `∃ t, 8 · windowSecond 0 u + 4 = 49 + t` is false at the level-20 core of `−7`
(`windowSecond 0 u = 1`: `12 ≠ 49 + t`); the difference `45 − 8 · windowSecond` is positive at the
small scales. -/
def RiderWindow : Prop :=
  ∀ a : Nat, a = 1 ∨ a = 7 → ∀ u : Nat, R6A.Thin 1 a u → ∀ σ : Nat,
    (8 * windowSecond σ (3 ^ σ * u) + 4) % 3 ^ σ = (a * a) % 3 ^ σ

/-- HYPOTHESIS (`fires_mm1_head4` of the monolith, scales σ ≥ 4; the scales 0 .. 3 are kernel
receipts, `fires_mm1_head4`): a core thin for the rider `−1` fires at row `head4Row σ`. -/
def Head4Fire : Prop :=
  ∀ u : Nat, R6A.Thin 1 1 u → ∀ σ : Nat, 4 ≤ σ → d (head4Row σ) (4 ^ (3 ^ σ * u)) = 2

/-- HYPOTHESIS (`first_two_mm1_head4` of the monolith, scales σ ≥ 4; the scales 0 .. 3 are kernel
receipts): for a core thin for the rider `−1`, the law row is the first digit 2. -/
def Head4FirstTwo : Prop :=
  ∀ u : Nat, R6A.Thin 1 1 u → ∀ σ : Nat, 4 ≤ σ → ∀ p : Nat, p < head4Row σ → d p (4 ^ (3 ^ σ * u)) ≠ 2

/-- HYPOTHESIS (`fires_mm7_head1` of the monolith, scales σ ≥ 4; the scales 0 .. 3 are kernel
receipts, `fires_mm7_head1`): a core thin for the rider `−7` fires at row `head1Row σ`. -/
def Head1Fire : Prop :=
  ∀ u : Nat, R6A.Thin 1 7 u → ∀ σ : Nat, 4 ≤ σ → d (head1Row σ) (4 ^ (3 ^ σ * u)) = 2

/-- HYPOTHESIS (`first_two_mm7_head1` of the monolith, scales σ ≥ 4; the scales 0 .. 3 are kernel
receipts): for a core thin for the rider `−7`, the law row is the first digit 2. -/
def Head1FirstTwo : Prop :=
  ∀ u : Nat, R6A.Thin 1 7 u → ∀ σ : Nat, 4 ≤ σ → ∀ p : Nat, p < head1Row σ → d p (4 ^ (3 ^ σ * u)) ≠ 2

/-- HYPOTHESIS (the monolith's `GSTWorldtraceMahler.ResidualGhostCompression`): a shadow above 500
whose three-free core is `u` has the ghost ray `u`. -/
def ResidualGhostCompression : Prop :=
  ∀ K σ u : Nat, 500 < K → K = 3 ^ σ * u → ¬ 3 ∣ u → R4D.Shadow K → GhostRay u

/-- `rider_window_head4` of the monolith (`−1`: the window is `−3/8`): `3 ^ σ` divides
`8 · windowSecond + 3` (the natural form of the monolith's divisibility — the quotient is
nonnegative here). -/
theorem rider_window_head4 (HW : RiderWindow) (u : Nat) (h : R6A.Thin 1 1 u) (σ : Nat) :
    ∃ t : Nat, 8 * windowSecond σ (3 ^ σ * u) + 3 = 3 ^ σ * t := by
  have hres := HW 1 (Or.inl rfl) u h σ
  rw [Nat.one_mul] at hres
  have h : (8 * windowSecond σ (3 ^ σ * u) + 3 + 1) % 3 ^ σ = (0 + 1) % 3 ^ σ := by
    rw [Nat.zero_add]
    have h4 : 8 * windowSecond σ (3 ^ σ * u) + 3 + 1 = 8 * windowSecond σ (3 ^ σ * u) + 4 := by
      omega
    rw [h4]
    exact hres
  have hz := R10B.add_cancel_mod (3 ^ σ) (8 * windowSecond σ (3 ^ σ * u) + 3) 0 1
    (three_pow_pos σ) h
  rw [Nat.zero_mod] at hz
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hz
  exact ⟨t, ht⟩

/-- `rider_window_head1` of the monolith (`−7`: the window is `45/8`): `8 · windowSecond` is
45 modulo `3 ^ σ` (the residue form; the natural divisibility has no quotient at the small scales,
see `RiderWindow`). -/
theorem rider_window_head1 (HW : RiderWindow) (u : Nat) (h : R6A.Thin 1 7 u) (σ : Nat) :
    (8 * windowSecond σ (3 ^ σ * u)) % 3 ^ σ = 45 % 3 ^ σ := by
  have hres := HW 7 (Or.inr rfl) u h σ
  have h : (8 * windowSecond σ (3 ^ σ * u) + 4) % 3 ^ σ = (45 + 4) % 3 ^ σ := by
    have h49 : 45 + 4 = 7 * 7 := by decide
    rw [h49]
    exact hres
  exact R10B.add_cancel_mod (3 ^ σ) (8 * windowSecond σ (3 ^ σ * u)) 45 4 (three_pow_pos σ) h

/-- `fires_mm1_head4` of the monolith: a core thin for the rider `−1` fires at row `head4Row σ`
(the receipts at σ ≤ 3, the hypothesis `Head4Fire` from σ = 4 on). -/
theorem fires_mm1_head4 (H4 : Head4Fire) (u : Nat) (h : R6A.Thin 1 1 u) (σ : Nat) :
    d (head4Row σ) (4 ^ (3 ^ σ * u)) = 2 := by
  by_cases hσ : 4 ≤ σ
  · exact H4 u h σ hσ
  · have hr := pin_one_receipts u h
    have hr0 := pin_one_receipt u h
    rcases Nat.lt_or_ge σ 1 with h0 | h1
    · have hz : σ = 0 := by omega
      subst hz
      exact hr0.1
    · rcases Nat.lt_or_ge σ 2 with h1' | h2
      · have ho : σ = 1 := by omega
        subst ho
        rw [head4Row_one]
        have hr1 := hr.1 6 (by decide)
        rw [hr1]
        exact digit_of_digitMod 129 6 receipt_mm1_1.2
      · rcases Nat.lt_or_ge σ 3 with h2' | h3
        · have hw : σ = 2 := by omega
          subst hw
          rw [head4Row_two]
          have hr2 := hr.2.1 8 (by decide)
          rw [hr2]
          exact digit_of_digitMod 2574 8 receipt_mm1_2.2
        · have hx : σ = 3 := by omega
          subst hx
          rw [head4Row_three]
          have hr3 := hr.2.2 12 (by decide)
          rw [hr3]
          exact digit_of_digitMod 342333 12 receipt_mm1_3.2

/-- `first_two_mm1_head4` of the monolith: for a core thin for `−1`, row `head4Row σ` is the first
digit 2 (the receipts at σ ≤ 3, the hypothesis `Head4FirstTwo` from σ = 4 on). -/
theorem first_two_mm1_head4 (H4 : Head4FirstTwo) (u : Nat) (h : R6A.Thin 1 1 u) (σ : Nat) :
    ∀ p : Nat, p < head4Row σ → d p (4 ^ (3 ^ σ * u)) ≠ 2 := by
  by_cases hσ : 4 ≤ σ
  · exact H4 u h σ hσ
  · have hr := pin_one_receipts u h
    have hr0 := pin_one_receipt u h
    rcases Nat.lt_or_ge σ 1 with h0 | h1
    · have hz : σ = 0 := by omega
      subst hz
      exact hr0.2
    · rcases Nat.lt_or_ge σ 2 with h1' | h2
      · have ho : σ = 1 := by omega
        subst ho
        rw [head4Row_one]
        intro p hp
        have hr1 := hr.1 p (by omega)
        rw [hr1]
        exact rows_receipt_129 p hp
      · rcases Nat.lt_or_ge σ 3 with h2' | h3
        · have hw : σ = 2 := by omega
          subst hw
          rw [head4Row_two]
          intro p hp
          have hr2 := hr.2.1 p (by omega)
          rw [hr2]
          exact rows_receipt_2574 p hp
        · have hx : σ = 3 := by omega
          subst hx
          rw [head4Row_three]
          intro p hp
          have hr3 := hr.2.2 p (by omega)
          rw [hr3]
          exact rows_receipt_342333 p hp

/-- `fires_mm7_head1` of the monolith: a core thin for the rider `−7` fires at row `head1Row σ`
(the receipts at σ ≤ 3, the hypothesis `Head1Fire` from σ = 4 on). -/
theorem fires_mm7_head1 (H7 : Head1Fire) (u : Nat) (h : R6A.Thin 1 7 u) (σ : Nat) :
    d (head1Row σ) (4 ^ (3 ^ σ * u)) = 2 := by
  by_cases hσ : 4 ≤ σ
  · have hlaw := head1Row_law σ (by omega)
    have hfire := H7 u h σ hσ
    rw [hlaw] at hfire ⊢
    exact hfire
  · have hr := pin_seven_receipts u h
    rcases Nat.lt_or_ge σ 1 with h0 | h1
    · have hz : σ = 0 := by omega
      subst hz
      rw [head1Row_zero]
      have hr0 := hr.1 4 (by decide)
      rw [hr0]
      exact digit_of_digitMod 58 4 receipt_mm7_0.2
    · rcases Nat.lt_or_ge σ 2 with h1' | h2
      · have ho : σ = 1 := by omega
        subst ho
        rw [head1Row_one]
        have hr1 := hr.2.1 5 (by decide)
        rw [hr1]
        exact digit_of_digitMod 174 5 receipt_mm7_1.2
      · rcases Nat.lt_or_ge σ 3 with h2' | h3
        · have hw : σ = 2 := by omega
          subst hw
          rw [head1Row_two]
          have hr2 := hr.2.2 10 (by decide)
          rw [hr2]
          exact digit_of_digitMod 90189 10 receipt_mm7_2.2
        · have hx : σ = 3 := by omega
          subst hx
          rw [head1Row_three]
          have hr3 := pin_seven_receipt_three u h 12 (by decide)
          rw [hr3]
          exact digit_of_digitMod 270567 12 receipt_mm7_3.2

/-- `first_two_mm7_head1` of the monolith: for a core thin for `−7`, row `head1Row σ` is the first
digit 2 (the receipts at σ ≤ 3, the hypothesis `Head1FirstTwo` from σ = 4 on). -/
theorem first_two_mm7_head1 (H7 : Head1FirstTwo) (u : Nat) (h : R6A.Thin 1 7 u) (σ : Nat) :
    ∀ p : Nat, p < head1Row σ → d p (4 ^ (3 ^ σ * u)) ≠ 2 := by
  by_cases hσ : 4 ≤ σ
  · exact H7 u h σ hσ
  · have hr := pin_seven_receipts u h
    rcases Nat.lt_or_ge σ 1 with h0 | h1
    · have hz : σ = 0 := by omega
      subst hz
      rw [head1Row_zero]
      intro p hp
      have hr0 := hr.1 p (by omega)
      rw [hr0]
      exact rows_receipt_58 p hp
    · rcases Nat.lt_or_ge σ 2 with h1' | h2
      · have ho : σ = 1 := by omega
        subst ho
        rw [head1Row_one]
        intro p hp
        have hr1 := hr.2.1 p (by omega)
        rw [hr1]
        exact rows_receipt_174 p hp
      · rcases Nat.lt_or_ge σ 3 with h2' | h3
        · have hw : σ = 2 := by omega
          subst hw
          rw [head1Row_two]
          intro p hp
          have hr2 := hr.2.2 p (by omega)
          rw [hr2]
          exact rows_receipt_90189 p hp
        · have hx : σ = 3 := by omega
          subst hx
          rw [head1Row_three]
          intro p hp
          have hr3 := pin_seven_receipt_three u h p (by omega)
          rw [hr3]
          exact rows_receipt_270567 p hp

/-- A thin core of the pin `−1` is never a shadow at the anchor 0 (under `Head4Fire`). -/
theorem pin_one_dead_of_fire (H4 : Head4Fire) (u : Nat) (h : R6A.Thin 1 1 u) (σ : Nat) :
    ¬ R4D.Shadow (3 ^ σ * u) := fun hsh => hsh (head4Row σ) (fires_mm1_head4 H4 u h σ)

/-- A thin core of the pin `−7` is never a shadow at the anchor 0 (under `Head1Fire`). -/
theorem pin_seven_dead_of_fire (H7 : Head1Fire) (u : Nat) (h : R6A.Thin 1 7 u) (σ : Nat) :
    ¬ R4D.Shadow (3 ^ σ * u) := fun hsh => hsh (head1Row σ) (fires_mm7_head1 H7 u h σ)

/-! ### Section 8 — the ghost lock and the assemblies -/

/-- The residue of a number modulo `3 ^ n` is the dot product of its digits `0 .. n − 1` with the
powers of 3. -/
def dotSum (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dotSum x n + 3 ^ n * d n x

/-- `x % 3 ^ (n + 1) = Σ_{i ≤ n} 3 ^ i · d i x`. -/
theorem mod_eq_dotSum (x : Nat) : ∀ n : Nat, x % 3 ^ (n + 1) = dotSum x (n + 1) := by
  intro n
  induction n with
  | zero => simp [dotSum, R6C.digit_zero]
  | succ n ih =>
    rw [R1B.mod_split x (n + 1), ih]
    show 3 ^ (n + 1) * d (n + 1) x + dotSum x (n + 1) =
      dotSum x (n + 1) + 3 ^ (n + 1) * d (n + 1) x
    exact Nat.add_comm _ _

theorem dotSum_congr {x y : Nat} : ∀ n : Nat, (∀ i : Nat, i < n → d i x = d i y) → dotSum x n = dotSum y n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [dotSum, h n (by omega), ih (fun i hi => h i (by omega))]

/-- Numbers with the same digits `0 .. n − 1` are congruent modulo `3 ^ n`. -/
theorem mod_eq_of_digits {x y : Nat} (n : Nat) (h : ∀ i : Nat, i < n → d i x = d i y) :
    x % 3 ^ n = y % 3 ^ n := by
  cases n with
  | zero =>
    show x % 1 = y % 1
    rw [Nat.mod_one, Nat.mod_one]
  | succ n =>
    rw [mod_eq_dotSum x n, mod_eq_dotSum y n, dotSum_congr (n + 1) (fun i hi => h i (by omega))]

/-- THE GHOST RAY IS THE ALL-ONES TAIL.  `u` is a ghost ray exactly when every u*-multiple digit of
`u` from column 2 on is 1. -/
theorem ghostRay_iff (u : Nat) : GhostRay u ↔ ∀ i : Nat, 2 ≤ i → R11A.uStarMulDigit u i = 1 := by
  constructor
  · intro h i hi
    have h2 := h (i + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h2
    have hs := R1B.mod_split (e i * u) i
    have hlt : e i * u % 3 ^ i < 3 ^ i := Nat.mod_lt _ (three_pow_pos i)
    unfold R11A.uStarMulDigit
    rw [Nat.mul_comm u (e i)]
    have hlt : d i (e i * u) < 3 := digit_lt i (e i * u)
    rcases Nat.lt_or_ge (d i (e i * u)) 1 with e0 | e1
    · rw [show d i (e i * u) = 0 by omega] at hs; omega
    · rcases Nat.lt_or_ge (d i (e i * u)) 2 with e1' | e2
      · exact show d i (e i * u) = 1 by omega
      · rw [show d i (e i * u) = 2 by omega] at hs; omega
  · intro h k hk
    have h1 : d (k - 1) (e (k - 1) * u) = 1 := by
      unfold R11A.uStarMulDigit at h
      rw [Nat.mul_comm (e (k - 1)) u]
      exact h (k - 1) (by omega)
    have hs := R1B.mod_split (e (k - 1) * u) (k - 1)
    rw [show k - 1 + 1 = k from by omega, h1, Nat.mul_one] at hs
    have hlt : e (k - 1) * u % 3 ^ (k - 1) < 3 ^ (k - 1) := Nat.mod_lt _ (three_pow_pos (k - 1))
    omega

/-- `(a + 9) % 3 = a % 3`. -/
theorem add_nine_mod (a : Nat) : (a + 9) % 3 = a % 3 := by
  rw [Nat.add_mod, show (9 : Nat) % 3 = 0 from rfl, Nat.add_zero, Nat.mod_mod]

/-- `(b + 3c) % 3 = b % 3`. -/
theorem add_mul_three_mod (b c : Nat) : (b + 3 * c) % 3 = b % 3 := by
  rw [Nat.add_mod, Nat.mul_mod, show (3 : Nat) % 3 = 0 from rfl, Nat.zero_mul, Nat.zero_mod,
    Nat.add_zero, Nat.mod_mod]

/-- THE CONGRUENCE OF A GHOST RAY.  If every u*-multiple digit of `u` from column 2 on is 1, then
at every level n ≥ 1: `2 · u · e (n − 1) + 9 ≡ 2 · (D₀ + 3 · D₁) (mod 3 ^ n)`, where `D₀, D₁` are
the u*-multiple digits of `u` in columns 0 and 1. -/
theorem ghost_congr (u : Nat) (hd : ∀ i : Nat, 2 ≤ i → R11A.uStarMulDigit u i = 1) (n : Nat)
    (hn : 1 ≤ n) :
    (2 * u * e (n - 1) + 9) % 3 ^ n =
      (2 * (R11A.uStarMulDigit u 0 + 3 * R11A.uStarMulDigit u 1)) % 3 ^ n := by
  have hD0 : R11A.uStarMulDigit u 0 = u % 3 := R11A.uStarMulDigit_head u
  have hD0lt : R11A.uStarMulDigit u 0 < 3 := by
    rw [hD0]; exact Nat.mod_lt _ (by decide)
  have hD1lt : R11A.uStarMulDigit u 1 < 3 := R11A.uStarMulDigit_lt u 1
  by_cases hn1 : n = 1
  · subst hn1
    have he0 : e (1 - 1) = 1 := rfl
    have hprod : 2 * u * e (1 - 1) = 2 * u := by rw [he0]; nring
    have hL : (2 * u * e (1 - 1) + 9) % 3 ^ 1 = (2 * (u % 3)) % 3 := by
      rw [hprod, Nat.pow_one, add_nine_mod, Nat.mul_mod, show (2 : Nat) % 3 = 2 from rfl]
    have hR : (2 * (u % 3 + 3 * R11A.uStarMulDigit u 1)) % 3 ^ 1 = (2 * (u % 3)) % 3 := by
      rw [Nat.pow_one, Nat.mul_mod, add_mul_three_mod, Nat.mod_mod, show (2 : Nat) % 3 = 2 from rfl]
    rw [hL, hD0, hR]
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    have hdigits : ∀ i : Nat, i < n' + 2 →
        d i (u * e (n' + 2 - 1)) = d i (R11A.uStarMulDigit u 0 + 3 * R11A.uStarMulDigit u 1 + 3 ^ 2 * R6C.rep n') := by
      intro i hi
      have hlev := R11A.uStarMulDigit_level u i (n' + 2 - 1) (by omega)
      rw [hlev]
      rcases Nat.lt_or_ge i 2 with hlt | hge
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rw [R6C.digit_add_block_lt (R11A.uStarMulDigit u 0 + 3 * R11A.uStarMulDigit u 1) (R6C.rep n') 2 0 (by decide),
            R6C.digit_zero, show R11A.uStarMulDigit u 0 + 3 * R11A.uStarMulDigit u 1 =
              R11A.uStarMulDigit u 0 + R11A.uStarMulDigit u 1 * 3 from by nring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hD0lt]
        · rw [R6C.digit_add_block_lt (R11A.uStarMulDigit u 0 + 3 * R11A.uStarMulDigit u 1) (R6C.rep n') 2 1 (by decide),
            show R11A.uStarMulDigit u 0 + 3 * R11A.uStarMulDigit u 1 =
              R11A.uStarMulDigit u 0 + R11A.uStarMulDigit u 1 * 3 from by nring]
          unfold d
          rw [Nat.pow_one,
            Nat.add_mul_div_left (R11A.uStarMulDigit u 0) (R11A.uStarMulDigit u 1) (show 0 < 3 from by decide),
            Nat.div_eq_of_lt hD0lt, Nat.zero_add, Nat.mod_eq_of_lt hD1lt]
      · rw [R6C.digit_add_block_ge (R11A.uStarMulDigit u 0 + 3 * R11A.uStarMulDigit u 1) (R6C.rep n') 2 i (by omega) (by omega),
          R6C.rep_digit, if_pos (by omega)]
        exact hd i (by omega)
    have hXZ : (u * e (n' + 2 - 1)) % 3 ^ (n' + 2) =
        (R11A.uStarMulDigit u 0 + 3 * R11A.uStarMulDigit u 1 + 3 ^ 2 * R6C.rep n') % 3 ^ (n' + 2) :=
      mod_eq_of_digits _ hdigits
    have hprod : 2 * u * e (n' + 2 - 1) = 2 * (u * e (n' + 2 - 1)) := by nring
    have hcongr : (2 * u * e (n' + 2 - 1) + 9) % 3 ^ (n' + 2) =
        (2 * (R11A.uStarMulDigit u 0 + 3 * R11A.uStarMulDigit u 1 + 3 ^ 2 * R6C.rep n') + 9) % 3 ^ (n' + 2) := by
      rw [hprod, Nat.add_mod, Nat.mul_mod, hXZ, ← Nat.mul_mod, ← Nat.add_mod]
    have hrep := R6C.two_mul_rep n'
    have hpow : 3 ^ (n' + 2) = 3 ^ 2 * 3 ^ n' := by rw [Nat.pow_add]; nring
    have hZ : 2 * (R11A.uStarMulDigit u 0 + 3 * R11A.uStarMulDigit u 1 + 3 ^ 2 * R6C.rep n') + 9 =
        2 * (R11A.uStarMulDigit u 0 + 3 * R11A.uStarMulDigit u 1) + 3 ^ (n' + 2) := by
      have e1 : 3 ^ 2 * (2 * R6C.rep n' + 1) = 2 * (3 ^ 2 * R6C.rep n') + 9 := by nring
      have e2 : 3 ^ 2 * (2 * R6C.rep n' + 1) = 3 ^ 2 * 3 ^ n' := by rw [← hrep]
      have e4 : 3 ^ 2 * 3 ^ n' = 3 ^ (n' + 2) := hpow.symm
      omega
    rw [hcongr, hZ, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]

/-- A core with the ghost congruence of value `c ≤ 9` is thin for the pin `−(9 − c)`. -/
theorem thin_pin_of_congr (u c m' : Nat) (hcm : c + m' = 9)
    (hc : ∀ i : Nat, 1 ≤ i → (2 * u * e (i - 1) + 9) % 3 ^ i = c % 3 ^ i) : R6A.Thin 1 m' u := by
  intro i hi
  refine Or.inl ⟨rfl, ?_⟩
  apply Nat.dvd_of_mod_eq_zero
  have h := hc i hi
  have hsplit : 2 * u * e (i - 1) + 9 = (2 * u * e (i - 1) + m') + c := by omega
  rw [hsplit] at h
  have h' : (2 * u * e (i - 1) + m' + c) % 3 ^ i = (0 + c) % 3 ^ i := by
    rw [Nat.zero_add]
    exact h
  have hres := R10B.add_cancel_mod (3 ^ i) (2 * u * e (i - 1) + m') 0 c (three_pow_pos i) h'
  rwa [Nat.zero_mod] at hres

/-- A core with the ghost congruence of value `c ≥ 9` is thin for the rider `+(c − 9)`. -/
theorem thin_six_of_congr (u c m' : Nat) (hcm : c = m' + 9)
    (hc : ∀ i : Nat, 1 ≤ i → (2 * u * e (i - 1) + 9) % 3 ^ i = c % 3 ^ i) : R6A.Thin 0 m' u := by
  intro i hi
  refine Or.inr ⟨rfl, ?_⟩
  have h := hc i hi
  rw [hcm] at h
  exact R10B.add_cancel_mod (3 ^ i) (2 * u * e (i - 1)) m' 9 (three_pow_pos i) h

/-- THE GHOST LOCK (the monolith's `ghost_lock_thin`, in core form).  A ghost ray whose core is not
divisible by 3 is the thin core of one of the six riders `{+1, +7, −5, +5, −7, −1}`: the rider is
read off the first two u*-multiple digits `D₀, D₁` of the core, as `2 · (D₀ + 3 · D₁) − 9`. -/
theorem ghost_lock_thin (u : Nat) (hray : GhostRay u) (hu : ¬ 3 ∣ u) :
    ∃ s m' : Nat, (R6A.SixRider s m' ∨ R6A.PinnedRider s m') ∧ R6A.Thin s m' u := by
  have hg := (ghostRay_iff u).mp hray
  have hu3 : u % 3 = 1 ∨ u % 3 = 2 := by
    rcases R10B.mod_three_cases u with h0 | h1 | h2
    · exact absurd h0 (fun hc => hu (Nat.dvd_of_mod_eq_zero hc))
    · exact Or.inl h1
    · exact Or.inr h2
  have hD1 : R11A.uStarMulDigit u 1 = 0 ∨ R11A.uStarMulDigit u 1 = 1 ∨ R11A.uStarMulDigit u 1 = 2 := by
    have := R11A.uStarMulDigit_lt u 1
    omega
  have hD0 : R11A.uStarMulDigit u 0 = u % 3 := R11A.uStarMulDigit_head u
  -- the rider `(s, m')` and the disjunct it occupies in `SixRider ∨ PinnedRider`
  rcases hu3 with h1 | h2 <;> rcases hD1 with e0 | e1 | e2
  · exact ⟨1, 7, Or.inr (Or.inl ⟨rfl, rfl⟩), thin_pin_of_congr u 2 7 (by decide) (fun i hi => by
      rw [ghost_congr u hg i hi, hD0, h1, e0])⟩
  · exact ⟨1, 1, Or.inr (Or.inr ⟨rfl, rfl⟩), thin_pin_of_congr u 8 1 (by decide) (fun i hi => by
      rw [ghost_congr u hg i hi, hD0, h1, e1])⟩
  · exact ⟨0, 5, Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), thin_six_of_congr u 14 5 (by decide)
      (fun i hi => by rw [ghost_congr u hg i hi, hD0, h1, e2])⟩
  · exact ⟨1, 5, Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), thin_pin_of_congr u 4 5 (by decide)
      (fun i hi => by rw [ghost_congr u hg i hi, hD0, h2, e0])⟩
  · exact ⟨0, 1, Or.inl (Or.inl ⟨rfl, rfl⟩), thin_six_of_congr u 10 1 (by decide) (fun i hi => by
      rw [ghost_congr u hg i hi, hD0, h2, e1])⟩
  · exact ⟨0, 7, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)), thin_six_of_congr u 16 7 (by decide) (fun i hi => by
      rw [ghost_congr u hg i hi, hD0, h2, e2])⟩

/-- ASSEMBLY 1 (the monolith's `ghost_lock_thin_of_six_exclusions`): a ghost ray with a core not
divisible by 3 owns a ternary digit 2 in `4 ^ (3 ^ σ · u)` at every scale σ, at a row `p ≥ 1` (the
four non-pinned riders unconditionally, the two pins under their firing hypotheses). -/
theorem ghost_lock_thin_of_six_exclusions (H4 : Head4Fire) (H7 : Head1Fire) :
    ∀ u : Nat, ¬ 3 ∣ u → GhostRay u → ∀ σ : Nat, ∃ p : Nat, 1 ≤ p ∧ d p (4 ^ (3 ^ σ * u)) = 2 := by
  intro u hu hray σ
  obtain ⟨s, m', hrider, hthin⟩ := ghost_lock_thin u hray hu
  rcases hrider with hsix | hpin
  · rcases hsix with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨σ + 1, by omega, fires_m1_head5 u hthin σ⟩
    · exact ⟨σ + 1, by omega, fires_m7_head8 u hthin σ⟩
    · exact ⟨σ + 1, by omega, fires_mm5_head2 u hthin σ⟩
    · exact ⟨head7Row σ, head7Row_pos σ, fires_m5_head7 u hthin σ⟩
  · rcases hpin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨head1Row σ, head1Row_pos σ, fires_mm7_head1 H7 u hthin σ⟩
    · exact ⟨head4Row σ, head4Row_pos σ, fires_mm1_head4 H4 u hthin σ⟩

/-- ASSEMBLY 2 (the monolith's `full_erdos_of_six_exclusions`): Erdős ternary-2 for the powers of
two from the two firing hypotheses of the pins and the residual ghost compression; the exponents up
to 500 are the lane's base (`R8C.base_500`). -/
theorem full_erdos_of_six_exclusions (H4 : Head4Fire) (H7 : Head1Fire)
    (HC : ResidualGhostCompression) : R1D.ErdosTernary2 := by
  have hgate : R1D.Gate := by
    rw [R9A.gate_iff_no_shadow]
    intro K hK hsh
    by_cases hK5 : K ≤ 500
    · exact R8C.base_500 K hK hK5 hsh
    · obtain ⟨hspec, hunit⟩ := v3_spec K (by omega)
      have hu : ¬ 3 ∣ K / 3 ^ v3 K := fun hc => hunit (Nat.mod_eq_zero_of_dvd hc)
      have hray := HC K (v3 K) (K / 3 ^ v3 K) (by omega) hspec hu hsh
      obtain ⟨p, hp1, hp2⟩ := ghost_lock_thin_of_six_exclusions H4 H7 (K / 3 ^ v3 K) hu hray (v3 K)
      have hpK : d p (4 ^ K) = 2 := by rw [hspec]; exact hp2
      exact hsh p hpK
  exact R1D.erdos_ternary_2_of_gate hgate

/-! ### Section 9 — the lane form: the six-exclusion lane is proved; what remains -/

/-- A covered anchor is paid: `4 ^ c < 3 ^ (k + 1)`. -/
theorem anchor_paid (c k : Nat) (hanch : c = 0 ∨ c = 1 ∨ c = 4) (hdeg : R6A.deg c ≤ k) :
    4 ^ c < 3 ^ (k + 1) := by
  have h1 := (R11A.deg_spec c hanch).1
  have h2 : R11A.deg c ≤ k := by rw [R11A.deg_eq c]; exact hdeg
  have h3 : 3 ^ (R11A.deg c + 1) ≤ 3 ^ (k + 1) := R1A.three_pow_le (by omega)
  omega

/-- THE SIX-EXCLUSION LANE IS PROVED.  If a covered representation `m = c + 3 ^ k · j` of `m`
(c ∈ {0, 1, 4}, paid scale) has a core `j · 4 ^ c` that is thin for one of the four non-pinned
riders `{+1, +7, −5, +5}`, then `m` is not a shadow: `4 ^ m` carries the digit 2 in row `k + 1`
(riders `+1, +7, −5`), in row `k + 2` (rider `+5`, k ≥ 1) or in row 7 (rider `+5`, k = 0: the
kernel receipt).  No hypothesis. -/
theorem six_exclusion_lane : R6A.SixExclusionLane := by
  intro m c k j hcov s m' hr hthin
  obtain ⟨heq, hanch, _, hdeg, _⟩ := hcov
  have hs : s = 0 ∨ s = 1 := R10B.sixRider_sign s m' hr
  have hlt : 4 ^ c < 3 ^ (k + 1) := anchor_paid c k hanch hdeg
  have finish : ∀ p : Nat, d p (4 ^ m) = 2 → ¬ R4D.Shadow m := by
    intro p hfire hsh
    exact hsh p hfire
  have hw : ∀ i : Nat, i ≤ k → d (k + 1 + i) (4 ^ m) = R11A.uStarMulDigit (j * 4 ^ c) i := by
    intro i hi
    have h := R13A.spine_window_read_all c k j hlt i hi
    rw [heq]
    exact h
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h0 := hw 0 (Nat.zero_le k)
    rw [Nat.add_zero, window_digit_head_two targets_level_one.1 (thin_level 0 1 (j * 4 ^ c) 1 hs hthin)] at h0
    exact finish (k + 1) h0
  · have h0 := hw 0 (Nat.zero_le k)
    rw [Nat.add_zero, window_digit_head_two targets_level_one.2.1 (thin_level 0 7 (j * 4 ^ c) 1 hs hthin)] at h0
    exact finish (k + 1) h0
  · have h0 := hw 0 (Nat.zero_le k)
    rw [Nat.add_zero, window_digit_head_two targets_level_one.2.2 (thin_level 1 5 (j * 4 ^ c) 1 hs hthin)] at h0
    exact finish (k + 1) h0
  · by_cases hk : k = 0
    · have hc : c = 0 := by
        rcases hanch with rfl | rfl | rfl
        · rfl
        · rw [R6A.deg_receipts.2.1] at hdeg; omega
        · rw [R6A.deg_receipts.2.2] at hdeg; omega
      subst hk
      subst hc
      rw [Nat.pow_zero, Nat.mul_one] at hthin
      have hrec := fires_m5_head7_zero j hthin
      have hm : m = j := by
        simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at heq
        exact heq
      have h7 : d 7 (4 ^ m) = 2 := by
        rw [hm]
        simpa only [Nat.pow_zero, Nat.one_mul] using hrec.1
      exact finish 7 h7
    · have h1 := hw 1 (by omega)
      rw [window_digit_head_seven _ (thin_level 0 5 (j * 4 ^ c) 2 hs hthin)] at h1
      refine finish (k + 2) ?_
      rw [show k + 2 = k + 1 + 1 from by omega]
      exact h1

/-- THE LANE FORM OF THE MODULE.  With the six-exclusion lane proved, the gate is equivalent to the
conjunction of the parity-staircase lane and the u*-stratum lane. -/
theorem gate_iff_stair_ustar : R1D.Gate ↔ R6A.ParityStaircaseLane ∧ R6A.UstarLane := by
  rw [← R12B.lanes_iff_gate]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨six_exclusion_lane, h.1, h.2⟩⟩

/-- Erdős ternary-2 from the parity-staircase lane and the u*-stratum lane (the six-exclusion lane
is proved). -/
theorem erdos_of_stair_ustar (Hstair : R6A.ParityStaircaseLane) (Hustar : R6A.UstarLane) :
    R1D.ErdosTernary2 :=
  R6A.comparator_of_dispatch six_exclusion_lane Hstair Hustar

/-- Erdős ternary-2 from the parity-staircase lane and the socket (the six-exclusion lane is proved). -/
theorem erdos_of_stair_socket (Hstair : R6A.ParityStaircaseLane) (Hsocket : R6A.ustar_socket) :
    R1D.ErdosTernary2 :=
  R6A.comparator_of_socket six_exclusion_lane Hstair Hsocket

/-- THE MODULE STATEMENT (`six_exclusion_of_lanes`).  What this module proves and what remains:
(1) the six-exclusion lane is proved — so the gate is the conjunction of the parity-staircase lane
and the u*-stratum lane (`gate_iff_stair_ustar`), and Erdős ternary-2 follows from those two lanes
(`erdos_of_stair_ustar`); (2) along the route of the monolith, Erdős ternary-2 follows from the two
firing hypotheses of the pins and the residual ghost compression (`full_erdos_of_six_exclusions`).
The three remaining inputs are the `def … : Prop` hypotheses of Section 7. -/
theorem six_exclusion_of_lanes :
    R6A.SixExclusionLane ∧
      (R1D.Gate ↔ R6A.ParityStaircaseLane ∧ R6A.UstarLane) ∧
      (Head4Fire → Head1Fire → ResidualGhostCompression → R1D.ErdosTernary2) :=
  ⟨six_exclusion_lane, gate_iff_stair_ustar, fun h4 h7 hc => full_erdos_of_six_exclusions h4 h7 hc⟩

end R16A

/-! ### Audit: axioms of the main theorems of this file -/

#print axioms R16A.head1Row_law
#print axioms R16A.head4Row_pos
#print axioms R16A.head7Row_pos
#print axioms R16A.head1Row_pos
#print axioms R16A.thin_level
#print axioms R16A.thin_mod
#print axioms R16A.two_mul_half
#print axioms R16A.thin_half_residue
#print axioms R16A.thin_window_digit
#print axioms R16A.targets_level_one
#print axioms R16A.window_digit_head_two
#print axioms R16A.window_digit_head_seven
#print axioms R16A.window_digit_head_seven_zero
#print axioms R16A.target_pin
#print axioms R16A.pin_one_product
#print axioms R16A.window_digit_pin_one
#print axioms R16A.pin_seven_residue
#print axioms R16A.window_digit_pin_seven_zero
#print axioms R16A.window_digit_pin_seven
#print axioms R16A.window_zero
#print axioms R16A.rows_zero
#print axioms R16A.fires_m1_head5
#print axioms R16A.first_two_m1_head5
#print axioms R16A.fires_m7_head8
#print axioms R16A.first_two_m7_head8
#print axioms R16A.fires_mm5_head2
#print axioms R16A.first_two_mm5_head2
#print axioms R16A.level_of_mod
#print axioms R16A.core_of_level
#print axioms R16A.e_six_mod_seven
#print axioms R16A.riderCore_seven_receipts
#print axioms R16A.riderCore_eight_receipt
#print axioms R16A.riderCore_three_receipt
#print axioms R16A.riderCore_nine_receipt
#print axioms R16A.receipt_m5
#print axioms R16A.receipt_mm1
#print axioms R16A.receipt_mm7_0
#print axioms R16A.receipt_mm7_1
#print axioms R16A.receipt_mm7_2
#print axioms R16A.fired_classes_table
#print axioms R16A.mod_scale
#print axioms R16A.rows_of_receipt
#print axioms R16A.fires_m5_head7_zero
#print axioms R16A.fires_m5_head7
#print axioms R16A.first_two_m5_head7
#print axioms R16A.u_mod_three_pin_one
#print axioms R16A.v3_pin_one
#print axioms R16A.u_mod_three_pin_seven
#print axioms R16A.v3_pin_seven
#print axioms R16A.break_zero
#print axioms R16A.window_clean_pin_one
#print axioms R16A.window_clean_pin_seven
#print axioms R16A.pin_one_receipt
#print axioms R16A.pin_seven_receipts
#print axioms R16A.pin_one_receipts
#print axioms R16A.pin_seven_receipt_three
#print axioms R16A.riderCore_one_one_five
#print axioms R16A.riderCore_one_one_six
#print axioms R16A.riderCore_one_one_nine
#print axioms R16A.receipt_mm1_1
#print axioms R16A.receipt_mm1_2
#print axioms R16A.receipt_mm1_3
#print axioms R16A.receipt_mm7_3
#print axioms R16A.rider_window_head4
#print axioms R16A.rider_window_head1
#print axioms R16A.fires_mm1_head4
#print axioms R16A.first_two_mm1_head4
#print axioms R16A.fires_mm7_head1
#print axioms R16A.first_two_mm7_head1
#print axioms R16A.pin_one_dead_of_fire
#print axioms R16A.pin_seven_dead_of_fire
#print axioms R16A.mod_eq_dotSum
#print axioms R16A.dotSum_congr
#print axioms R16A.mod_eq_of_digits
#print axioms R16A.ghostRay_iff
#print axioms R16A.ghost_congr
#print axioms R16A.thin_pin_of_congr
#print axioms R16A.thin_six_of_congr
#print axioms R16A.ghost_lock_thin
#print axioms R16A.ghost_lock_thin_of_six_exclusions
#print axioms R16A.full_erdos_of_six_exclusions
#print axioms R16A.anchor_paid
#print axioms R16A.six_exclusion_lane
#print axioms R16A.gate_iff_stair_ustar
#print axioms R16A.erdos_of_stair_ustar
#print axioms R16A.erdos_of_stair_socket
#print axioms R16A.six_exclusion_of_lanes
