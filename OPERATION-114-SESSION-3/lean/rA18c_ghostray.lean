/-
rA18c_ghostray.lean — SELECTOR ROUND r18c — THE GHOST RAY AND THE DIAGONAL READ IN CORE LEAN, WITH
THE CONGRUENCE FORM, THE RIGIDITY AND THE RECEIPTS TO THE GATE (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `r1b_runs`, `r1d_statement`, `r4d_element`, `r5b_order`,
`r6a_selector`, `r6c_cube`, `r8c_omegatail`, `r10b_rider`, `rA11a_ustar`, `rA15a_tower`,
`rA16a_sixexclusions`, `rA16b_parity`, all of them earlier lane modules).  No placeholders, no new
axioms, no kernel-bypass tactics, no `exponentiation.threshold` option.  The kernel evaluates closed
constants only (the residues `e 2 % 27`, `e 3 % 81`, the nine-entry residue tables below 9 or 27,
the three small cores 1, 2, 4); the witness powers `4 ^ 9` and `4 ^ 108` are read through the
uniform fire laws, never formed.

THE PORTS (full core proofs).
  Part 1 — `GSTGhostRayExclusion.lean` (10 declarations): the ghost ray is `R16A.GhostRay` (its
    definition is the monolith's with `c = e`), the dictionary `c_eq_lteCoeff`, the coefficient
    stabilization `c_stable`, the all-ones tail shape `ghost_residue_shape`, the finite congruence
    `ghost_congruence`, the tower lock `ghost_tower_lock`, the Mahler witness `ghost_witness`, its
    convergence `ghost_convergence`, the unit head `ghost_head_unit` and the three-free
    decomposition `exists_three_free_decomp`.
  Part 2 — `GSTDiagonalRead.lean` (23 declarations): the engine (`binom_two_term`, `add_mod_of_dvd`,
    `div_pow_add`, `digit3_mod_congr`, `pow_cut_dvd`, `mod_dvd_modeq`), the window law
    `diagonal_window_law`, the front law `window_subsumes_front`, the frozen diagonal
    (`lteCoeff_succ_mod`, `lteCoeff_stable`, `lteCoeff_mod9/27/81`), the three fire families
    `window_fire_level1/2/3`, the receipts `fire_nine_row_four`, `fire_108_row_seven`,
    `no22_four_pow_108`, the valuation cut `valuation_decomp`, the dust `WindowCleanDust`, the
    triage `every_exponent_fires`, the kill of its complement `no22_of_not_dust`, the act
    `the_act_of_dust_empty`, the gate `gate_of_dust_empty` and the assembled receipt
    `the_diagonal_read_receipt`.
  Part 3 — the level dust `DustAt` of `GSTTailFInfiniteRead.lean` (child residue, inheritance,
    firing child, surviving child, base, immortality).

THE NEW LAWS (the content of this seat).
  * `ghost_iff_linear` : the ghost ray IS the linear congruence `2 · (e s · u) + 9 ≡ 2 · a
    [MOD 3 ^ (s + 1)]` at every level `s + 1 ≥ 3`, with the head `a = (e 1 · u) % 9` (both
    directions).
  * `ghost_iff_congr` : the integer form, `2 u (4 ^ (3 ^ s) − 1) − (2 a − 9) · 3 ^ (s + 1) =
    3 ^ (2 s + 2) · m` for every `s ≥ 2` (both directions, no hypothesis on `u`).  The task's form
    `GhostRay u ↔ ¬ 3 ∣ u → …` is refuted at `u = 0` (`ghost_iff_congr_free` is the corrected
    implication form).
  * `ghost_rigid` : two ghost rays with the same head coincide; so there is at most one natural
    ghost ray per head, at most six three-free natural ghost rays.
  * `ghost_window_dodge`, `ghost_iff_dust_and_dodge` : a ghost ray dodges its own window at every
    sheet (the dodge digit is 1 for a core divisible by 3 and 0 otherwise), so for a three-free
    core the ghost ray is exactly "dust and window dodge".
  * `ghost_mod_27`, `ghost_mod_27_of_dvd`, `ghost_three_mul_iff`, `ghost_three_mul`,
    `ghost_nine_mul`, `ghost_no_27_mul` : the valuation structure (a ghost ray is divisible by 3
    at most twice; the divisible ones are the triples of the three-free ghost rays of heads 5 and
    4, and their triples).
  * `ghost_of_thin`, `ghost_iff_thin`, `thin_head` : for a three-free core, riding the ghost ray
    with head `a` IS being thin for the rider of head `a` (the converse of R16A's ghost lock).
  * `no_small_ghost`, `gate_of_no_free_ghost`, `gate_of_no_natural_ghost`,
    `gate_of_no_natural_pin`, `no_natural_pin_of_no_ghost` : the receipts to the gate.

REFUTED FORMS (exact arithmetic, `../scripts/r18c_check.py`, smallest counterexamples).
  * `GhostRay u ↔ (¬ 3 ∣ u → ∀ s ≥ 2, [the integer congruence])` is false: at `u = 0` the right
    side is true (the implication is vacuous) and `GhostRay 0` is false (`(e 2 · 0) % 27 = 0 < 9`).
    Corrected: `ghost_iff_congr` (no hypothesis) and `ghost_iff_congr_free` (implication on both
    sides).
  * `GhostRay u → u % 3 = 1` is not decidable by a finite receipt (no natural ghost ray is known
    and none is excluded); its level-3 truncation `(e 2 · u) % 27 ∈ [9, 18) → u % 3 = 1` is refuted
    at `u = 6` (`96 % 27 = 15`, `u % 3 = 0`), and the three-free truncation at `u = 11`
    (`176 % 27 = 14`, `u % 3 = 2`).  The provable structure is `ghost_mod_27_of_dvd` and
    `ghost_three_mul_iff`.
  * "For every `K`, `¬ WindowCleanDust K → ¬ quiet (4 ^ K)`" (the monolith's `no22_of_not_dust`
    without its bound) is false at `K = 0`: `4 ^ 0 = 1` is quiet and `WindowCleanDust 0` is false
    (it asks for `u % 3 = 1` with `0 = 3 ^ v · u`).  The bound `0 < K` suffices
    (`no22_of_not_dust`); the monolith's `8 ≤ K` is kept in `the_act_of_dust_empty`.
-/

import spine
import r1b_runs
import r1d_statement
import r4d_element
import r5b_order
import r6a_selector
import r6c_cube
import r8c_omegatail
import r10b_rider
import rA11a_ustar
import rA15a_tower
import rA16a_sixexclusions
import rA16b_parity

-- The default-sized heartbeat budget: every proof here is a short computation; a proof that
-- needed more would be a sign of a runaway tactic, not of a deep argument.
set_option maxHeartbeats 1000000
set_option maxRecDepth 65536

namespace R18C

open R8C

/-! ### Part 0 — arithmetic helpers -/

/-- `3 ^ N` exceeds `N` at every index. -/
theorem three_pow_gt_self (N : Nat) : N < 3 ^ N := by
  induction N with
  | zero => decide
  | succ N ih =>
      have h1 : 3 ^ (N + 1) = 3 ^ N * 3 := Nat.pow_succ 3 N
      have h2 : 1 ≤ 3 ^ N := Nat.one_le_pow _ 3 (by decide)
      omega

/-- `9 < 3 ^ k` for `3 ≤ k`. -/
theorem pow9_lt {k : Nat} (hk : 3 ≤ k) : 9 < 3 ^ k := by
  have h3 : (3 : Nat) ^ 3 = 27 := by decide
  have h : 27 ≤ 3 ^ k := by rw [← h3]; exact Nat.pow_le_pow_right (by decide) hk
  omega

/-- The head of a ghost ray is a residue modulo 9. -/
theorem head_lt (u : Nat) : (e 1 * u) % 9 < 9 := Nat.mod_lt _ (by decide)

/-- Twice the head stays below `3 ^ k` for `3 ≤ k` (`27 ≤ 3 ^ k` and the head is below 9). -/
theorem two_head_lt {u k : Nat} (hk : 3 ≤ k) : 2 * ((e 1 * u) % 9) < 3 ^ k := by
  have h1 := head_lt u
  have h3 : (3 : Nat) ^ 3 = 27 := by decide
  have h2 : 27 ≤ 3 ^ k := by rw [← h3]; exact Nat.pow_le_pow_right (by decide) hk
  omega

/-- Cast of a natural power to the integers. -/
theorem int_cast_pow (b n : Nat) : ((b ^ n : Nat) : Int) = (b : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Nat.pow_succ, Int.natCast_mul, ih, Int.pow_succ] <;>
        simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

/-- The cast of a power of 3, in numeral form: `(3 : Int) ^ n` is the cast of `3 ^ n`. -/
theorem int_cast_pow_three (n : Nat) : (3 : Int) ^ n = ((3 ^ n : Nat) : Int) := by
  have h3 : ((3 : Nat) : Int) = (3 : Int) := by decide
  have h := (int_cast_pow 3 n).symm
  rw [h3] at h
  exact h

/-- A positive natural, cast to the integers and multiplied by a positive integer, stays positive. -/
theorem int_cast_mul_pos {An : Nat} (hAn : 0 < An) {z : Int} (hz : 0 < z) :
    0 < ((An : Nat) : Int) * z := by
  obtain ⟨w, hw0, hwz⟩ : ∃ w : Nat, 0 < w ∧ (w : Int) = z := by
    refine ⟨Int.toNat z, ?_, Int.toNat_of_nonneg (by omega)⟩
    rcases Nat.eq_zero_or_pos (Int.toNat z) with h0 | hpos
    · exfalso
      have h1 : ((Int.toNat z : Nat) : Int) = z := Int.toNat_of_nonneg (by omega)
      rw [h0] at h1
      omega
    · exact hpos
  rw [← hwz, ← Int.natCast_mul]
  exact Int.ofNat_lt.mpr (Nat.mul_pos hAn hw0)

/-- Cancellation of a positive natural cast in the integers. -/
theorem int_cast_mul_cancel {An : Nat} (hAn : 0 < An) {x y : Int}
    (h : ((An : Nat) : Int) * x = ((An : Nat) : Int) * y) : x = y := by
  by_cases hne : x = y
  · exact hne
  have h1 : ((An : Nat) : Int) * (x - y) = 0 := by rw [Int.mul_sub, h, Int.sub_self]
  have h2 : ((An : Nat) : Int) * (y - x) = 0 := by rw [Int.mul_sub, h, Int.sub_self]
  have hxy : x - y ≠ 0 := by
    intro h0
    apply hne
    omega
  by_cases hle : 0 ≤ x - y
  · have hlt : 0 < x - y := by omega
    have hpos := int_cast_mul_pos hAn hlt
    rw [h1] at hpos
    omega
  · have hp : 0 < y - x := by omega
    have hpos := int_cast_mul_pos hAn hp
    rw [h2] at hpos
    omega

/-- A natural that equals a positive natural cast times an integer is a natural multiple of it, and
the integer factor is a natural. -/
theorem nat_cast_mul_eq {An Zn : Nat} (hAn : 0 < An) {m : Int}
    (h : (Zn : Int) = ((An : Nat) : Int) * m) : ∃ q : Nat, m = (q : Int) ∧ Zn = An * q := by
  by_cases hm : 0 ≤ m
  · have hm' : ((Int.toNat m : Nat) : Int) = m := Int.toNat_of_nonneg hm
    refine ⟨Int.toNat m, hm'.symm, ?_⟩
    apply Int.ofNat_inj.mp
    calc (Zn : Int) = ((An : Nat) : Int) * m := h
      _ = ((An : Nat) : Int) * ((Int.toNat m : Nat) : Int) := by rw [hm']
      _ = ((An * Int.toNat m : Nat) : Int) := (Int.natCast_mul An (Int.toNat m)).symm
  · exfalso
    have hneg : 0 < -m := by omega
    have hpos := int_cast_mul_pos hAn hneg
    have hzero : ((An : Nat) : Int) * m + ((An : Nat) : Int) * -m = 0 := by
      rw [← Int.mul_add, Int.add_right_neg, Int.mul_zero]
    have hle : 0 ≤ (Zn : Int) := Int.natCast_nonneg Zn
    omega

/-- The two ring rearrangements of the tower lock, as explicit rewrites: `2 U (Q E) = Q (2 (E U))`
and `(2 a − 9) Q = Q (2 a) − Q 9`. -/
theorem int_lock_rearrange (Q U E a : Int) : 2 * U * (Q * E) = Q * (2 * (E * U)) := by
  calc 2 * U * (Q * E) = 2 * U * Q * E := by rw [Int.mul_assoc (2 * U) Q E]
    _ = Q * (2 * U) * E := by rw [Int.mul_comm (2 * U) Q]
    _ = Q * (2 * U * E) := by rw [Int.mul_assoc Q (2 * U) E]
    _ = Q * (2 * (U * E)) := by rw [Int.mul_assoc 2 U E]
    _ = Q * (2 * (E * U)) := by rw [Int.mul_comm U E]

theorem int_lock_rearrange_sub (Q a : Int) : (2 * a - 9) * Q = Q * (2 * a) - Q * 9 := by
  rw [Int.sub_mul, Int.mul_comm (2 * a) Q, Int.mul_comm 9 Q]

/-- The algebra of the tower lock, forward: from `2 E U + 9 = 2 a + Q M` follows
`2 U (Q E) − (2 a − 9) Q = Q Q M` over the integers. -/
theorem int_lock_algebra (Q U E a M : Int) (h : 2 * (E * U) + 9 = 2 * a + Q * M) :
    2 * U * (Q * E) - (2 * a - 9) * Q = Q * Q * M := by
  have h' : Q * (2 * (E * U)) + Q * 9 = Q * (2 * a) + Q * (Q * M) := by
    have h0 : Q * (2 * (E * U) + 9) = Q * (2 * a + Q * M) := by rw [h]
    rw [Int.mul_add Q (2 * (E * U)) 9, Int.mul_add Q (2 * a) (Q * M)] at h0
    exact h0
  rw [int_lock_rearrange Q U E a, int_lock_rearrange_sub Q a, Int.mul_assoc Q Q M]
  omega

/-- The algebra of the tower lock, backward: the lock with a natural difference `Z` forces
`Q · Z = Q · (Q · M)`. -/
theorem int_lock_cancel (Q U E a M Z : Int) (h : 2 * (E * U) + 9 = 2 * a + Z)
    (hlock : 2 * U * (Q * E) - (2 * a - 9) * Q = Q * Q * M) : Q * Z = Q * (Q * M) := by
  have h' : Q * (2 * (E * U)) + Q * 9 = Q * (2 * a) + Q * Z := by
    have h0 : Q * (2 * (E * U) + 9) = Q * (2 * a + Z) := by rw [h]
    rw [Int.mul_add Q (2 * (E * U)) 9, Int.mul_add Q (2 * a) Z] at h0
    exact h0
  rw [int_lock_rearrange Q U E a, int_lock_rearrange_sub Q a, Int.mul_assoc Q Q M] at hlock
  omega

/-- Digit `j` of a number whose window of `j + 1` columns has residue `c` with `c / 3 ^ j = 2`. -/
theorem digit_of_window (j x c : Nat) (h : x % 3 ^ (j + 1) = c) (hc : c / 3 ^ j = 2) : d j x = 2 := by
  rw [← R15A.window_digit x j, h, hc]

/-- The residue of `u · e v` from the residues of its factors modulo `3 ^ n`. -/
theorem mul_mod_class (u v n c r : Nat) (hu : u % 3 ^ n = c) (hv : e v % 3 ^ n = r) :
    (u * e v) % 3 ^ n = (c * r) % 3 ^ n := by
  rw [Nat.mul_mod u (e v) (3 ^ n), hu, hv]

/-- Moving a residue under a doubled summand: `(2 X + 9) % 3 ^ k = (2 (X % 3 ^ k) + 9) % 3 ^ k`
when `9 < 3 ^ k`. -/
theorem mod_add_nine (X k : Nat) (hk : 9 < 3 ^ k) :
    (2 * X + 9) % 3 ^ k = (2 * (X % 3 ^ k) + 9) % 3 ^ k := by
  have h9 : (9 : Nat) % 3 ^ k = 9 := Nat.mod_eq_of_lt hk
  have h2 : (2 : Nat) % 3 ^ k = 2 := Nat.mod_eq_of_lt (by omega)
  have hA : (2 * X) % 3 ^ k = (2 * (X % 3 ^ k)) % 3 ^ k := by
    rw [Nat.mul_mod 2 X (3 ^ k), h2]
  calc (2 * X + 9) % 3 ^ k = ((2 * X) % 3 ^ k + 9 % 3 ^ k) % 3 ^ k := Nat.add_mod _ _ _
    _ = (2 * (X % 3 ^ k) % 3 ^ k + 9 % 3 ^ k) % 3 ^ k := by rw [hA]
    _ = (2 * (X % 3 ^ k) % 3 ^ k + 9) % 3 ^ k := by rw [h9]
    _ = (2 * (X % 3 ^ k) + 9) % 3 ^ k := Nat.mod_add_mod (2 * (X % 3 ^ k)) (3 ^ k) 9

/-- The digit of a window lying in the exact middle third is 1. -/
theorem digit_one_of_middle (x n : Nat) (hlo : 3 ^ n ≤ x % 3 ^ (n + 1))
    (hhi : x % 3 ^ (n + 1) < 2 * 3 ^ n) : d n x = 1 := by
  have hs := R1B.mod_split x n
  have hlt : x % 3 ^ n < 3 ^ n := Nat.mod_lt _ (three_pow_pos n)
  have hd : d n x < 3 := digit_lt n x
  rcases Nat.lt_or_ge (d n x) 1 with h0 | h1
  · rw [show d n x = 0 from by omega, Nat.mul_zero, Nat.zero_add] at hs
    omega
  · rcases Nat.lt_or_ge (d n x) 2 with h1' | h2
    · omega
    · rw [show d n x = 2 from by omega, Nat.mul_two] at hs
      omega

/-! ### Part 1 — the ghost ray (the port of `GSTGhostRayExclusion.lean`) -/

/-- DICTIONARY (the monolith's `c_eq_lteCoeff`): the tower coefficient `c` is the cascade unit `e`. -/
theorem c_eq_lteCoeff (n : Nat) : R8C.lteCoeff n = e n := R8C.lteCoeff_eq n

/-- COEFFICIENT STABILIZATION (the monolith's `c_stable`): `e w ≡ e v [MOD 3 ^ (v + 1)]` for
`v ≤ w`. -/
theorem c_stable (v w : Nat) (hw : v ≤ w) : e w % 3 ^ (v + 1) = e v % 3 ^ (v + 1) :=
  R11A.e_congr_mod v w hw

/-- THE LINEAR CONGRUENCE OF A GHOST RAY: for every level `n ≥ 1`,
`2 · (e (n − 1) · u) + 9 ≡ 2 · a [MOD 3 ^ n]` with the head `a = (e 1 · u) % 9`.  This is the
congruence `ghost_congr` of R16A with its right side rewritten as the head. -/
theorem ghost_linear_congr (u : Nat) (hg : R16A.GhostRay u) (n : Nat) (hn : 1 ≤ n) :
    (2 * (e (n - 1) * u) + 9) % 3 ^ n = (2 * ((e 1 * u) % 9)) % 3 ^ n := by
  have h := R16A.ghost_congr u ((R16A.ghostRay_iff u).mp hg) n hn
  have hprod : 2 * u * e (n - 1) = 2 * (e (n - 1) * u) := by nring
  rw [hprod] at h
  -- the head is `D₀ + 3 D₁`, the two low u*-multiple digits of `u`
  have hD0 : R11A.uStarMulDigit u 0 = u % 3 := R11A.uStarMulDigit_head u
  have hsplit := R1B.mod_split (u * e 1) 1
  have hpow2 : (3 : Nat) ^ (1 + 1) = 9 := by decide
  have hpow1 : (3 : Nat) ^ 1 = 3 := by decide
  have hd1 : d 1 (u * e 1) = R11A.uStarMulDigit u 1 := rfl
  have hd0 : (u * e 1) % 3 ^ 1 = R11A.uStarMulDigit u 0 := by
    rw [hpow1, ← R1B.digit_zero]
    exact R11A.uStarMulDigit_level u 0 1 (by omega)
  rw [hpow2, hpow1, hd1, hd0, hD0, Nat.mul_comm (u : Nat) (e 1)] at hsplit
  rw [hD0] at h
  rw [hsplit, Nat.add_comm (3 * R11A.uStarMulDigit u 1) (u % 3)]
  exact h

/-- The linear congruence read at the residue of the window: for a ghost ray and `k ≥ 3`,
`(2 · ((e (k − 1) · u) % 3 ^ k) + 9) % 3 ^ k = 2 · a`. -/
theorem ghost_window_congr (u : Nat) (hg : R16A.GhostRay u) (k : Nat) (hk : 3 ≤ k) :
    (2 * ((e (k - 1) * u) % 3 ^ k) + 9) % 3 ^ k = 2 * ((e 1 * u) % 9) := by
  rw [← Nat.mod_eq_of_lt (two_head_lt hk), ← mod_add_nine (e (k - 1) * u) k (pow9_lt hk)]
  exact ghost_linear_congr u hg k (by omega)

/-- THE SHAPE FROM THE CONGRUENCE: if `a < 9`, `3 ≤ k` and the doubled residue of `X` modulo
`3 ^ k` is `2 a`, then `2 · (X % 3 ^ k) + 9 = 2 a + 3 ^ k`. -/
theorem shape_of_congr (X a k : Nat) (hk : 3 ≤ k) (ha : a < 9)
    (h : (2 * (X % 3 ^ k) + 9) % 3 ^ k = 2 * a) : 2 * (X % 3 ^ k) + 9 = 2 * a + 3 ^ k := by
  have hk9 : 9 < 3 ^ k := pow9_lt hk
  have hdm := Nat.div_add_mod (2 * (X % 3 ^ k) + 9) (3 ^ k)
  obtain ⟨t, ht⟩ : ∃ t, 2 * (X % 3 ^ k) + 9 = 3 ^ k * t + 2 * a :=
    ⟨(2 * (X % 3 ^ k) + 9) / 3 ^ k, by omega⟩
  have hr : X % 3 ^ k < 3 ^ k := Nat.mod_lt _ (three_pow_pos k)
  have htle : t ≤ 2 := by
    rcases Nat.lt_or_ge t 3 with hlt | hge
    · omega
    · have h3 : 3 ^ k * 3 ≤ 3 ^ k * t := Nat.mul_le_mul_left _ (by omega)
      omega
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero, Nat.zero_add] at ht
    omega
  have ht2 : t ≠ 2 := by
    intro h2
    rw [h2] at ht
    omega
  have ht1 : t = 1 := by omega
  rw [ht1, Nat.mul_one] at ht
  omega

/-- THE MIDDLE THIRD FROM THE CONGRUENCE: if `a < 9`, `3 ≤ k` and the doubled residue of `X`
modulo `3 ^ k` is `2 a`, then the residue of `X` lies in the exact middle third of its window. -/
theorem middle_third_of_congr (X a k : Nat) (hk : 3 ≤ k) (ha : a < 9)
    (h : (2 * (X % 3 ^ k) + 9) % 3 ^ k = 2 * a) :
    3 ^ (k - 1) ≤ X % 3 ^ k ∧ X % 3 ^ k < 2 * 3 ^ (k - 1) := by
  have hs := shape_of_congr X a k hk ha h
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.pow_succ]
    nring
  have hkm : 9 ≤ 3 ^ (k - 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
  constructor <;> omega

/-- THE GHOST RAY IN LINEAR FORM (both directions).  `u` rides a ghost ray exactly when
`2 · (e (n − 1) · u) + 9 ≡ 2 · a [MOD 3 ^ n]` at every level `n ≥ 3`, where `a = (e 1 · u) % 9`
is the head. -/
theorem ghost_iff_linear (u : Nat) :
    R16A.GhostRay u ↔
      ∀ n : Nat, 3 ≤ n → (2 * (e (n - 1) * u) + 9) % 3 ^ n = (2 * ((e 1 * u) % 9)) % 3 ^ n := by
  constructor
  · intro hg n hn
    exact ghost_linear_congr u hg n (by omega)
  · intro h k hk
    have hk9 : 9 < 3 ^ k := pow9_lt hk
    have h' : (2 * ((e (k - 1) * u) % 3 ^ k) + 9) % 3 ^ k = 2 * ((e 1 * u) % 9) := by
      rw [← Nat.mod_eq_of_lt (two_head_lt hk), ← h k hk, mod_add_nine (e (k - 1) * u) k hk9]
    exact middle_third_of_congr (e (k - 1) * u) ((e 1 * u) % 9) k hk (head_lt u) h'

/-- THE ALL-ONES TAIL SHAPE (the monolith's `ghost_residue_shape`).  A ghost ray forces the residue
of `e (k − 1) · u` modulo `3 ^ k` to be the all-ones tail with the head `a`:
`2 · ((e (k − 1) · u) % 3 ^ k) + 9 = 2 · a + 3 ^ k` for every `k ≥ 3`. -/
theorem ghost_residue_shape (u : Nat) (hg : R16A.GhostRay u) (k : Nat) (hk : 3 ≤ k) :
    2 * ((e (k - 1) * u) % 3 ^ k) + 9 = 2 * ((e 1 * u) % 9) + 3 ^ k :=
  shape_of_congr (e (k - 1) * u) ((e 1 * u) % 9) k hk (head_lt u) (ghost_window_congr u hg k hk)

/-- THE FINITE GHOST CONGRUENCE (the monolith's `ghost_congruence`, document (5.5)): for every
`k ≥ 3` there is a natural `m` with `2 · (e (k − 1) · u) + 9 = 2 · a + 3 ^ k · m`. -/
theorem ghost_congruence (u : Nat) (hg : R16A.GhostRay u) (k : Nat) (hk : 3 ≤ k) :
    ∃ m : Nat, 2 * (e (k - 1) * u) + 9 = 2 * ((e 1 * u) % 9) + 3 ^ k * m := by
  have hshape := ghost_residue_shape u hg k hk
  have hd := Nat.div_add_mod (e (k - 1) * u) (3 ^ k)
  have hsplit : 3 ^ k * (2 * (e (k - 1) * u / 3 ^ k) + 1) =
      2 * (3 ^ k * (e (k - 1) * u / 3 ^ k)) + 3 ^ k := by nring
  refine ⟨2 * (e (k - 1) * u / 3 ^ k) + 1, ?_⟩
  rw [hsplit]
  omega

/-- THE TOWER LOCK (the monolith's `ghost_tower_lock`, document (7.1)).  For every `s ≥ 2` the
integer `2 u (4 ^ (3 ^ s) − 1) − (2 a − 9) · 3 ^ (s + 1)` is a multiple of `3 ^ (2 s + 2)`. -/
theorem ghost_tower_lock (u : Nat) (hg : R16A.GhostRay u) (s : Nat) (hs : 2 ≤ s) :
    ∃ m : Int, (2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1)
        - (2 * (((e 1 * u) % 9 : Nat) : Int) - 9) * (3 : Int) ^ (s + 1))
      = (3 : Int) ^ (2 * s + 2) * m := by
  obtain ⟨m₀, hm₀⟩ := ghost_congruence u hg (s + 1) (by omega)
  rw [show s + 1 - 1 = s from by omega] at hm₀
  have hP : (4 : Int) ^ (3 ^ s) = 1 + ((3 ^ (s + 1) : Nat) : Int) * ((e s : Nat) : Int) := by
    calc (4 : Int) ^ (3 ^ s) = ((4 ^ (3 ^ s) : Nat) : Int) := (int_cast_pow 4 (3 ^ s)).symm
      _ = ((1 + 3 ^ (s + 1) * e s : Nat) : Int) := by rw [pow4_3s_eq s]
      _ = 1 + ((3 ^ (s + 1) : Nat) : Int) * ((e s : Nat) : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int]
  have hP' : (4 : Int) ^ (3 ^ s) - 1 = ((3 ^ (s + 1) : Nat) : Int) * ((e s : Nat) : Int) := by omega
  have hQ : (3 : Int) ^ (s + 1) = ((3 ^ (s + 1) : Nat) : Int) := int_cast_pow_three (s + 1)
  have hRN : 3 ^ (2 * s + 2) = 3 ^ (s + 1) * 3 ^ (s + 1) := by
    rw [show 2 * s + 2 = (s + 1) + (s + 1) from by omega, Nat.pow_add]
  have hR : (3 : Int) ^ (2 * s + 2) =
      ((3 ^ (s + 1) : Nat) : Int) * ((3 ^ (s + 1) : Nat) : Int) := by
    rw [int_cast_pow_three (2 * s + 2), hRN, Int.natCast_mul]
  have hcast : ((2 * (e s * u) + 9 : Nat) : Int) =
      ((2 * ((e 1 * u) % 9) + 3 ^ (s + 1) * m₀ : Nat) : Int) := by rw [hm₀]
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at hcast
  refine ⟨m₀, ?_⟩
  rw [hP', hQ, hR]
  exact int_lock_algebra _ _ _ _ _ hcast

/-- THE MAHLER WITNESS (the monolith's `ghost_witness`).  For every `s ≥ 2` the integer
`2 u (4 ^ (3 ^ s) − 1) − (6 a − 27) · 3 ^ s` is a multiple of `3 ^ (2 s + 2)`. -/
theorem ghost_witness (u : Nat) (hg : R16A.GhostRay u) (s : Nat) (hs : 2 ≤ s) :
    ∃ m : Int, (2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1)
        - ((6 * (((e 1 * u) % 9 : Nat) : Int) - 27) * (3 : Int) ^ s))
      = (3 : Int) ^ (2 * s + 2) * m := by
  obtain ⟨m, hm⟩ := ghost_tower_lock u hg s hs
  refine ⟨m, ?_⟩
  -- `(6 a − 27) · P = (2 a − 9) · (P · 3)` over the integers
  have hps : (3 : Int) ^ (s + 1) = ((3 ^ s : Nat) : Int) * (3 : Int) := by
    rw [int_cast_pow_three (s + 1), Nat.pow_succ, Int.natCast_mul,
      show ((3 : Nat) : Int) = (3 : Int) from by decide]
  have hcast : (3 : Int) ^ s = ((3 ^ s : Nat) : Int) := int_cast_pow_three s
  obtain ⟨a, ha⟩ : ∃ a : Int, a = (((e 1 * u) % 9 : Nat) : Int) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Int, P = ((3 ^ s : Nat) : Int) := ⟨_, rfl⟩
  have hring : (6 * a - 27) * P = (2 * a - 9) * (P * (3 : Int)) := by
    rw [Int.sub_mul (6 * a) 27 P, Int.sub_mul (2 * a) 9 (P * (3 : Int)),
      Int.mul_comm P (3 : Int), ← Int.mul_assoc (2 * a) 3 P, Int.mul_assoc 2 a 3,
      Int.mul_comm a 3, ← Int.mul_assoc 2 3 a, ← Int.mul_assoc 9 3 P,
      show (2 : Int) * 3 = 6 from by decide, show (9 : Int) * 3 = 27 from by decide]
  have hWL : (2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1)
      - (6 * (((e 1 * u) % 9 : Nat) : Int) - 27) * ((3 ^ s : Nat) : Int))
      = 2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1)
        - (2 * (((e 1 * u) % 9 : Nat) : Int) - 9) * (((3 ^ s : Nat) : Int) * (3 : Int)) := by
    rw [← ha, ← hP, hring]
  rw [hcast, hWL]
  rw [hps] at hm
  exact hm

/-- THE WITNESS CONVERGENCE (the monolith's `ghost_convergence`).  For every precision `k` there is
a depth `S` such that all deeper witnesses are divisible by `3 ^ k`. -/
theorem ghost_convergence (u : Nat) (hg : R16A.GhostRay u) : ∀ k : Nat, ∃ S : Nat, ∀ s : Nat, S ≤ s →
    (3 : Int) ^ k ∣ (2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1)
      - ((6 * (((e 1 * u) % 9 : Nat) : Int) - 27) * (3 : Int) ^ s)) := by
  intro k
  refine ⟨max 2 k, ?_⟩
  intro s hs
  obtain ⟨m, hm⟩ := ghost_witness u hg s (by omega)
  have hN : 3 ^ (2 * s + 2) = 3 ^ k * 3 ^ (2 * s + 2 - k) :=
    (congrArg (fun t : Nat => 3 ^ t) (show 2 * s + 2 = k + (2 * s + 2 - k) by omega)).trans
      (Nat.pow_add 3 k (2 * s + 2 - k))
  have hpow : (3 : Int) ^ (2 * s + 2) = (3 : Int) ^ k * (3 : Int) ^ (2 * s + 2 - k) := by
    rw [int_cast_pow_three (2 * s + 2), hN, Int.natCast_mul, int_cast_pow_three k,
      int_cast_pow_three (2 * s + 2 - k)]
  refine ⟨(3 : Int) ^ (2 * s + 2 - k) * m, ?_⟩
  rw [hm, hpow, Int.mul_assoc]

/-- THE HEAD IS A UNIT (the monolith's `ghost_head_unit`): if `3 ∤ u` then the head
`a = (e 1 · u) % 9` is not divisible by 3. -/
theorem ghost_head_unit (u : Nat) (h3 : ¬ 3 ∣ u) : ¬ 3 ∣ (e 1 * u) % 9 := by
  intro hd
  apply h3
  have h0 : ((e 1 * u) % 9) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  have hm : ((e 1 * u) % 9) % 3 = (e 1 * u) % 3 := Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)
  have hmul : (e 1 * u) % 3 = u % 3 := by
    rw [Nat.mul_mod, e_mod_three, Nat.one_mul, Nat.mod_mod]
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- THE THREE-FREE DECOMPOSITION (the monolith's `exists_three_free_decomp`, without fuel): every
positive `K` is `3 ^ s · u` with `3 ∤ u`. -/
theorem exists_three_free_decomp (K : Nat) (hK : 1 ≤ K) : ∃ s u : Nat, K = 3 ^ s * u ∧ ¬ 3 ∣ u :=
  ⟨v3 K, K / 3 ^ v3 K, (v3_spec K hK).1,
    fun hc => (v3_spec K hK).2 (Nat.mod_eq_zero_of_dvd hc)⟩

/-- The monolith's fuelled form of the decomposition. -/
theorem exists_three_free_decomp_fuel : ∀ (fuel K : Nat), 1 ≤ K → K ≤ fuel →
    ∃ s u : Nat, K = 3 ^ s * u ∧ ¬ 3 ∣ u :=
  fun _fuel K hK _ => exists_three_free_decomp K hK

/-! ### Part 2 — the diagonal read (the port of `GSTDiagonalRead.lean`) -/

/-- THE TWO-TERM BINOMIAL EXPANSION (the monolith's `binom_two_term`): `(1 + x) ^ u` is
`1 + u x + x² s` for some natural `s`. -/
theorem binom_two_term (x u : Nat) : ∃ s : Nat, (1 + x) ^ u = 1 + u * x + x * x * s := by
  induction u with
  | zero => refine ⟨0, ?_⟩; rw [Nat.pow_zero]; nring
  | succ u ih =>
      obtain ⟨s, hs⟩ := ih
      refine ⟨u + s + x * s, ?_⟩
      calc (1 + x) ^ (u + 1) = (1 + x) ^ u * (1 + x) := by rw [Nat.pow_succ]
        _ = (1 + u * x + x * x * s) * (1 + x) := by rw [hs]
        _ = 1 + (u + 1) * x + x * x * (u + s + x * s) := by nring

/-- Mod-zero folding (the monolith's `add_mod_of_dvd`): if `m ∣ b` then `(a + b) % m = a % m`. -/
theorem add_mod_of_dvd (a b m : Nat) (hdvd : m ∣ b) : (a + b) % m = a % m := by
  obtain ⟨q, rfl⟩ := hdvd
  exact Nat.add_mul_mod_self_left a m q

/-- Digit division below a modulus factor (the monolith's `div_pow_add`). -/
theorem div_pow_add (q r p : Nat) : (3 ^ p * 3 * q + r) / 3 ^ p = 3 * q + r / 3 ^ p := by
  have hp : 0 < 3 ^ p := three_pow_pos p
  rw [show 3 ^ p * 3 * q + r = r + 3 ^ p * (3 * q) from by nring, Nat.add_mul_div_left _ _ hp]
  omega

/-- Digits are stable under congruence (the monolith's `digit3_mod_congr`): numbers that agree
modulo `3 ^ (p + 1)` have the same digit `p`. -/
theorem digit3_mod_congr (R R' p : Nat) (h : R % 3 ^ (p + 1) = R' % 3 ^ (p + 1)) :
    d p R = d p R' :=
  digit_eq_of_mod (Nat.le_refl _) h

/-- The correction-term divisibility (the monolith's `pow_cut_dvd`): for `j ≤ v`,
`3 ^ (v + 2 + j)` divides `(3 ^ (v + 1) c)² s`. -/
theorem pow_cut_dvd (v j c s : Nat) (hj : j ≤ v) :
    3 ^ (v + 2 + j) ∣ (3 ^ (v + 1) * c) * (3 ^ (v + 1) * c) * s := by
  refine ⟨3 ^ (v - j) * (c * c * s), ?_⟩
  have hp2 : 3 ^ (v + 1) * 3 ^ (v + 1) = 3 ^ (v + 2 + j) * 3 ^ (v - j) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  calc (3 ^ (v + 1) * c) * (3 ^ (v + 1) * c) * s
      = (3 ^ (v + 1) * 3 ^ (v + 1)) * (c * c * s) := by nring
    _ = (3 ^ (v + 2 + j) * 3 ^ (v - j)) * (c * c * s) := by rw [hp2]
    _ = 3 ^ (v + 2 + j) * (3 ^ (v - j) * (c * c * s)) := by nring

/-- Congruences descend along divisibility of the modulus (the monolith's `mod_dvd_modeq`). -/
theorem mod_dvd_modeq (a b m n : Nat) (hmn : m ∣ n) (h : a % n = b % n) : a % m = b % m := by
  rw [← Nat.mod_mod_of_dvd a hmn, h, Nat.mod_mod_of_dvd b hmn]

/-- THE WINDOW LAW (the monolith's `diagonal_window_law`).  For every cut `v`, every core `u` and
every `j ≤ v`: row `v + 1 + j` of `4 ^ (3 ^ v · u)` is digit `j` of `u · e v`. -/
theorem diagonal_window_law (v u j : Nat) (hj : j ≤ v) :
    d (v + 1 + j) (4 ^ (3 ^ v * u)) = d j (u * e v) := by
  rw [R8C.cut_digits v u j]
  refine digit_eq_of_mod (k := j + 1) (p := j) (Nat.le_refl _) ?_
  calc R8C.omegaCutWord v u % 3 ^ (j + 1) = (e v * u) % 3 ^ (j + 1) :=
        (R8C.sheet_word_mod v u (j + 1) (by omega)).symm
    _ = (u * e v) % 3 ^ (j + 1) := by rw [Nat.mul_comm (e v) u]

/-- The front law is the window law at the zero cut (the monolith's `window_subsumes_front`):
row 1 of `4 ^ u` is `u % 3`. -/
theorem window_subsumes_front (u : Nat) : d (0 + 1 + 0) (4 ^ (3 ^ 0 * u)) = u % 3 := by
  have h := diagonal_window_law 0 u 0 (Nat.zero_le _)
  rw [h]
  show (u * e 0) / 3 ^ 0 % 3 = u % 3
  rw [Nat.pow_zero, Nat.div_one, show e 0 = 1 from rfl, Nat.mul_one]

/-- THE FROZEN DIAGONAL, STEP (the monolith's `lteCoeff_succ_mod`):
`e (v + 1) ≡ e v [MOD 3 ^ (v + 1)]`. -/
theorem lteCoeff_succ_mod (v : Nat) : e (v + 1) % 3 ^ (v + 1) = e v % 3 ^ (v + 1) :=
  R11A.e_step_mod v

/-- THE FROZEN DIAGONAL (the monolith's `lteCoeff_stable`): `e w ≡ e v [MOD 3 ^ (v + 1)]` for
`v ≤ w`. -/
theorem lteCoeff_stable (v w : Nat) (hw : v ≤ w) : e w % 3 ^ (v + 1) = e v % 3 ^ (v + 1) :=
  R11A.e_congr_mod v w hw

/-- The frozen diagonal's residue modulo 9 from index 1 (the monolith's `lteCoeff_mod9`). -/
theorem lteCoeff_mod9 (v : Nat) (hv : 1 ≤ v) : e v % 9 = 7 := R5B.e_mod_nine v hv

/-- The frozen diagonal's residue modulo 27 from index 2 (the monolith's `lteCoeff_mod27`). -/
theorem lteCoeff_mod27 (v : Nat) (hv : 2 ≤ v) : e v % 27 = 16 := R5B.e_mod_27 v hv

/-- The frozen diagonal's residue modulo 81 from index 3 (the monolith's `lteCoeff_mod81`). -/
theorem lteCoeff_mod81 (v : Nat) (hv : 3 ≤ v) : e v % 81 = 16 := by
  have h := lteCoeff_stable 3 v hv
  have hbase : e 3 % 81 = 16 := by decide
  have h81 : (3 : Nat) ^ (3 + 1) = 81 := by decide
  rw [h81] at h
  omega

/-- LEVEL ONE (the monolith's `window_fire_level1`): every core `u ≡ 1 [MOD 9]` carries its digit 2
at row `v + 2` of `4 ^ (3 ^ v · u)`, for every cut `v ≥ 1`. -/
theorem window_fire_level1 (v : Nat) (hv : 1 ≤ v) (u : Nat) (hu : u % 9 = 1) :
    d (v + 2) (4 ^ (3 ^ v * u)) = 2 := by
  have h7 : (1 * 7) % 3 ^ (1 + 1) = 7 := by decide
  have hprod : (u * e v) % 3 ^ (1 + 1) = 7 :=
    (mul_mod_class u v (1 + 1) 1 7 hu (lteCoeff_mod9 v hv)).trans h7
  have hd : d 1 (u * e v) = 2 := digit_of_window 1 (u * e v) 7 hprod (by decide)
  have hw := diagonal_window_law v u 1 (by omega)
  rw [show v + 2 = v + 1 + 1 from by omega]
  exact hw.trans hd

/-- LEVEL TWO (the monolith's `window_fire_level2`): every core `u ≡ 13` or `25 [MOD 27]` carries
its digit 2 at row `v + 3` of `4 ^ (3 ^ v · u)`, for every cut `v ≥ 2`. -/
theorem window_fire_level2 (v : Nat) (hv : 2 ≤ v) (u : Nat) (hu : u % 27 = 13 ∨ u % 27 = 25) :
    d (v + 3) (4 ^ (3 ^ v * u)) = 2 := by
  have hprod : (u * e v) % 3 ^ (2 + 1) = 19 ∨ (u * e v) % 3 ^ (2 + 1) = 22 := by
    rcases hu with h13 | h25
    · left
      have h19 : (13 * 16) % 3 ^ (2 + 1) = 19 := by decide
      exact (mul_mod_class u v (2 + 1) 13 16 h13 (lteCoeff_mod27 v hv)).trans h19
    · right
      have h22 : (25 * 16) % 3 ^ (2 + 1) = 22 := by decide
      exact (mul_mod_class u v (2 + 1) 25 16 h25 (lteCoeff_mod27 v hv)).trans h22
  have hd : d 2 (u * e v) = 2 := by
    rcases hprod with h | h
    · exact digit_of_window 2 (u * e v) 19 h (by decide)
    · exact digit_of_window 2 (u * e v) 22 h (by decide)
  have hw := diagonal_window_law v u 2 (by omega)
  rw [show v + 3 = v + 1 + 2 from by omega]
  exact hw.trans hd

/-- LEVEL THREE (the monolith's `window_fire_level3`): every core `u ≡ 4, 34, 49` or `70 [MOD 81]`
carries its digit 2 at row `v + 4` of `4 ^ (3 ^ v · u)`, for every cut `v ≥ 3`. -/
theorem window_fire_level3 (v : Nat) (hv : 3 ≤ v) (u : Nat)
    (hu : u % 81 = 4 ∨ u % 81 = 34 ∨ u % 81 = 49 ∨ u % 81 = 70) :
    d (v + 4) (4 ^ (3 ^ v * u)) = 2 := by
  have hprod : (u * e v) % 3 ^ (3 + 1) = 64 ∨ (u * e v) % 3 ^ (3 + 1) = 58 ∨
      (u * e v) % 3 ^ (3 + 1) = 55 ∨ (u * e v) % 3 ^ (3 + 1) = 67 := by
    have h81 : e v % 3 ^ (3 + 1) = 16 := lteCoeff_mod81 v hv
    rcases hu with h4 | h34 | h49 | h70
    · left
      rw [mul_mod_class u v (3 + 1) 4 16 h4 h81] <;> decide
    · right; left
      rw [mul_mod_class u v (3 + 1) 34 16 h34 h81] <;> decide
    · right; right; left
      rw [mul_mod_class u v (3 + 1) 49 16 h49 h81] <;> decide
    · right; right; right
      rw [mul_mod_class u v (3 + 1) 70 16 h70 h81] <;> decide
  have hd : d 3 (u * e v) = 2 := by
    rcases hprod with h | h | h | h
    · exact digit_of_window 3 (u * e v) 64 h (by decide)
    · exact digit_of_window 3 (u * e v) 58 h (by decide)
    · exact digit_of_window 3 (u * e v) 55 h (by decide)
    · exact digit_of_window 3 (u * e v) 67 h (by decide)
  have hw := diagonal_window_law v u 3 (by omega)
  rw [show v + 4 = v + 1 + 3 from by omega]
  exact hw.trans hd

/-- Witness receipt (the monolith's `fire_nine_row_four`): digit 4 of `4 ^ 9` is 2, delivered by
the uniform level-one family (`9 = 3 ^ 2 · 1`). -/
theorem fire_nine_row_four : d 4 (4 ^ 9) = 2 := by
  have h := window_fire_level1 2 (by omega) 1 (by decide)
  have h9 : (3 : Nat) ^ 2 * 1 = 9 := by decide
  rw [h9] at h
  exact h

/-- Witness receipt (the monolith's `fire_108_row_seven`): digit 7 of `4 ^ 108` is 2, delivered by
the uniform level-three family (`108 = 3 ^ 3 · 4`). -/
theorem fire_108_row_seven : d 7 (4 ^ 108) = 2 := by
  have h := window_fire_level3 3 (by omega) 4 (Or.inl (by decide))
  have h108 : (3 : Nat) ^ 3 * 4 = 108 := by decide
  rw [h108] at h
  exact h

/-- `4 ^ 108` is not quiet (the monolith's `no22_four_pow_108`): its digit 7 is 2. -/
theorem no22_four_pow_108 : ¬ R1D.quiet (4 ^ 108) := fun hq => hq 7 fire_108_row_seven

/-- THE VALUATION CUT (the monolith's `valuation_decomp`): every positive `K` is `3 ^ v · u` with
`u` not divisible by 3. -/
theorem valuation_decomp (K : Nat) (hK : 0 < K) : ∃ v u : Nat, K = 3 ^ v * u ∧ u % 3 ≠ 0 :=
  ⟨v3 K, K / 3 ^ v3 K, (v3_spec K hK).1, (v3_spec K hK).2⟩

/-- THE WINDOW-CLEAN DUST (the monolith's `WindowCleanDust`): exponents whose three-free core is
`1 [MOD 3]` and whose readable diagonal never fires. -/
def WindowCleanDust (K : Nat) : Prop :=
  ∃ v u : Nat, K = 3 ^ v * u ∧ u % 3 = 1 ∧ ∀ j : Nat, j ≤ v → d j (u * e v) ≠ 2

/-- THE TRIAGE (the monolith's `every_exponent_fires`, with the sharp bound `0 < K`): every
positive exponent either owns its digit 2 or is window-clean dust. -/
theorem every_exponent_fires (K : Nat) (hK : 0 < K) :
    (∃ p : Nat, d p (4 ^ K) = 2) ∨ WindowCleanDust K := by
  obtain ⟨hspec, hunit⟩ := v3_spec K hK
  have hu3 : K / 3 ^ v3 K % 3 = 1 ∨ K / 3 ^ v3 K % 3 = 2 := by
    have hlt : K / 3 ^ v3 K % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  rcases hu3 with hu1 | hu2
  · by_cases hfire : ∃ j : Nat, j ≤ v3 K ∧ d j (K / 3 ^ v3 K * e (v3 K)) = 2
    · obtain ⟨j, hjv, hj⟩ := hfire
      left
      refine ⟨v3 K + 1 + j, ?_⟩
      rw [congrArg (fun n : Nat => 4 ^ n) hspec, diagonal_window_law (v3 K) _ j hjv]
      exact hj
    · right
      exact ⟨v3 K, K / 3 ^ v3 K, hspec, hu1, fun j hjv h => hfire ⟨j, hjv, h⟩⟩
  · left
    refine ⟨v3 K + 1 + 0, ?_⟩
    rw [congrArg (fun n : Nat => 4 ^ n) hspec,
      diagonal_window_law (v3 K) (K / 3 ^ v3 K) 0 (Nat.zero_le _), R1B.digit_zero,
      Nat.mul_mod (K / 3 ^ v3 K) (e (v3 K)) 3, e_mod_three, Nat.mul_one, Nat.mod_mod]
    exact hu2

/-- The monolith's bounded form of the triage. -/
theorem every_exponent_fires_eight (K : Nat) (hK : 8 ≤ K) :
    (∃ p : Nat, d p (4 ^ K) = 2) ∨ WindowCleanDust K :=
  every_exponent_fires K (by omega)

/-- THE READ KILLS THE COMPLEMENT (the monolith's `no22_of_not_dust`, in the lane's `quiet`): every
positive exponent outside the window-clean dust is loud.  The bound is needed: `K = 0` is quiet and
not dust. -/
theorem no22_of_not_dust (K : Nat) (hK : 0 < K) (h : ¬ WindowCleanDust K) : ¬ R1D.quiet (4 ^ K) := by
  rcases every_exponent_fires K hK with ⟨p, hp⟩ | hdust
  · exact fun hq => hq p hp
  · exact absurd hdust h

/-- THE ACT (the monolith's `the_act_of_dust_empty`): if no positive exponent is window-clean dust,
then `4 ^ K` fails `noTernaryTwo` for every `K ≥ 8`. -/
theorem the_act_of_dust_empty (h : ∀ K : Nat, 0 < K → ¬ WindowCleanDust K) :
    ∀ K : Nat, 8 ≤ K → R1D.noTernaryTwo (4 ^ K) = false := by
  intro K hK
  have hnq : ¬ R1D.quiet (4 ^ K) := no22_of_not_dust K (by omega) (h K (by omega))
  cases hq : R1D.noTernaryTwo (4 ^ K) with
  | true => exact absurd ((R1D.quiet_iff_no_two (4 ^ K)).mpr hq) hnq
  | false => rfl

/-- THE SOCKET (the monolith's `hTailF_of_dust_empty`, in the lane's form): empty dust gives the
gate. -/
theorem gate_of_dust_empty (h : ∀ K : Nat, 0 < K → ¬ WindowCleanDust K) : R1D.Gate :=
  fun K hK => no22_of_not_dust K (by omega) (h K (by omega))

/-- THE DIAGONAL READ, ASSEMBLED (the monolith's `the_diagonal_read_receipt`): the window law, the
frozen diagonal, the three fire families, the triage, the socket and the two witness receipts. -/
theorem the_diagonal_read_receipt :
    (∀ v u j : Nat, j ≤ v → d (v + 1 + j) (4 ^ (3 ^ v * u)) = d j (u * e v)) ∧
    (∀ v w : Nat, v ≤ w → e w % 3 ^ (v + 1) = e v % 3 ^ (v + 1)) ∧
    (∀ v : Nat, 1 ≤ v → ∀ u : Nat, u % 9 = 1 → d (v + 2) (4 ^ (3 ^ v * u)) = 2) ∧
    (∀ v : Nat, 2 ≤ v → ∀ u : Nat, u % 27 = 13 ∨ u % 27 = 25 → d (v + 3) (4 ^ (3 ^ v * u)) = 2) ∧
    (∀ v : Nat, 3 ≤ v → ∀ u : Nat,
      u % 81 = 4 ∨ u % 81 = 34 ∨ u % 81 = 49 ∨ u % 81 = 70 → d (v + 4) (4 ^ (3 ^ v * u)) = 2) ∧
    (∀ K : Nat, 0 < K → (∃ p : Nat, d p (4 ^ K) = 2) ∨ WindowCleanDust K) ∧
    (∀ h : ∀ K : Nat, 0 < K → ¬ WindowCleanDust K, R1D.Gate) ∧
    (d 4 (4 ^ 9) = 2) ∧ (d 7 (4 ^ 108) = 2) ∧ (¬ R1D.quiet (4 ^ 108)) :=
  ⟨diagonal_window_law, lteCoeff_stable, window_fire_level1, window_fire_level2,
    window_fire_level3, every_exponent_fires, gate_of_dust_empty, fire_nine_row_four,
    fire_108_row_seven, no22_four_pow_108⟩

/-! ### Part 3 — the congruence form of the ghost ray -/

/-- THE GHOST RAY IN INTEGER FORM (both directions, no hypothesis).  `u` rides a ghost ray exactly
when for every `s ≥ 2` the integer `2 u (4 ^ (3 ^ s) − 1) − (2 a − 9) · 3 ^ (s + 1)` is a multiple
of `3 ^ (2 s + 2)`, where `a = (e 1 · u) % 9` is the head. -/
theorem ghost_iff_congr (u : Nat) :
    R16A.GhostRay u ↔ ∀ s : Nat, 2 ≤ s → ∃ m : Int,
      (2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1)
        - (2 * (((e 1 * u) % 9 : Nat) : Int) - 9) * (3 : Int) ^ (s + 1))
        = (3 : Int) ^ (2 * s + 2) * m := by
  constructor
  · intro hg s hs
    exact ghost_tower_lock u hg s hs
  · intro h
    refine (ghost_iff_linear u).mpr ?_
    intro n hn
    obtain ⟨m, hm⟩ := h (n - 1) (by omega)
    have hP : (4 : Int) ^ (3 ^ (n - 1)) = 1 + ((3 ^ n : Nat) : Int) * ((e (n - 1) : Nat) : Int) := by
      calc (4 : Int) ^ (3 ^ (n - 1)) = ((4 ^ (3 ^ (n - 1)) : Nat) : Int) :=
            (int_cast_pow 4 (3 ^ (n - 1))).symm
        _ = ((1 + 3 ^ ((n - 1) + 1) * e (n - 1) : Nat) : Int) := by rw [pow4_3s_eq (n - 1)]
        _ = ((1 + 3 ^ n * e (n - 1) : Nat) : Int) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
        _ = 1 + ((3 ^ n : Nat) : Int) * ((e (n - 1) : Nat) : Int) := by
            simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int]
    have hP' : (4 : Int) ^ (3 ^ (n - 1)) - 1 = ((3 ^ n : Nat) : Int) * ((e (n - 1) : Nat) : Int) := by
      omega
    have hQ : (3 : Int) ^ (n - 1 + 1) = ((3 ^ n : Nat) : Int) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact int_cast_pow_three n
    have hR : (3 : Int) ^ (2 * (n - 1) + 2) = ((3 ^ n : Nat) : Int) * ((3 ^ n : Nat) : Int) := by
      rw [int_cast_pow_three (2 * (n - 1) + 2), show 2 * (n - 1) + 2 = n + n from by omega,
        Nat.pow_add, Int.natCast_mul]
    rw [hP', hQ, hR] at hm
    -- the natural difference of the two sides of the linear congruence
    have hX : 2 * ((e 1 * u) % 9) ≤ 2 * (e (n - 1) * u) + 9 := by
      rcases Nat.eq_zero_or_pos u with h0 | hu1
      · subst h0
        have h1 : (e 1 * (0 : Nat)) % 9 = 0 := by rw [Nat.mul_zero, Nat.zero_mod]
        have h2 : e (n - 1) * (0 : Nat) = 0 := Nat.mul_zero _
        rw [h1, h2]
        omega
      · have he : 7 ≤ e (n - 1) := by
          have hmod := R5B.e_mod_nine (n - 1) (by omega)
          omega
        have hmul : e (n - 1) * 1 ≤ e (n - 1) * u := Nat.mul_le_mul_left _ hu1
        have hlt := head_lt u
        omega
    obtain ⟨Zn, hZn⟩ : ∃ Zn, 2 * (e (n - 1) * u) + 9 = 2 * ((e 1 * u) % 9) + Zn :=
      ⟨2 * (e (n - 1) * u) + 9 - 2 * ((e 1 * u) % 9), by omega⟩
    have hcast : ((2 * (e (n - 1) * u) + 9 : Nat) : Int) =
        ((2 * ((e 1 * u) % 9) + Zn : Nat) : Int) := by rw [← hZn]
    simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at hcast
    have hAz := int_lock_cancel (((3 ^ n : Nat) : Int)) ((u : Int)) ((e (n - 1) : Nat) : Int)
      (((e 1 * u) % 9 : Nat) : Int) m ((Zn : Nat) : Int) hcast hm
    have hZn' : (Zn : Int) = ((3 ^ n : Nat) : Int) * m := int_cast_mul_cancel (three_pow_pos n) hAz
    obtain ⟨q, hq, hZnq⟩ := nat_cast_mul_eq (three_pow_pos n) hZn'
    have hcongr : 2 * (e (n - 1) * u) + 9 = 2 * ((e 1 * u) % 9) + 3 ^ n * q := by omega
    calc (2 * (e (n - 1) * u) + 9) % 3 ^ n = (2 * ((e 1 * u) % 9) + 3 ^ n * q) % 3 ^ n := by
          rw [hcongr]
      _ = (2 * ((e 1 * u) % 9)) % 3 ^ n := Nat.add_mul_mod_self_left _ _ _

/-- The implication form of the integer characterization: under the side condition `3 ∤ u` on both
sides.  (Without it on the left the equivalence fails at `u = 0`, see the header.) -/
theorem ghost_iff_congr_free (u : Nat) :
    (¬ 3 ∣ u → R16A.GhostRay u) ↔
      (¬ 3 ∣ u → ∀ s : Nat, 2 ≤ s → ∃ m : Int,
        (2 * (u : Int) * ((4 : Int) ^ (3 ^ s) - 1)
          - (2 * (((e 1 * u) % 9 : Nat) : Int) - 9) * (3 : Int) ^ (s + 1))
          = (3 : Int) ^ (2 * s + 2) * m) := by rw [ghost_iff_congr]

/-- The natural form of the integer congruence: a ghost ray satisfies the linear congruence
`2 · (u · e s) + 9 ≡ 2 · a [MOD 3 ^ (s + 1)]` at every `s ≥ 2`, and conversely. -/
theorem ghost_iff_linear' (u : Nat) :
    R16A.GhostRay u ↔ ∀ s : Nat, 2 ≤ s → (2 * (u * e s) + 9) % 3 ^ (s + 1) =
      (2 * ((e 1 * u) % 9)) % 3 ^ (s + 1) := by
  constructor
  · intro hg s hs
    have h := ghost_linear_congr u hg (s + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    have hprod : 2 * (e s * u) = 2 * (u * e s) := by nring
    rw [hprod] at h
    exact h
  · intro h k hk
    have hk' := h (k - 1) (by omega)
    have hprod : 2 * (u * e (k - 1)) = 2 * (e (k - 1) * u) := by nring
    rw [hprod, Nat.sub_add_cancel (by omega : 1 ≤ k)] at hk'
    have hk9 : 9 < 3 ^ k := pow9_lt hk
    have h' : (2 * ((e (k - 1) * u) % 3 ^ k) + 9) % 3 ^ k = 2 * ((e 1 * u) % 9) := by
      rw [← Nat.mod_eq_of_lt (two_head_lt hk), ← hk', mod_add_nine (e (k - 1) * u) k hk9]
    exact middle_third_of_congr (e (k - 1) * u) ((e 1 * u) % 9) k hk (head_lt u) h'

/-! ### Part 4 — rigidity: one natural ghost ray per head -/

/-- RIGIDITY.  Two ghost rays with the same head are the same number.  Hence there is at most one
natural ghost ray per head; the heads of three-free ghost rays are the six units modulo 9
(`ghost_head_unit`), so there are at most six three-free natural ghost rays. -/
theorem ghost_rigid {u v : Nat} (hu : R16A.GhostRay u) (hv : R16A.GhostRay v)
    (h : (e 1 * u) % 9 = (e 1 * v) % 9) : u = v := by
  have hmod : ∀ k : Nat, 3 ≤ k → u % 3 ^ k = v % 3 ^ k := by
    intro k hk
    have hs1 := ghost_residue_shape u hu k hk
    have hs2 := ghost_residue_shape v hv k hk
    rw [h] at hs1
    have hres : (e (k - 1) * u) % 3 ^ k = (e (k - 1) * v) % 3 ^ k := by omega
    exact R10B.unit_congr k (e (k - 1)) u v (by rw [e_mod_three]; decide) hres
  have hku : u < 3 ^ (u + v + 3) := by
    calc u < 3 ^ u := three_pow_gt_self u
      _ ≤ 3 ^ (u + v + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hkv : v < 3 ^ (u + v + 3) := by
    calc v < 3 ^ v := three_pow_gt_self v
      _ ≤ 3 ^ (u + v + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have hk := hmod (u + v + 3) (by omega)
  rw [Nat.mod_eq_of_lt hku, Nat.mod_eq_of_lt hkv] at hk
  exact hk

/-- RIGIDITY IN RESIDUE FORM.  Two ghost rays that agree modulo 9 are equal (the head depends only
on the residue modulo 9). -/
theorem ghost_rigid_mod {u v : Nat} (hu : R16A.GhostRay u) (hv : R16A.GhostRay v)
    (h : u % 9 = v % 9) : u = v := by
  refine ghost_rigid hu hv ?_
  have hE : e 1 % 9 = 7 := R5B.e_mod_nine 1 (by decide)
  rw [Nat.mul_mod (e 1) u 9, Nat.mul_mod (e 1) v 9, hE, h]

/-- A ghost ray is unique in its own residue class modulo 9: no other number congruent to it
modulo 9 rides a ghost ray. -/
theorem ghost_unique_mod_nine {u t : Nat} (hu : R16A.GhostRay u) (ht : t ≠ 0) :
    ¬ R16A.GhostRay (u + 9 * t) := by
  intro hg
  have h : u % 9 = (u + 9 * t) % 9 := by omega
  have := ghost_rigid_mod hu hg h
  omega

/-! ### Part 5 — the window dodge of a ghost ray -/

/-- THE WINDOW DODGE AT EVERY SHEET: the core's own window at sheet `s` lies below two thirds. -/
def WindowDodge (u : Nat) : Prop :=
  ∀ s : Nat, 1 ≤ s → omegaCutWord s u % 3 ^ (s + 1 + 1) < 2 * 3 ^ (s + 1)

/-- The sheet digit of the cut word: digit `s + 1` of `omegaCutWord s u` is digit `s + 1` of the
sheet word plus the binomial coefficient `q u`, modulo 3. -/
theorem cut_word_sheet_digit (s u : Nat) :
    d (s + 1) (omegaCutWord s u) = (d (s + 1) (e s * u) + q u) % 3 := by
  obtain ⟨t, ht⟩ := cut_word_decomp s u
  have h1 : d (s + 1) (omegaCutWord s u) =
      (d (s + 1) (e s * u) + (q u * e s * e s + 3 ^ (s + 1) * t)) % 3 := by
    rw [ht]
    exact R6C.digit_add_shift (s + 1) (e s * u) _
  have h3 : (3 ^ (s + 1)) % 3 = 0 := pow3_succ_mod s
  have hA : (q u * e s * e s) % 3 = q u % 3 := by
    simp only [Nat.mul_mod, e_mod_three, Nat.mod_mod, Nat.mul_one, Nat.one_mul]
  have hB2 : (3 ^ (s + 1) * t) % 3 = 0 := by rw [Nat.mul_mod, h3, Nat.zero_mul, Nat.zero_mod]
  have hB : (q u * e s * e s + 3 ^ (s + 1) * t) % 3 = q u % 3 := by
    rw [Nat.add_mod, hA, hB2, Nat.add_zero, Nat.mod_mod]
  have hdlt : d (s + 1) (e s * u) < 3 := digit_lt _ _
  have hqlt : q u % 3 < 3 := Nat.mod_lt _ (by decide)
  omega

/-- The ghost sheet digit: for a ghost ray and `s ≥ 1`, digit `s + 1` of the sheet word `e s · u`
is `1 − u` modulo 3. -/
theorem ghost_sheet_digit (u : Nat) (hg : R16A.GhostRay u) (s : Nat) (hs : 1 ≤ s) :
    (d (s + 1) (e s * u) + u) % 3 = 1 := by
  have hg' := hg (s + 1 + 1) (by omega)
  obtain ⟨hlo, hhi⟩ := hg'
  rw [show s + 1 + 1 - 1 = s + 1 from by omega] at hlo hhi
  have hdigit : d (s + 1) (e (s + 1) * u) = 1 :=
    digit_one_of_middle (e (s + 1) * u) (s + 1) hlo hhi
  -- the cascade step at digit s + 1
  have hp : 3 ^ (2 * s + 1) = 3 ^ (s + 1) * 3 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  have hexp : e (s + 1) * u =
      e s * u + 3 ^ (s + 1) * (e s * e s * u + 3 ^ s * (e s * e s * e s * u)) := by
    rw [e_succ s, hp]
    nring
  have hd : d (s + 1) (e (s + 1) * u) =
      (d (s + 1) (e s * u) + (e s * e s * u + 3 ^ s * (e s * e s * e s * u))) % 3 := by
    rw [hexp]
    exact R6C.digit_add_shift (s + 1) (e s * u) _
  have h3 : 3 ^ s % 3 = 0 := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    exact pow3_succ_mod t
  have hA : (e s * e s * u) % 3 = u % 3 := by
    have h1 : (e s * e s * u) % 3 = ((e s * e s) % 3 * (u % 3)) % 3 := Nat.mul_mod _ _ _
    have h2 : (e s * e s) % 3 = (e s % 3 * (e s % 3)) % 3 := Nat.mul_mod _ _ _
    rw [e_mod_three, Nat.mul_one, Nat.mod_eq_of_lt (by decide : (1 : Nat) < 3)] at h2
    rw [h1, h2, Nat.one_mul, Nat.mod_mod]
  have hB : (3 ^ s * (e s * e s * e s * u)) % 3 = 0 := by
    rw [Nat.mul_mod, h3, Nat.zero_mul, Nat.zero_mod]
  have hC : (e s * e s * u + 3 ^ s * (e s * e s * e s * u)) % 3 = u % 3 := by
    rw [Nat.add_mod, hA, hB, Nat.add_zero, Nat.mod_mod]
  have hu3 : u % 3 < 3 := Nat.mod_lt _ (by decide)
  have hdl' : d (s + 1) (e s * u) < 3 := digit_lt _ _
  omega

/-- The sheet digit of a ghost ray's cut word is never 2: it is 1 when `3 ∣ u` and 0 otherwise. -/
theorem ghost_sheet_digit_ne_two (u : Nat) (hg : R16A.GhostRay u) (s : Nat) (hs : 1 ≤ s) :
    d (s + 1) (omegaCutWord s u) ≠ 2 := by
  intro h2
  have hW1 := cut_word_sheet_digit s u
  have hW2 := ghost_sheet_digit u hg s hs
  rw [h2] at hW1
  have hlin : (2 * q u + 1) % 3 = (2 * u) % 3 := by omega
  rw [two_mul_q u] at hlin
  have hsq : u * (u - 1) + u = u * u := by
    rcases Nat.eq_zero_or_pos u with h0 | hu1
    · subst h0
      rfl
    · calc u * (u - 1) + u = u * ((u - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = u * u := by rw [Nat.sub_add_cancel hu1]
  have hsq2 : (u * u) % 3 = 2 := by omega
  have hmul : (u * u) % 3 = ((u % 3) * (u % 3)) % 3 := by rw [Nat.mul_mod]
  rcases R10B.mod_three_cases u with h0 | h1 | h2'
  · rw [h0] at hmul
    omega
  · rw [h1] at hmul
    omega
  · rw [h2'] at hmul
    omega

/-- A GHOST RAY DODGES EVERY WINDOW.  If `u` rides a ghost ray, then at every sheet `s ≥ 1` the cut
word of `u` lies below two thirds of its own window. -/
theorem ghost_window_dodge (u : Nat) (hg : R16A.GhostRay u) : WindowDodge u := by
  intro s hs
  exact R8C.window_lt_two (omegaCutWord s u) (s + 1) (ghost_sheet_digit_ne_two u hg s hs)

/-- THE GHOST RAY IS DUST AND WINDOW DODGE.  For a three-free core, riding the ghost ray is the
same as being in the survivor dust and dodging every window (the escalation law of R15A is the
converse direction). -/
theorem ghost_iff_dust_and_dodge (u : Nat) (hfree : u % 3 = 1 ∨ u % 3 = 2) :
    R16A.GhostRay u ↔ R15A.omega_diagonal_survivor_dust u ∧ WindowDodge u := by
  constructor
  · intro hg
    refine ⟨fun k hk => ?_, ghost_window_dodge u hg⟩
    rw [R15A.tower_word]
    exact (hg k hk).2
  · rintro ⟨hdust, hdodge⟩
    intro k hk
    have h := R15A.omega_dust_shape_middle_third u hfree hdodge hdust k hk
    rw [R15A.tower_word] at h
    exact h

/-! ### Part 6 — the valuation structure of the ghost rays -/

/-- A ghost ray is not divisible by 27 (level 3 excludes it). -/
theorem ghost_mod_27 {u : Nat} (hg : R16A.GhostRay u) : u % 27 ≠ 0 := by
  intro h0
  obtain ⟨hlo, -⟩ := hg 3 (by omega)
  have hd : 27 ∣ u := Nat.dvd_of_mod_eq_zero h0
  have hprod : (u * e 2) % 27 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_mul_right u (e 2)))
  rw [show (3 : Nat) ^ (3 - 1) = 9 from by decide, show e (3 - 1) = e 2 from rfl,
    show (3 : Nat) ^ 3 = 27 from by decide, Nat.mul_comm (e 2) u] at hlo
  omega

/-- THE DIVISIBLE GHOST RAYS.  A ghost ray divisible by 3 is `6`, `9` or `21` modulo 27: divisible
by 3 exactly once (6, 21) or exactly twice (9). -/
theorem ghost_mod_27_of_dvd {u : Nat} (hg : R16A.GhostRay u) (hd : 3 ∣ u) :
    u % 27 = 6 ∨ u % 27 = 9 ∨ u % 27 = 21 := by
  obtain ⟨hlo, hhi⟩ := hg 3 (by omega)
  have hmod3 : u % 27 % 3 = 0 := by
    have h := Nat.mod_mod_of_dvd u (by decide : (3 : Nat) ∣ 27)
    have h3 : u % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
    omega
  have hq : (u % 27) / 3 < 9 := by
    have hlt : u % 27 < 27 := Nat.mod_lt u (by decide)
    omega
  have ht : u % 27 = 3 * ((u % 27) / 3) := by omega
  have hE : e 2 % 27 = 16 := R5B.e_mod_27 2 (by decide)
  have hres : (e 2 * u) % 27 = (16 * (u % 27)) % 27 := by
    calc (e 2 * u) % 27 = (e 2 * (u % 27)) % 27 := (R11A.mul_mod_right_cancel (e 2) u 27).symm
      _ = (e 2 % 27 * (u % 27 % 27)) % 27 := Nat.mul_mod _ _ _
      _ = (16 * (u % 27)) % 27 := by rw [hE, Nat.mod_mod]
  have htab : ∀ t : Nat, t < 9 → (9 ≤ (16 * (3 * t)) % 27 ∧ (16 * (3 * t)) % 27 < 18 →
      t = 2 ∨ t = 3 ∨ t = 7) := by decide
  rw [show (3 : Nat) ^ (3 - 1) = 9 from by decide, show (3 : Nat) ^ 3 = 27 from by decide,
    show e (3 - 1) = e 2 from rfl, hres, ht] at hlo hhi
  rcases htab ((u % 27) / 3) hq ⟨hlo, hhi⟩ with h2 | h3 | h7
  · rw [h2] at ht
    omega
  · rw [h3] at ht
    omega
  · rw [h7] at ht
    omega

/-- THE LEVEL-3 SHAPE OF A TRIPLE.  `3 u` passes level 3 of the ghost ray exactly when
`u` is `2`, `3` or `7` modulo 9. -/
theorem ghost_three_level3 (u : Nat) :
    (3 ^ (3 - 1) ≤ (e (3 - 1) * (3 * u)) % 3 ^ 3 ∧ (e (3 - 1) * (3 * u)) % 3 ^ 3 < 2 * 3 ^ (3 - 1)) ↔
      (u % 9 = 2 ∨ u % 9 = 3 ∨ u % 9 = 7) := by
  have hprod : e (3 - 1) * (3 * u) = 3 * (e (3 - 1) * u) := by nring
  have hpow : (3 : Nat) ^ 3 = 3 * 9 := by decide
  have hres : (e (3 - 1) * (3 * u)) % 3 ^ 3 = 3 * ((e (3 - 1) * u) % 9) := by
    rw [hprod, hpow]
    exact R8C.mul_mod_mul_left 3 (e (3 - 1) * u) 9 (by decide) (by decide)
  have hlow : (3 : Nat) ^ (3 - 1) = 9 := by decide
  have hE : e (3 - 1) % 3 ^ (1 + 1) = 7 := by
    rw [show (3 : Nat) ^ (1 + 1) = 9 from by decide]
    exact R5B.e_mod_nine (3 - 1) (by omega)
  have hu9 : u % 3 ^ (1 + 1) = u % 9 := rfl
  have hres9 : (e (3 - 1) * u) % 9 = (u % 9 * 7) % 9 := by
    have h := mul_mod_class u (3 - 1) (1 + 1) (u % 9) 7 hu9 hE
    rw [Nat.mul_comm u (e (3 - 1)), show (3 : Nat) ^ (1 + 1) = 9 from by decide] at h
    exact h
  have htab : ∀ v : Nat, v < 9 →
      ((3 ≤ (v * 7) % 9 ∧ (v * 7) % 9 < 6) ↔ (v = 2 ∨ v = 3 ∨ v = 7)) := by decide
  have hlt9 : (u % 9 * 7) % 9 < 9 := Nat.mod_lt _ (by decide)
  have hu9lt : u % 9 < 9 := Nat.mod_lt _ (by decide)
  rw [hres, hlow, hres9]
  constructor
  · rintro ⟨h1, h2⟩
    exact (htab (u % 9) hu9lt).mp ⟨by omega, by omega⟩
  · intro hv
    have hv' := (htab (u % 9) hu9lt).mpr hv
    exact ⟨by omega, by omega⟩

/-- THE LEVEL SHIFT OF A TRIPLE.  For `k ≥ 4`, level `k` of `3 u` is level `k − 1` of `u`. -/
theorem ghost_three_shift (u k : Nat) (hk : 4 ≤ k) :
    (3 ^ (k - 1) ≤ (e (k - 1) * (3 * u)) % 3 ^ k ∧ (e (k - 1) * (3 * u)) % 3 ^ k < 2 * 3 ^ (k - 1)) ↔
      (3 ^ (k - 1 - 1) ≤ (e (k - 1 - 1) * u) % 3 ^ (k - 1) ∧
        (e (k - 1 - 1) * u) % 3 ^ (k - 1) < 2 * 3 ^ (k - 1 - 1)) := by
  have hprod : e (k - 1) * (3 * u) = 3 * (e (k - 1) * u) := by nring
  have hpow : (3 : Nat) ^ k = 3 * 3 ^ (k - 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.pow_succ]
    nring
  have hres : (e (k - 1) * (3 * u)) % 3 ^ k = 3 * ((e (k - 1) * u) % 3 ^ (k - 1)) := by
    rw [hprod, hpow]
    exact R8C.mul_mod_mul_left 3 (e (k - 1) * u) (3 ^ (k - 1)) (by decide) (three_pow_pos _)
  have hcongr := R11A.e_congr_mod (k - 1 - 1) (k - 1) (by omega)
  rw [show k - 1 - 1 + 1 = k - 1 from by omega] at hcongr
  have hstab : (e (k - 1) * u) % 3 ^ (k - 1) = (e (k - 1 - 1) * u) % 3 ^ (k - 1) := by
    rw [Nat.mul_mod (e (k - 1)) u (3 ^ (k - 1)), Nat.mul_mod (e (k - 1 - 1)) u (3 ^ (k - 1)), hcongr]
  have hp2 : 3 ^ (k - 1) = 3 * 3 ^ (k - 1 - 1) := by
    rw [show k - 1 = k - 2 + 1 from by omega, Nat.add_sub_cancel, Nat.pow_succ]
    nring
  rw [hres, hstab, hp2]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

/-- THE DIVISIBLE GHOST RAYS ARE TRIPLES.  `3 u` rides a ghost ray exactly when `u` rides one and
`u` is `2`, `3` or `7` modulo 9. -/
theorem ghost_three_mul_iff (u : Nat) :
    R16A.GhostRay (3 * u) ↔ R16A.GhostRay u ∧ (u % 9 = 2 ∨ u % 9 = 3 ∨ u % 9 = 7) := by
  constructor
  · intro h3u
    have hv := (ghost_three_level3 u).mp (h3u 3 (by omega))
    refine ⟨?_, hv⟩
    intro k hk
    rcases Nat.lt_or_ge k 4 with hk4 | hk4
    · have hk3 : k = 3 := by omega
      subst hk3
      exact (ghost_three_shift u 4 (by omega)).mp (h3u 4 (by omega))
    · exact (ghost_three_shift u (k + 1) (by omega)).mp (h3u (k + 1) (by omega))
  · rintro ⟨hu, hv⟩ k hk
    rcases Nat.lt_or_ge k 4 with hk4 | hk4
    · have hk3 : k = 3 := by omega
      subst hk3
      exact (ghost_three_level3 u).mpr hv
    · exact (ghost_three_shift u k hk4).mpr (hu (k - 1) (by omega))

/-- A three-free core whose triple rides a ghost ray rides one itself and is `2` or `7` modulo 9
(the heads 5 and 4). -/
theorem ghost_three_mul {u : Nat} (hfree : ¬ 3 ∣ u) (hg : R16A.GhostRay (3 * u)) :
    R16A.GhostRay u ∧ (u % 9 = 2 ∨ u % 9 = 7) := by
  obtain ⟨hu, hv⟩ := (ghost_three_mul_iff u).mp hg
  refine ⟨hu, ?_⟩
  rcases hv with h2 | h3 | h7
  · exact Or.inl h2
  · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) hfree
  · exact Or.inr h7

/-- A core whose ninefold rides a ghost ray rides one itself and is `7` modulo 9 (head 4). -/
theorem ghost_nine_mul {u : Nat} (hg : R16A.GhostRay (9 * u)) : R16A.GhostRay u ∧ u % 9 = 7 := by
  have h9 : (9 : Nat) * u = 3 * (3 * u) := by nring
  rw [h9] at hg
  obtain ⟨h3u, hv⟩ := (ghost_three_mul_iff (3 * u)).mp hg
  have hmod : (3 * u) % 9 % 3 = 0 := by
    have h := Nat.mod_mod_of_dvd (3 * u) (by decide : (3 : Nat) ∣ 9)
    have h3 : (3 * u) % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 3 u)
    omega
  have hdiv : (3 * u) % 9 = 3 := by rcases hv with h | h | h <;> omega
  have hu3 : u % 3 = 1 := by
    have hdm := Nat.div_add_mod (3 * u) 9
    omega
  obtain ⟨hu, hv2⟩ := (ghost_three_mul_iff u).mp h3u
  refine ⟨hu, ?_⟩
  rcases hv2 with h2 | h3 | h7
  · omega
  · omega
  · exact h7

/-- No multiple of 27 rides a ghost ray. -/
theorem ghost_no_27_mul (u : Nat) : ¬ R16A.GhostRay (27 * u) := fun hg =>
  ghost_mod_27 hg (Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 27 u))

/-! ### Part 7 — the ghost ray and the thin riders -/

/-- THE HEAD OF A RIDER: `(9 − m') / 2` for the added riders `−m'` (the pins `−7`, `−1` and the
rider `−5`), `(m' + 9) / 2` for the subtracted riders `+m'` (`+1`, `+7`, `+5`). -/
def riderHead (s m' : Nat) : Nat := if s = 1 then (9 - m') / 2 else (m' + 9) / 2

/-- The six riders and their heads: `+1 ↦ 5`, `+7 ↦ 8`, `−5 ↦ 2`, `+5 ↦ 7`, `−7 ↦ 1`, `−1 ↦ 4`. -/
theorem riderHead_table :
    riderHead 0 1 = 5 ∧ riderHead 0 7 = 8 ∧ riderHead 1 5 = 2 ∧ riderHead 0 5 = 7 ∧
      riderHead 1 7 = 1 ∧ riderHead 1 1 = 4 := by decide

/-- THE CONGRUENCE OF A THIN CORE.  A core thin for the rider `(s, m')` satisfies the linear
congruence `2 · (e (i − 1) · u) + 9 ≡ 2 · a [MOD 3 ^ i]` at every level `i ≥ 1`, where `2 a` is
`9 − m'` (added rider) or `m' + 9` (subtracted rider). -/
theorem ghost_of_thin_levels {u s m' a : Nat} (hs : s = 0 ∨ s = 1) (hm : m' ≤ 9)
    (ha : 2 * a = if s = 1 then 9 - m' else m' + 9) (ht : R6A.Thin s m' u) :
    ∀ i : Nat, 1 ≤ i → (2 * (e (i - 1) * u) + 9) % 3 ^ i = (2 * a) % 3 ^ i := by
  intro i hi
  have hlev := R16A.thin_level s m' u i hs ht
  have hprod : 2 * (e (i - 1) * u) = 2 * u * e (i - 1) := by nring
  rcases hs with h0 | h1
  · rw [h0] at hlev
    have h := (R10B.level_zero_iff m' i u).mp hlev
    rw [h0, if_neg (by decide)] at ha
    calc (2 * (e (i - 1) * u) + 9) % 3 ^ i = (2 * u * e (i - 1) + 9) % 3 ^ i := by rw [hprod]
      _ = (2 * u * e (i - 1) % 3 ^ i + 9 % 3 ^ i) % 3 ^ i := Nat.add_mod _ _ _
      _ = (m' % 3 ^ i + 9 % 3 ^ i) % 3 ^ i := by rw [h]
      _ = (m' + 9) % 3 ^ i := (Nat.add_mod m' 9 (3 ^ i)).symm
      _ = (2 * a) % 3 ^ i := by rw [ha]
  · rw [h1] at hlev
    have h := (R10B.level_one_iff m' i u).mp hlev
    rw [h1, if_pos rfl] at ha
    calc (2 * (e (i - 1) * u) + 9) % 3 ^ i = (2 * u * e (i - 1) + 9) % 3 ^ i := by rw [hprod]
      _ = ((2 * u * e (i - 1) + m') + (9 - m')) % 3 ^ i :=
        congrArg (fun x : Nat => x % 3 ^ i) (by omega)
      _ = ((2 * u * e (i - 1) + m') % 3 ^ i + (9 - m') % 3 ^ i) % 3 ^ i := Nat.add_mod _ _ _
      _ = (0 + (9 - m') % 3 ^ i) % 3 ^ i := by rw [h]
      _ = (2 * a) % 3 ^ i := by rw [Nat.zero_add, ← ha, Nat.mod_mod]

/-- THE CONVERSE OF THE GHOST LOCK, CORE STEP: a core thin for a rider with head `a` rides the
ghost ray and has head `a`. -/
theorem ghost_of_thin_core {u s m' a : Nat} (hs : s = 0 ∨ s = 1) (hm : m' ≤ 9) (hlt : a < 9)
    (ha : 2 * a = if s = 1 then 9 - m' else m' + 9) (ht : R6A.Thin s m' u) :
    R16A.GhostRay u ∧ (e 1 * u) % 9 = a := by
  have hcongr := ghost_of_thin_levels hs hm ha ht
  have hX : (e 1 * u) % 9 < 9 := head_lt u
  have h2 : (2 * ((e 1 * u) % 9)) % 9 = (2 * a) % 9 := by
    have h := hcongr 2 (by decide)
    rw [show (2 : Nat) - 1 = 1 from rfl, show (3 : Nat) ^ 2 = 9 from by decide] at h
    omega
  have hunit := R10B.unit_congr 2 2 ((e 1 * u) % 9) a (by decide) h2
  rw [show (3 : Nat) ^ 2 = 9 from by decide] at hunit
  have hhead : (e 1 * u) % 9 = a := by omega
  refine ⟨?_, hhead⟩
  refine (ghost_iff_linear u).mpr ?_
  intro n hn
  rw [hcongr n (by omega), hhead]

/-- THE CONVERSE OF THE GHOST LOCK.  A core thin for one of the six riders rides the ghost ray,
and its head is the head of the rider. -/
theorem ghost_of_thin {u s m' : Nat} (hr : R6A.SixRider s m' ∨ R6A.PinnedRider s m')
    (ht : R6A.Thin s m' u) : R16A.GhostRay u ∧ (e 1 * u) % 9 = riderHead s m' := by
  rcases hr with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  all_goals exact ghost_of_thin_core (by decide) (by decide) (by decide) (by decide) ht

/-- THE GHOST RAY IS THE THIN LOCK (for three-free cores).  A three-free core rides a ghost ray
exactly when it is thin for one of the six riders `{+1, +7, −5, +5, −7, −1}`. -/
theorem ghost_iff_thin (u : Nat) (h : ¬ 3 ∣ u) :
    R16A.GhostRay u ↔
      ∃ s m' : Nat, (R6A.SixRider s m' ∨ R6A.PinnedRider s m') ∧ R6A.Thin s m' u := by
  constructor
  · intro hg
    exact R16A.ghost_lock_thin u hg h
  · rintro ⟨s, m', hr, ht⟩
    exact (ghost_of_thin hr ht).1

/-- The head of a thin core is the head of its rider. -/
theorem thin_head {u s m' : Nat} (hr : R6A.SixRider s m' ∨ R6A.PinnedRider s m')
    (ht : R6A.Thin s m' u) : (e 1 * u) % 9 = riderHead s m' := (ghost_of_thin hr ht).2

/-- A core thin for an added rider `−m'` with `3 ∤ m'` is three-free. -/
theorem thin_free {u m' : Nat} (ht : R6A.Thin 1 m' u) (hm : m' % 3 ≠ 0) : ¬ 3 ∣ u := by
  intro hc
  have h0 : (2 * u * e (1 - 1) + m') % 3 ^ 1 = 0 :=
    (R10B.level_one_iff m' 1 u).mp (R16A.thin_level 1 m' u 1 (Or.inr rfl) ht)
  have hu3 : u % 3 = 0 := Nat.mod_eq_zero_of_dvd hc
  rw [show (3 : Nat) ^ 1 = 3 from by decide] at h0
  simp only [Nat.add_mod, Nat.mul_mod, hu3, Nat.zero_mul, Nat.mul_zero, Nat.zero_mod,
    Nat.zero_add, Nat.add_zero, Nat.mod_mod] at h0
  exact hm h0

/-- THE PINS HAVE NO NATURAL CORE IF NO THREE-FREE CORE RIDES A GHOST RAY: a natural core thin for
a pin would ride the ghost ray (its head is the pin's head). -/
theorem no_natural_pin_of_no_ghost (H : ∀ u : Nat, ¬ 3 ∣ u → ¬ R16A.GhostRay u) :
    R16B.NoNaturalPin := by
  rintro ⟨u, m', hm, ht⟩
  rcases hm with h7 | h1
  · exact H u (thin_free ht (by rw [h7]; decide)) (ghost_of_thin (Or.inr (Or.inl ⟨rfl, h7⟩)) ht).1
  · exact H u (thin_free ht (by rw [h1]; decide)) (ghost_of_thin (Or.inr (Or.inr ⟨rfl, h1⟩)) ht).1

/-! ### Part 8 — the receipts to the gate -/

/-- The three small three-free cores do not ride a ghost ray (kernel receipts): `1` fails level 4
(`e 3 % 81 = 16 < 27`), `2` fails level 3 (`2 e 2 % 27 = 5 < 9`), `4` fails level 4
(`4 e 3 % 81 = 64 ≥ 54`). -/
theorem no_small_ghost : ¬ R16A.GhostRay 1 ∧ ¬ R16A.GhostRay 2 ∧ ¬ R16A.GhostRay 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hg
    obtain ⟨hlo, -⟩ := hg 4 (by omega)
    have hE : (e (4 - 1) * 1) % 3 ^ 4 = 16 := by decide
    rw [show (3 : Nat) ^ (4 - 1) = 27 from by decide] at hlo
    omega
  · intro hg
    obtain ⟨hlo, -⟩ := hg 3 (by omega)
    have hE : (e (3 - 1) * 2) % 3 ^ 3 = 5 := by decide
    rw [show (3 : Nat) ^ (3 - 1) = 9 from by decide] at hlo
    omega
  · intro hg
    obtain ⟨-, hhi⟩ := hg 4 (by omega)
    have hE : (e (4 - 1) * 4) % 3 ^ 4 = 64 := by decide
    rw [show (3 : Nat) ^ (4 - 1) = 27 from by decide] at hhi
    omega

/-- THE SHARPEST RECEIPT.  If no three-free natural core rides a ghost ray, then under the
residual ghost compression (`R16A.ResidualGhostCompression`: every shadow above 500 has the ghost
ray of its three-free core) the gate holds. -/
theorem gate_of_no_free_ghost (HC : R16A.ResidualGhostCompression)
    (H : ∀ u : Nat, ¬ 3 ∣ u → ¬ R16A.GhostRay u) : R1D.Gate := by
  intro K hK hq
  have hsh : R4D.Shadow K := hq
  by_cases hK5 : K ≤ 500
  · exact R8C.base_500 K hK hK5 hsh
  · obtain ⟨hspec, hunit⟩ := v3_spec K (by omega)
    have hu : ¬ 3 ∣ K / 3 ^ v3 K := fun hc => hunit (Nat.mod_eq_zero_of_dvd hc)
    exact H _ hu (HC K (v3 K) (K / 3 ^ v3 K) (by omega) hspec hu hsh)

/-- THE RECEIPT IN THE TASK'S FORM.  If no three-free natural core `u ≥ 5` both rides a ghost ray
and dodges its window at every sheet, the gate holds (under the residual ghost compression).  By
`ghost_window_dodge` the dodge is automatic for a ghost ray, and the cores below 5 are excluded by
`no_small_ghost`. -/
theorem gate_of_no_natural_ghost (HC : R16A.ResidualGhostCompression)
    (H : ∀ u : Nat, ¬ 3 ∣ u → 5 ≤ u → R16A.GhostRay u → ¬ WindowDodge u) : R1D.Gate :=
  gate_of_no_free_ghost HC fun u hu hg => by
    rcases Nat.lt_or_ge u 5 with h5 | h5
    · obtain ⟨h1, h2, h4⟩ := no_small_ghost
      rcases R10B.mod_three_cases u with h0 | h1' | h2'
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) hu
      · have hu24 : u = 1 ∨ u = 4 := by omega
        rcases hu24 with rfl | rfl
        · exact h1 hg
        · exact h4 hg
      · have hu2 : u = 2 := by omega
        rw [hu2] at hg
        exact h2 hg
    · exact H u hu h5 hg (ghost_window_dodge u hg)

/-- THE RECEIPT THROUGH THE PINS.  If no natural core is thin for a pin (`R16B.NoNaturalPin`),
the gate holds under the residual ghost compression: a shadow's core rides a ghost ray, hence is
thin for a rider; the pins are excluded, and the four other riders fire at every scale. -/
theorem gate_of_no_natural_pin (HC : R16A.ResidualGhostCompression) (H : R16B.NoNaturalPin) :
    R1D.Gate := by
  intro K hK hq
  have hsh : R4D.Shadow K := hq
  by_cases hK5 : K ≤ 500
  · exact R8C.base_500 K hK hK5 hsh
  · obtain ⟨hspec, hunit⟩ := v3_spec K (by omega)
    have hu : ¬ 3 ∣ K / 3 ^ v3 K := fun hc => hunit (Nat.mod_eq_zero_of_dvd hc)
    have hray := HC K (v3 K) (K / 3 ^ v3 K) (by omega) hspec hu hsh
    obtain ⟨s, m', hrider, hthin⟩ := R16A.ghost_lock_thin _ hray hu
    have hfire : ∀ p : Nat, d p (4 ^ (3 ^ v3 K * (K / 3 ^ v3 K))) = 2 → False := by
      intro p hp
      apply hsh p
      rw [congrArg (fun n : Nat => 4 ^ n) hspec]
      exact hp
    rcases hrider with hsix | hpin
    · rcases hsix with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hfire _ (R16A.fires_m1_head5 _ hthin _)
      · exact hfire _ (R16A.fires_m7_head8 _ hthin _)
      · exact hfire _ (R16A.fires_mm5_head2 _ hthin _)
      · exact hfire _ (R16A.fires_m5_head7 _ hthin _)
    · rcases hpin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ⟨K / 3 ^ v3 K, 7, Or.inl rfl, hthin⟩ H
      · exact absurd ⟨K / 3 ^ v3 K, 1, Or.inr rfl, hthin⟩ H

/-- Erdős ternary-2 from the two receipts above (the monolith's assembly 2 without the pin
hypotheses). -/
theorem erdos_of_no_natural_pin (HC : R16A.ResidualGhostCompression) (H : R16B.NoNaturalPin) :
    R1D.ErdosTernary2 :=
  R1D.erdos_ternary_2_universal (gate_of_no_natural_pin HC H)

/-- Erdős ternary-2 from the sharpest receipt. -/
theorem erdos_of_no_free_ghost (HC : R16A.ResidualGhostCompression)
    (H : ∀ u : Nat, ¬ 3 ∣ u → ¬ R16A.GhostRay u) : R1D.ErdosTernary2 :=
  R1D.erdos_ternary_2_universal (gate_of_no_free_ghost HC H)

/-! ### Part 9 — the level dust (the port of `GSTTailFInfiniteRead.lean`) -/

/-- THE LEVEL-`m` DUST (the monolith's `DustAt`): the survivor dust truncated at level `m`. -/
def DustAt (m u : Nat) : Prop :=
  ∀ k : Nat, 3 ≤ k → k ≤ m → (omegaCutWord (k - 1) 1 * u) % 3 ^ k < 2 * 3 ^ (k - 1)

/-- The all-levels truncation is the full dust of R15A. -/
theorem dust_at_all_iff_dust (u : Nat) :
    (∀ m : Nat, 3 ≤ m → DustAt m u) ↔ R15A.omega_diagonal_survivor_dust u := by
  constructor
  · intro h k hk
    exact h k hk k hk (by omega)
  · intro h m _ k hk3 _
    exact h k hk3

/-- THE CHILD RESIDUE (the monolith's `dust_child_anatomy`, first half): adding `j · 3 ^ m` to the
core shifts the level-`(m + 1)` residue of `omegaCutWord m 1 · c` by `j · 3 ^ m`. -/
theorem dust_child_residue (m c j : Nat) :
    (omegaCutWord m 1 * (c + j * 3 ^ m)) % 3 ^ (m + 1)
      = ((omegaCutWord m 1 * c) % 3 ^ (m + 1) + j * 3 ^ m) % 3 ^ (m + 1) := by
  have h1 : omegaCutWord m 1 % 3 = 1 % 3 := R15A.omega_cut_word_mod3 m 1
  obtain ⟨w, hw⟩ : ∃ w, omegaCutWord m 1 = 3 * w + 1 := by
    refine ⟨(omegaCutWord m 1 - 1) / 3, ?_⟩
    have hdm := Nat.div_add_mod (omegaCutWord m 1) 3
    omega
  have hp : (3 : Nat) ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ]; nring
  have hexp : omegaCutWord m 1 * (c + j * 3 ^ m)
      = (omegaCutWord m 1 * c + j * 3 ^ m) + 3 ^ (m + 1) * (j * w) := by
    calc omegaCutWord m 1 * (c + j * 3 ^ m) = (3 * w + 1) * (c + j * 3 ^ m) := by rw [hw]
      _ = ((3 * w + 1) * c + j * 3 ^ m) + 3 * 3 ^ m * (j * w) := by nring
      _ = (omegaCutWord m 1 * c + j * 3 ^ m) + 3 ^ (m + 1) * (j * w) := by rw [← hw, ← hp]
  rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_add_mod]

/-- THE CHILD ANATOMY (the monolith's `dust_child_anatomy`).  The parent's level-`(m + 1)`
residue splits as `q · 3 ^ m + ρ` with `q < 3` and `ρ < 3 ^ m`, and the child `c + j · 3 ^ m` sits
at `((q + j) % 3) · 3 ^ m + ρ`: the three children occupy the three thirds once each. -/
theorem dust_child_position (m c : Nat) :
    ∃ q ρ : Nat, ρ < 3 ^ m ∧ q < 3 ∧ (omegaCutWord m 1 * c) % 3 ^ (m + 1) = q * 3 ^ m + ρ ∧
      ∀ j : Nat, (omegaCutWord m 1 * (c + j * 3 ^ m)) % 3 ^ (m + 1) = ((q + j) % 3) * 3 ^ m + ρ := by
  obtain ⟨r, hr⟩ : ∃ r, (omegaCutWord m 1 * c) % 3 ^ (m + 1) = r := ⟨_, rfl⟩
  have hrlt : r < 3 ^ (m + 1) := by
    rw [← hr]
    exact Nat.mod_lt _ (three_pow_pos _)
  have hdm := Nat.div_add_mod r (3 ^ m)
  have hρ : r % 3 ^ m < 3 ^ m := Nat.mod_lt _ (three_pow_pos _)
  have hp : (3 : Nat) ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ]; nring
  have hq : r / 3 ^ m < 3 := by
    rcases Nat.lt_or_ge (r / 3 ^ m) 3 with hlt | hge
    · exact hlt
    · have h3 : 3 ^ m * 3 ≤ 3 ^ m * (r / 3 ^ m) := Nat.mul_le_mul_left _ (by omega)
      omega
  refine ⟨r / 3 ^ m, r % 3 ^ m, hρ, hq, ?_, ?_⟩
  · rw [hr, Nat.mul_comm (r / 3 ^ m) (3 ^ m)]
    omega
  · intro j
    rw [dust_child_residue, hr]
    have hsplit : r + j * 3 ^ m = (r / 3 ^ m + j) * 3 ^ m + r % 3 ^ m := by
      rw [Nat.add_mul, Nat.mul_comm (r / 3 ^ m) (3 ^ m)]
      omega
    rw [hsplit]
    have hdm2 := Nat.div_add_mod (r / 3 ^ m + j) 3
    have h1 : (r / 3 ^ m + j) * 3 ^ m =
        (3 * ((r / 3 ^ m + j) / 3) + (r / 3 ^ m + j) % 3) * 3 ^ m :=
      (congrArg (fun t : Nat => t * 3 ^ m) hdm2).symm
    have hsplit2 : (r / 3 ^ m + j) * 3 ^ m + r % 3 ^ m
        = 3 ^ (m + 1) * ((r / 3 ^ m + j) / 3) + (r / 3 ^ m + j) % 3 * 3 ^ m + r % 3 ^ m := by
      rw [h1, hp]
      nring
    rw [hsplit2, ← Nat.add_assoc, Nat.mul_add_mod_self_left (3 ^ (m + 1)) ((r / 3 ^ m + j) / 3)
      ((r / 3 ^ m + j) % 3 * 3 ^ m + r % 3 ^ m)]
    have hle : (r / 3 ^ m + j) % 3 * 3 ^ m ≤ 2 * 3 ^ m :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
    exact Nat.mod_eq_of_lt (by omega)

/-- THE INHERITANCE (the monolith's `dust_child_inherits`): a child inherits every level `k ≤ m`
of its parent's dust. -/
theorem dust_child_inherits (m c j k : Nat) (hk3 : 3 ≤ k) (hkm : k ≤ m) (hc : DustAt m c) :
    (omegaCutWord (k - 1) 1 * (c + j * 3 ^ m)) % 3 ^ k < 2 * 3 ^ (k - 1) := by
  have hsplit : 3 ^ m = 3 ^ k * 3 ^ (m - k) := by rw [← Nat.pow_add]; congr 1; omega
  have hexp : omegaCutWord (k - 1) 1 * (c + j * 3 ^ m)
      = omegaCutWord (k - 1) 1 * c + 3 ^ k * (omegaCutWord (k - 1) 1 * j * 3 ^ (m - k)) := by
    rw [hsplit]
    nring
  rw [hexp, Nat.add_mul_mod_self_left]
  exact hc k hk3 hkm

/-- THE FIRING CHILD (the monolith's `dust_firing_child`): one of the three children of every core
lands in the fire band of level `m + 1`. -/
theorem dust_firing_child (m c : Nat) : ∃ j : Nat, j < 3 ∧
    2 * 3 ^ m ≤ (omegaCutWord m 1 * (c + j * 3 ^ m)) % 3 ^ (m + 1) := by
  obtain ⟨q, ρ, -, hq, -, hpos⟩ := dust_child_position m c
  refine ⟨2 - q, by omega, ?_⟩
  have hj : (q + (2 - q)) % 3 = 2 := by omega
  rw [hpos (2 - q), hj]
  omega

/-- THE SURVIVING CHILD (the monolith's `dust_surviving_child`): every level-`m` dust core has a
child that is level-`(m + 1)` dust. -/
theorem dust_surviving_child (m c : Nat) (hc : DustAt m c) :
    ∃ j : Nat, j < 3 ∧ DustAt (m + 1) (c + j * 3 ^ m) := by
  obtain ⟨q, ρ, hρ, hq, -, hpos⟩ := dust_child_position m c
  by_cases hq2 : q = 2
  · refine ⟨1, by decide, ?_⟩
    intro k hk3 hkm
    rcases Nat.lt_or_ge k (m + 1) with hk | hk
    · exact dust_child_inherits m c 1 k hk3 (by omega) hc
    · have hk' : k = m + 1 := by omega
      subst hk'
      have hj : (q + 1) % 3 = 0 := by omega
      rw [show m + 1 - 1 = m from by omega, hpos 1, hj, Nat.zero_mul, Nat.zero_add]
      omega
  · refine ⟨0, by decide, ?_⟩
    intro k hk3 hkm
    rcases Nat.lt_or_ge k (m + 1) with hk | hk
    · exact dust_child_inherits m c 0 k hk3 (by omega) hc
    · have hk' : k = m + 1 := by omega
      subst hk'
      have hj : (q + 0) % 3 = q := by omega
      rw [show m + 1 - 1 = m from by omega, hpos 0, hj]
      have hq1 : q ≤ 1 := by omega
      calc q * 3 ^ m + ρ ≤ 1 * 3 ^ m + ρ := Nat.add_le_add (Nat.mul_le_mul_right _ hq1) (Nat.le_refl _)
        _ < 2 * 3 ^ m := by omega

/-- THE BASE (the monolith's `dust_base_three`): the unit core carries the level-three dust
(`e 2 % 27 = 16 < 18`). -/
theorem dust_base_three : DustAt 3 1 := by
  intro k hk3 hk
  have hk' : k = 3 := by omega
  subst hk'
  show (omegaCutWord (3 - 1) 1 * 1) % 3 ^ 3 < 2 * 3 ^ (3 - 1)
  rw [show (3 : Nat) - 1 = 2 from rfl, show (3 : Nat) ^ 3 = 27 from by decide,
    show (3 : Nat) ^ 2 = 9 from by decide, Nat.mul_one, R8C.cut_word_one, R5B.e_mod_27 2 (by decide)]
  decide

/-- THE IMMORTALITY OF THE DUST (the monolith's `dust_immortal`): at every level `m ≥ 3` some
positive core carries the level-`m` dust.  No finite assembly of level receipts empties the dust. -/
theorem dust_immortal : ∀ m : Nat, 3 ≤ m → ∃ c : Nat, 0 < c ∧ DustAt m c := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
      intro h
      rcases Nat.lt_or_ge m 3 with hlt | hge
      · have hm : m = 2 := by omega
        subst hm
        exact ⟨1, by decide, dust_base_three⟩
      · obtain ⟨c, hc0, hcd⟩ := ih hge
        obtain ⟨j, -, hcd1⟩ := dust_surviving_child m c hcd
        exact ⟨c + j * 3 ^ m, by omega, hcd1⟩

/-! ### Audit: axioms of the main theorems -/

#print axioms ghost_linear_congr
#print axioms ghost_iff_linear
#print axioms ghost_iff_linear'
#print axioms ghost_residue_shape
#print axioms ghost_congruence
#print axioms ghost_tower_lock
#print axioms ghost_witness
#print axioms ghost_convergence
#print axioms ghost_head_unit
#print axioms exists_three_free_decomp
#print axioms ghost_iff_congr
#print axioms ghost_iff_congr_free
#print axioms ghost_rigid
#print axioms ghost_rigid_mod
#print axioms ghost_unique_mod_nine
#print axioms ghost_window_dodge
#print axioms ghost_iff_dust_and_dodge
#print axioms ghost_mod_27
#print axioms ghost_mod_27_of_dvd
#print axioms ghost_three_mul_iff
#print axioms ghost_three_mul
#print axioms ghost_nine_mul
#print axioms ghost_no_27_mul
#print axioms ghost_of_thin
#print axioms ghost_iff_thin
#print axioms thin_head
#print axioms no_natural_pin_of_no_ghost
#print axioms no_small_ghost
#print axioms gate_of_no_free_ghost
#print axioms gate_of_no_natural_ghost
#print axioms gate_of_no_natural_pin
#print axioms erdos_of_no_natural_pin
#print axioms erdos_of_no_free_ghost
#print axioms diagonal_window_law
#print axioms window_subsumes_front
#print axioms lteCoeff_stable
#print axioms lteCoeff_mod81
#print axioms window_fire_level1
#print axioms window_fire_level2
#print axioms window_fire_level3
#print axioms fire_nine_row_four
#print axioms fire_108_row_seven
#print axioms no22_four_pow_108
#print axioms valuation_decomp
#print axioms every_exponent_fires
#print axioms no22_of_not_dust
#print axioms the_act_of_dust_empty
#print axioms gate_of_dust_empty
#print axioms the_diagonal_read_receipt
#print axioms dust_at_all_iff_dust
#print axioms dust_child_position
#print axioms dust_firing_child
#print axioms dust_surviving_child
#print axioms dust_immortal

end R18C
