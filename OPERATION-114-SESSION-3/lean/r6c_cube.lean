/-
r6c_cube.lean — SELECTOR ROUND r6c — THE TWO CUBE FACES OF THE GATE: REPUNITS, AN ODD CORE FAMILY,
THE CARRY LAW, THE MOD-3 LAW AND THE LOW-DIGIT CONDITIONS (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`).  No placeholders, no new axioms, no kernel-bypass
tactics; the only option is `maxHeartbeats 1000000` (as in other lane modules), and
`exponentiation.threshold` is left at its default.  Kernel evaluation (`decide`) only on closed
numerals.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed ternary digit.
`quiet x` : no column of x carries the digit 2 (the predicate of the gate).
`F0 n` := quiet (n ^ 3) and `F1 n` := quiet (4 * n ^ 3): the two faces of the gate, in the
notation of the report F-CUBE (F_eps = {n : 4 ^ eps * n ^ 3 quiet}, eps = 0, 1).

Every statement was checked in exact arithmetic by `../scripts/r6c_check.py` before it was
proved (MATCH / MISMATCH counts are printed there for y < 20000 and t, k <= 12).

Contents.
  0. Digit tools: `digit_lt`, `digit_zero`, `digit_small`, `digit_add_shift`, `digit_mul_pow_lt`,
     `digit_mul_pow_ge`, `digit_add_block_lt`, `digit_add_block_ge`, `quiet_mul_pow`,
     `quiet_add_block`, `quiet_zero`, `quiet_one`.
  1. Repunits `rep t = (3 ^ t - 1) / 2`: `two_mul_rep`, `rep_lt`, `rep_succ`, `rep_add`,
     `rep_digit`, `rep_quiet`, `repunit_cube`, `rep_cube_blocks`, `rep_cube_digits`,
     `rep_mem_F1` (r t in F1 for t >= 1), `rep_mem_F0_iff` (r t in F0 iff t odd, t >= 1), with
     the geometric sums `geo m = 1 + 9 + ... + 9 ^ (m - 1)` as the even-column blocks.
  2. The odd core family `nk k = 3 ^ (2 k - 1) + 3 ^ k + 1` (k >= 3): `nk_cube` (the nine
     distinct powers), `nk_mem_F0`, `nk_four_digit` (column 2 k + 1 of 4 * n k ^ 3 is 2),
     `nk_not_mem_F1`; the sparse numbers `sparse gs` carry the digit 1 in the columns given by
     the running sums of the gaps `gs`.
  3. Finite sums `sumTo f N` over `List.range N`: `digit_expansion` (the ternary digit
     expansion), `cube_triple`, `cube_columns` (y ^ 3 = Σ_{m < 3 L} col y m * 3 ^ m for
     y < 3 ^ L), and the column coefficient `col y n` = Σ_{i + j + k = n} d i y d j y d k y.
  4. The carry law: `kappa y`, `kappa4 y`, `carry_identity`, and
     `cube_digit : d n (y ^ 3) = (col y n + kappa y n) % 3`,
     `cube_digit_four : d n (4 * y ^ 3) = (4 * col y n + kappa4 y n) % 3`.
  5. The mod-3 law: `cube_mod_three`, `colB_mod`, `col_mod` (col y n = 0 mod 3 for 3 ∤ n),
     `col_three` (col y (3 i) = d i y mod 3), `cube_digit_nonmult`, `cube_digit_mult`.
  6. The low-digit conditions (Corollary C1 of the report): `F0_shift`, `F1_shift`,
     `digit_zero_cube`, `digit_zero_cube_four`, `member_digit_zero`, `cube_low`,
     `cube_digit_two`, `cube_digit_two_four`, `member_digit_one`, `mod_nine`,
     `member_mod_nine`, `face_zero`, `face_four`, `three_free_decomp`, `C1_F0`, `C1_F1`.

Refuted forms (exact arithmetic; smallest counterexamples):
  * "d 3 (y ^ 3) = (2 * d 1 y + d 2 y) % 3 for every y = 1 (mod 3)": false at y = 7
    (d 3 (343) = 0, right side 1).  The digit d 1 y must be 0 or 1 (theorem `face_zero`).
  * "d 3 (4 * y ^ 3) = d 2 y % 3 for every y = 1 (mod 3)": false at y = 7
    (d 3 (1372) = 2, right side 0).  The digit d 1 y must be 0 or 1 (theorem `face_four`).
  * "the cube of an even-indexed repunit has the block form with a second high block for
    m = 0": false at m = 0 (r 0 ^ 3 = 0, the block form gives 1); the law needs m >= 1.
-/

import spine

namespace R6C

set_option maxHeartbeats 1000000

/-! ### 0. Digit tools -/

/-- No column carries the digit 2 (the predicate of the gate). -/
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

/-- The first face of the gate: F0 = {n : n ^ 3 is quiet}. -/
def F0 (n : Nat) : Prop := quiet (n ^ 3)

/-- The second face of the gate: F1 = {n : 4 * n ^ 3 is quiet}. -/
def F1 (n : Nat) : Prop := quiet (4 * n ^ 3)

/-- Every digit is 0, 1 or 2. -/
theorem digit_lt (p x : Nat) : d p x < 3 := by
  unfold d
  exact Nat.mod_lt _ (by decide)

/-- Column 0 is the residue modulo 3. -/
theorem digit_zero (x : Nat) : d 0 x = x % 3 := by
  unfold d
  rw [Nat.pow_zero, Nat.div_one]

/-- A number below 3 ^ p has digit 0 in column p. -/
theorem digit_small (x p : Nat) (h : x < 3 ^ p) : d p x = 0 := by
  unfold d
  rw [Nat.div_eq_of_lt h, Nat.zero_mod]

/-- Column p of `a + 3 ^ p * m`: the digit of a plus m, modulo 3. -/
theorem digit_add_shift (p a m : Nat) : d p (a + 3 ^ p * m) = (d p a + m) % 3 := by
  unfold d
  rw [Nat.add_mul_div_left _ _ (three_pow_pos p)]
  omega

/-- Column p of `3 ^ p * m` is m modulo 3. -/
theorem digit_pow_mul (p m : Nat) : d p (3 ^ p * m) = m % 3 := by
  unfold d
  have hdiv : 3 ^ p * m / 3 ^ p = m :=
    Nat.div_eq_of_eq_mul_right (three_pow_pos p) (rfl : 3 ^ p * m = 3 ^ p * m)
  rw [hdiv]

/-- Column p of `3 ^ s * x` below s is 0. -/
theorem digit_mul_pow_lt (s p x : Nat) (hp : p < s) : d p (3 ^ s * x) = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, s = p + (q + 1) := ⟨s - p - 1, by omega⟩
  have hsplit : 3 ^ (p + (q + 1)) * x = 3 ^ p * (3 * (3 ^ q * x)) := by
    rw [Nat.pow_add, Nat.pow_succ]
    nring
  rw [hsplit, digit_pow_mul, Nat.mul_mod_right]

/-- Column p of `3 ^ s * x` at or above s is column p - s of x. -/
theorem digit_mul_pow_ge (s p x : Nat) (hp : s ≤ p) : d p (3 ^ s * x) = d (p - s) x := by
  obtain ⟨q, rfl⟩ : ∃ q, p = s + q := ⟨p - s, by omega⟩
  unfold d
  have hdiv : (3 ^ s * x) / 3 ^ s = x :=
    Nat.div_eq_of_eq_mul_right (three_pow_pos s) (rfl : 3 ^ s * x = 3 ^ s * x)
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv, Nat.add_sub_cancel_left]

/-- Multiplying by a power of 3 shifts the columns: `3 ^ s * x` is quiet exactly when x is. -/
theorem quiet_mul_pow (s x : Nat) : quiet (3 ^ s * x) ↔ quiet x := by
  constructor
  · intro h p
    have hq := h (s + p)
    rwa [digit_mul_pow_ge s (s + p) x (by omega), Nat.add_sub_cancel_left] at hq
  · intro h p
    by_cases hp : s ≤ p
    · rw [digit_mul_pow_ge s p x hp]
      exact h (p - s)
    · rw [digit_mul_pow_lt s p x (by omega)]
      exact (by decide : (0 : Nat) ≠ 2)

/-- Column q of `u + 3 ^ s * v` below s is column q of u. -/
theorem digit_add_block_lt (u v s q : Nat) (hq : q < s) : d q (u + 3 ^ s * v) = d q u := by
  obtain ⟨r, rfl⟩ : ∃ r, s = q + (r + 1) := ⟨s - q - 1, by omega⟩
  have hsplit : 3 ^ (q + (r + 1)) * v = 3 ^ q * (3 * (3 ^ r * v)) := by
    rw [Nat.pow_add, Nat.pow_succ]
    nring
  rw [hsplit, digit_add_shift, Nat.add_mul_mod_self_left]
  have := digit_lt q u
  omega

/-- Column q of `u + 3 ^ s * v` at or above s (u < 3 ^ s) is column q - s of v. -/
theorem digit_add_block_ge (u v s q : Nat) (hu : u < 3 ^ s) (hq : s ≤ q) :
    d q (u + 3 ^ s * v) = d (q - s) v := by
  obtain ⟨r, rfl⟩ : ∃ r, q = s + r := ⟨q - s, by omega⟩
  unfold d
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (three_pow_pos s),
    Nat.div_eq_of_lt hu, Nat.zero_add, Nat.add_sub_cancel_left]

/-- The block law: if u < 3 ^ s then `u + 3 ^ s * v` is quiet exactly when u and v both are. -/
theorem quiet_add_block (u v s : Nat) (hu : u < 3 ^ s) :
    quiet (u + 3 ^ s * v) ↔ quiet u ∧ quiet v := by
  constructor
  · intro h
    refine ⟨fun p => ?_, fun p => ?_⟩
    · by_cases hp : p < s
      · rw [← digit_add_block_lt u v s p hp]
        exact h p
      · rw [digit_small u p
          (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega) : 3 ^ s ≤ 3 ^ p))]
        exact (by decide : (0 : Nat) ≠ 2)
    · have he := digit_add_block_ge u v s (s + p) hu (by omega)
      rw [Nat.add_sub_cancel_left] at he
      rw [← he]
      exact h (s + p)
  · rintro ⟨h1, h2⟩ p
    by_cases hp : p < s
    · rw [digit_add_block_lt u v s p hp]
      exact h1 p
    · rw [digit_add_block_ge u v s p hu (by omega)]
      exact h2 (p - s)

/-- 0 is quiet. -/
theorem quiet_zero : quiet 0 := by
  intro p
  rw [digit_small 0 p (three_pow_pos p)]
  exact (by decide : (0 : Nat) ≠ 2)

/-- 1 is quiet. -/
theorem quiet_one : quiet 1 := by
  intro p
  cases p with
  | zero =>
    rw [digit_zero]
    exact (by decide : (1 : Nat) ≠ 2)
  | succ p =>
    have h1 : (1 : Nat) < 3 ^ (p + 1) := by
      have hp : 3 ^ (p + 1) = 3 ^ p * 3 := Nat.pow_succ 3 p
      have hpos := three_pow_pos p
      omega
    rw [digit_small 1 (p + 1) h1]
    exact (by decide : (0 : Nat) ≠ 2)

/-- 1 < 3 ^ g for g >= 1. -/
theorem one_lt_pow3 (g : Nat) (hg : 1 ≤ g) : 1 < 3 ^ g := by
  obtain ⟨q, rfl⟩ : ∃ q, g = q + 1 := ⟨g - 1, by omega⟩
  rw [Nat.pow_succ]
  have := three_pow_pos q
  omega

/-! ### 1. Repunits -/

/-- The repunit r t = 1 + 3 + 3 ^ 2 + ... + 3 ^ (t - 1) = (3 ^ t - 1) / 2. -/
def rep (t : Nat) : Nat := (3 ^ t - 1) / 2

/-- Powers of 3 are odd. -/
theorem pow3_odd (t : Nat) : 3 ^ t % 2 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- 2 r t + 1 = 3 ^ t: the repunit is the exact half of 3 ^ t - 1. -/
theorem two_mul_rep (t : Nat) : 2 * rep t + 1 = 3 ^ t := by
  have h1 := three_pow_pos t
  have h2 := pow3_odd t
  unfold rep
  omega

/-- r t < 3 ^ t. -/
theorem rep_lt (t : Nat) : rep t < 3 ^ t := by
  have h := two_mul_rep t
  omega

/-- r (t + 1) = 3 r t + 1. -/
theorem rep_succ (t : Nat) : rep (t + 1) = 3 * rep t + 1 := by
  have h := two_mul_rep t
  have h' := two_mul_rep (t + 1)
  rw [Nat.pow_succ] at h'
  omega

/-- r (m + n) = r m + 3 ^ m * r n. -/
theorem rep_add (m n : Nat) : rep (m + n) = rep m + 3 ^ m * rep n := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    have h1 : rep (m + 1 + n) = rep (m + n + 1) := by rw [Nat.add_right_comm]
    rw [h1, rep_succ, ih, rep_succ, Nat.pow_succ]
    nring

/-- The digits of the repunit: column p of r t is 1 for p < t and 0 otherwise. -/
theorem rep_digit (t p : Nat) : d p (rep t) = if p < t then 1 else 0 := by
  induction t generalizing p with
  | zero =>
    have h0 : rep 0 = 0 := by
      unfold rep
      omega
    rw [h0, digit_small 0 p (three_pow_pos p)]
    simp
  | succ t ih =>
    have hb : rep (t + 1) = 1 + 3 ^ 1 * rep t := by
      rw [rep_succ, Nat.pow_one]
      nring
    rw [hb]
    cases p with
    | zero =>
      rw [digit_add_block_lt 1 (rep t) 1 0 (by decide), digit_zero]
      simp
    | succ p =>
      rw [digit_add_block_ge 1 (rep t) 1 (p + 1) (by decide) (by omega), Nat.add_sub_cancel,
        ih p]
      simp

/-- Repunits are quiet. -/
theorem rep_quiet (t : Nat) : quiet (rep t) := by
  intro p
  rw [rep_digit]
  split
  · exact (by decide : (1 : Nat) ≠ 2)
  · exact (by decide : (0 : Nat) ≠ 2)

/-- The cube law of the repunits: 4 r t ^ 3 = r (3 t) - 3 ^ (t + 1) * r t for t >= 1
(the identity holds for every t; the hypothesis records the range of interest). -/
theorem repunit_cube (t : Nat) (_ht : 1 ≤ t) :
    4 * rep t ^ 3 = rep (3 * t) - 3 ^ (t + 1) * rep t := by
  have h1 := two_mul_rep t
  have h2 := two_mul_rep (3 * t)
  have hp : 3 ^ (3 * t) = 3 ^ t * 3 ^ t * 3 ^ t := by
    rw [Nat.mul_comm, Nat.pow_mul, pow_three]
  have hcube : (2 * rep t + 1) * (2 * rep t + 1) * (2 * rep t + 1) =
      8 * (rep t * rep t * rep t) + 12 * (rep t * rep t) + 6 * rep t + 1 := by
    nring
  have hs : 3 ^ (t + 1) * rep t = 6 * (rep t * rep t) + 3 * rep t := by
    rw [Nat.pow_succ, ← h1]
    nring
  rw [hp, ← h1] at h2
  rw [hcube] at h2
  rw [pow_three, hs]
  omega

/-- The block form of the cube law (t >= 1): 4 r t ^ 3 = r (t + 1) + 3 ^ (2 t + 1) * r (t - 1),
a low block of t + 1 ones and a block of t - 1 ones starting in column 2 t + 1. -/
theorem rep_cube_blocks (t : Nat) (ht : 1 ≤ t) :
    4 * rep t ^ 3 = rep (t + 1) + 3 ^ (2 * t + 1) * rep (t - 1) := by
  have h := repunit_cube t ht
  have hsplit : t + 1 + (t + (t - 1)) = 3 * t := by omega
  have h1 : rep (3 * t) = rep (t + 1) + 3 ^ (t + 1) * rep (t + (t - 1)) := by
    rw [← hsplit, rep_add]
  have h2 : rep (t + (t - 1)) = rep t + 3 ^ t * rep (t - 1) := rep_add t (t - 1)
  have hpow : 3 ^ (t + 1) * 3 ^ t = 3 ^ (2 * t + 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [h1, h2] at h
  rw [← hpow]
  have hd : 3 ^ (t + 1) * (rep t + 3 ^ t * rep (t - 1)) =
      3 ^ (t + 1) * rep t + 3 ^ (t + 1) * 3 ^ t * rep (t - 1) := by
    nring
  rw [hd] at h
  omega

/-- The low block of 4 r t ^ 3 stays below its high block: r (t + 1) < 3 ^ (2 t + 1) (t >= 1). -/
theorem rep_lt_block (t : Nat) (ht : 1 ≤ t) : rep (t + 1) < 3 ^ (2 * t + 1) := by
  have h1 := rep_lt (t + 1)
  have h2 : (3 : Nat) ^ (t + 1) ≤ 3 ^ (2 * t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The ternary word of 4 r t ^ 3 (t >= 1): digit 1 in the columns 0..t, digit 0 in the columns
t + 1..2 t, digit 1 in the columns 2 t + 1..3 t - 1 and digit 0 above. -/
theorem rep_cube_digits (t p : Nat) (ht : 1 ≤ t) :
    d p (4 * rep t ^ 3) = if p ≤ t then 1 else if p ≤ 2 * t then 0 else if p < 3 * t then 1 else 0 := by
  rw [rep_cube_blocks t ht]
  by_cases h1 : p ≤ t
  · rw [digit_add_block_lt (rep (t + 1)) _ (2 * t + 1) p (by omega),
      rep_digit, if_pos h1, if_pos (show p < t + 1 by omega)]
  · by_cases h2 : p ≤ 2 * t
    · rw [digit_add_block_lt (rep (t + 1)) _ (2 * t + 1) p (by omega),
        rep_digit, if_neg h1, if_pos h2, if_neg (show ¬ p < t + 1 by omega)]
    · rw [digit_add_block_ge (rep (t + 1)) _ (2 * t + 1) p (rep_lt_block t ht) (by omega),
        rep_digit, if_neg h1, if_neg h2]
      by_cases h3 : p < 3 * t
      · rw [if_pos h3, if_pos (show p - (2 * t + 1) < t - 1 by omega)]
      · rw [if_neg h3, if_neg (show ¬ p - (2 * t + 1) < t - 1 by omega)]

/-- Every repunit r t with t >= 1 lies in F1. -/
theorem rep_mem_F1 (t : Nat) (ht : 1 ≤ t) : F1 (rep t) := by
  unfold F1
  rw [rep_cube_blocks t ht, quiet_add_block _ _ _ (rep_lt_block t ht)]
  exact ⟨rep_quiet _, rep_quiet _⟩

/-- The geometric sum Q m = 1 + 9 + ... + 9 ^ (m - 1): digit 1 in the even columns
0, 2, ..., 2 m - 2 and digit 0 elsewhere. -/
def geo : Nat → Nat
  | 0 => 0
  | m + 1 => 9 * geo m + 1

/-- Q (m + 1) = 9 Q m + 1. -/
theorem geo_succ (m : Nat) : geo (m + 1) = 9 * geo m + 1 := rfl

/-- The geometric sums are quiet. -/
theorem geo_quiet (m : Nat) : quiet (geo m) := by
  induction m with
  | zero => exact quiet_zero
  | succ m ih =>
    have hb : geo (m + 1) = 1 + 3 ^ 2 * geo m := by
      rw [geo_succ]
      omega
    rw [hb, quiet_add_block 1 (geo m) 2 (by decide)]
    exact ⟨quiet_one, ih⟩

/-- 8 Q m + 1 = 9 ^ m. -/
theorem geo_eq (m : Nat) : 8 * geo m + 1 = 9 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [geo_succ, Nat.pow_succ, ← ih]
    nring

/-- 3 ^ (2 m) = 9 ^ m. -/
theorem pow3_two_mul (m : Nat) : 3 ^ (2 * m) = 9 ^ m := by
  rw [Nat.pow_mul]

/-- Q m < 3 ^ (2 m). -/
theorem geo_lt (m : Nat) : geo m < 3 ^ (2 * m) := by
  have h := geo_eq m
  rw [pow3_two_mul]
  omega

/-- Q (m + 1) < 3 ^ (2 m + 1). -/
theorem geo_lt_block (m : Nat) : geo (m + 1) < 3 ^ (2 * m + 1) := by
  have h1 : geo (m + 1) = 9 * geo m + 1 := geo_succ m
  have h2 : 3 ^ (2 * m + 1) = 3 * (8 * geo m + 1) := by
    rw [Nat.pow_succ, pow3_two_mul, ← geo_eq]
    nring
  omega

/-- Q m = 1 (mod 3) for m >= 1. -/
theorem geo_mod (m : Nat) (hm : 1 ≤ m) : geo m % 3 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [geo_succ]
  omega

/-- The even-indexed repunits are four geometric sums: r (2 m) = 4 Q m. -/
theorem rep_even (m : Nat) : rep (2 * m) = 4 * geo m := by
  induction m with
  | zero => simp [rep, geo]
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, rep_succ, rep_succ, ih, geo_succ]
    nring

/-- The odd-indexed repunits: r (2 m + 1) = 12 Q m + 1. -/
theorem rep_odd (m : Nat) : rep (2 * m + 1) = 12 * geo m + 1 := by
  rw [rep_succ, rep_even]
  omega

/-- The cube of an odd-indexed repunit: r (2 m + 1) ^ 3 = Q (m + 1) + 3 ^ (4 m + 3) * Q m. -/
theorem rep_odd_cube (m : Nat) : rep (2 * m + 1) ^ 3 = geo (m + 1) + 3 ^ (4 * m + 3) * geo m := by
  have hb := rep_cube_blocks (2 * m + 1) (by omega)
  have e1 : rep (2 * m + 1 + 1) = 4 * geo (m + 1) := by
    have h : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [h]
    exact rep_even (m + 1)
  have e2 : rep (2 * m) = 4 * geo m := rep_even m
  have e3 : 2 * m + 1 - 1 = 2 * m := by omega
  have p1 : 2 * (2 * m + 1) + 1 = 4 * m + 3 := by omega
  rw [e1, e3, e2, p1] at hb
  have key : 4 * (geo (m + 1) + 3 ^ (4 * m + 3) * geo m) =
      4 * geo (m + 1) + 3 ^ (4 * m + 3) * (4 * geo m) := by
    nring
  omega

/-- The cubes of the odd-indexed repunits are quiet. -/
theorem rep_odd_quiet (m : Nat) : quiet (rep (2 * m + 1) ^ 3) := by
  have hlt : geo (m + 1) < 3 ^ (4 * m + 3) := by
    have h1 := geo_lt (m + 1)
    have h2 : (3 : Nat) ^ (2 * (m + 1)) ≤ 3 ^ (4 * m + 3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [rep_odd_cube]
  exact (quiet_add_block (geo (m + 1)) (geo m) (4 * m + 3) hlt).mpr ⟨geo_quiet (m + 1), geo_quiet m⟩

/-- The cube of an even-indexed repunit for m >= 1:
r (2 m) ^ 3 = Q (m + 1) + 3 ^ (2 m + 1) * (2 Q m + 3 ^ (2 m + 1) * Q (m - 1)). -/
theorem rep_even_cube (m : Nat) (hm : 1 ≤ m) :
    rep (2 * m) ^ 3 = geo (m + 1) + 3 ^ (2 * m + 1) * (2 * geo m + 3 ^ (2 * m + 1) * geo (m - 1)) := by
  have hb := rep_cube_blocks (2 * m) (by omega)
  have e1 : rep (2 * m + 1) = 12 * geo m + 1 := rep_odd m
  have e2 : rep (2 * m - 1) = 12 * geo (m - 1) + 1 := by
    have h : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
    rw [h]
    exact rep_odd (m - 1)
  have p1 : 2 * (2 * m) + 1 = 2 * m + 2 * m + 1 := by omega
  have q : 3 ^ (2 * m + 2 * m + 1) = 3 * (3 ^ (2 * m) * 3 ^ (2 * m)) := by
    rw [Nat.pow_succ, ← Nat.pow_add]
    nring
  have p2 : 3 ^ (2 * m + 1) = 3 * 3 ^ (2 * m) := by
    rw [Nat.pow_succ]
    nring
  have hG : 3 ^ (2 * m) = 8 * geo m + 1 := by
    rw [pow3_two_mul]
    exact (geo_eq m).symm
  rw [e1, e2, p1, q] at hb
  rw [p2]
  have key : 4 * (geo (m + 1) + 3 * 3 ^ (2 * m) * (2 * geo m + 3 * 3 ^ (2 * m) * geo (m - 1))) =
      (12 * geo m + 1) + 3 * (3 ^ (2 * m) * 3 ^ (2 * m)) * (12 * geo (m - 1) + 1) := by
    rw [hG, geo_succ]
    nring
  omega

/-- For m >= 1 the cube of r (2 m) carries the digit 2 in column 2 m + 1. -/
theorem rep_even_digit_two (m : Nat) (hm : 1 ≤ m) : d (2 * m + 1) (rep (2 * m) ^ 3) = 2 := by
  rw [rep_even_cube m hm]
  rw [digit_add_block_ge (geo (m + 1)) _ (2 * m + 1) (2 * m + 1) (geo_lt_block m) (by omega),
    Nat.sub_self, digit_zero]
  have hp : 3 ^ (2 * m + 1) = 3 * 3 ^ (2 * m) := by
    rw [Nat.pow_succ]
    nring
  rw [hp, Nat.mul_assoc]
  have hg := geo_mod m hm
  omega

/-- For t >= 1 the repunit r t lies in F0 exactly when t is odd. -/
theorem rep_mem_F0_iff (t : Nat) (ht : 1 ≤ t) : F0 (rep t) ↔ t % 2 = 1 := by
  unfold F0
  by_cases ho : t % 2 = 1
  · obtain ⟨m, hm1⟩ : ∃ m, t = 2 * m + 1 := ⟨(t - 1) / 2, by have := Nat.div_add_mod t 2; omega⟩
    subst hm1
    exact ⟨fun _ => ho, fun _ => rep_odd_quiet m⟩
  · obtain ⟨m, hm1, hm⟩ : ∃ m, t = 2 * m ∧ 1 ≤ m :=
      ⟨t / 2, by have := Nat.div_add_mod t 2; omega⟩
    subst hm1
    constructor
    · intro h
      have h2 := h (2 * m + 1)
      rw [rep_even_digit_two m hm] at h2
      exact absurd rfl h2
    · intro h
      exact absurd h ho

/-! ### 2. An odd core family in F0 but not in F1 -/

/-- The number with digit 1 in column 0 and in the columns g 1, g 1 + g 2, g 1 + g 2 + g 3, ...
for the gaps g 1, g 2, ... (every other digit 0). -/
def sparse : List Nat → Nat
  | [] => 1
  | g :: gs => 1 + 3 ^ g * sparse gs

/-- A sparse number all whose gaps are at least 1 is quiet. -/
theorem sparse_quiet : ∀ (gs : List Nat), (∀ g ∈ gs, 1 ≤ g) → quiet (sparse gs) := by
  intro gs
  induction gs with
  | nil => intro _; exact quiet_one
  | cons g gs ih =>
    intro h
    have hg : 1 ≤ g := h g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, 1 ≤ g' := fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    show quiet (1 + 3 ^ g * sparse gs)
    exact (quiet_add_block 1 (sparse gs) g (one_lt_pow3 g hg)).mpr ⟨quiet_one, ih hrest⟩

/-- Multiplying a sparse number by 3 ^ a shifts every column up by a. -/
theorem pow_mul_sparse (a g : Nat) (gs : List Nat) :
    3 ^ a * sparse (g :: gs) = 3 ^ a + 3 ^ (a + g) * sparse gs := by
  show 3 ^ a * (1 + 3 ^ g * sparse gs) = _
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_add]

/-- The nine powers of the cube expansion, read off the gap list k + 1, k - 1, 1, k, k - 2, 1,
k - 1, k - 2 (the gaps between 0 < k + 1 < 2 k < 2 k + 1 < 3 k + 1 < 4 k - 1 < 4 k < 5 k - 1 < 6 k - 3). -/
theorem sparse_nk_gaps (k : Nat) (hk : 3 ≤ k) :
    sparse [k + 1, k - 1, 1, k, k - 2, 1, k - 1, k - 2] =
      3 ^ (6 * k - 3) + 3 ^ (5 * k - 1) + 3 ^ (4 * k - 1) + 3 ^ (4 * k) + 3 ^ (3 * k + 1) +
        3 ^ (2 * k + 1) + 3 ^ (2 * k) + 3 ^ (k + 1) + 1 := by
  have e2 : k + 1 + (k - 1) = 2 * k := by omega
  have e4 : 2 * k + 1 + k = 3 * k + 1 := by omega
  have e5 : 3 * k + 1 + (k - 2) = 4 * k - 1 := by omega
  have e6 : 4 * k - 1 + 1 = 4 * k := by omega
  have e7 : 4 * k + (k - 1) = 5 * k - 1 := by omega
  have e8 : 5 * k - 1 + (k - 2) = 6 * k - 3 := by omega
  have hs : sparse ([] : List Nat) = 1 := rfl
  show 1 + 3 ^ (k + 1) * sparse [k - 1, 1, k, k - 2, 1, k - 1, k - 2] = _
  rw [pow_mul_sparse (k + 1) (k - 1) [1, k, k - 2, 1, k - 1, k - 2], e2,
    pow_mul_sparse (2 * k) 1 [k, k - 2, 1, k - 1, k - 2],
    pow_mul_sparse (2 * k + 1) k [k - 2, 1, k - 1, k - 2], e4,
    pow_mul_sparse (3 * k + 1) (k - 2) [1, k - 1, k - 2], e5,
    pow_mul_sparse (4 * k - 1) 1 [k - 1, k - 2], e6,
    pow_mul_sparse (4 * k) (k - 1) [k - 2], e7,
    pow_mul_sparse (5 * k - 1) (k - 2) [], e8, hs]
  nring

/-- The odd core family n k = 3 ^ (2 k - 1) + 3 ^ k + 1. -/
def nk (k : Nat) : Nat := 3 ^ (2 * k - 1) + 3 ^ k + 1

/-- The unit 3 ^ (k - 2) in which the nine powers of n k ^ 3 are measured (k >= 3). -/
def q3 (k : Nat) : Nat := 3 ^ (k - 2)

/-- The cube of n k (k >= 3) as the sparse number with the gaps above. -/
theorem nk_cube_sparse (k : Nat) (hk : 3 ≤ k) :
    nk k ^ 3 = sparse [k + 1, k - 1, 1, k, k - 2, 1, k - 1, k - 2] := by
  have h3 : (3 : Nat) ^ 3 = 27 := by decide
  have h2 : (3 : Nat) ^ 2 = 9 := by decide
  have e1 : 3 ^ (2 * k - 1) = 27 * q3 k * q3 k := by
    have he : 2 * k - 1 = (k - 2) + (k - 2) + 3 := by omega
    rw [he, Nat.pow_add, Nat.pow_add, h3]
    show 3 ^ (k - 2) * (3 ^ (k - 2) * 27) = 27 * q3 k * q3 k
    unfold q3
    nring
  have e2 : 3 ^ k = 9 * q3 k := by
    have h' : 3 ^ ((k - 2) + 2) = 9 * 3 ^ (k - 2) := by
      rw [Nat.pow_add, h2]
      nring
    rw [show (k - 2) + 2 = k by omega] at h'
    exact h'
  have e3 : 3 ^ (k + 1) = 27 * q3 k := by
    have he : k + 1 = (k - 2) + 3 := by omega
    rw [he, Nat.pow_add, h3]
    show 3 ^ (k - 2) * 27 = 27 * q3 k
    unfold q3
    nring
  have e4 : 3 ^ (k - 1) = 3 * q3 k := by
    have h' : 3 ^ ((k - 2) + 1) = 3 ^ (k - 2) * 3 := Nat.pow_succ 3 (k - 2)
    rw [show (k - 2) + 1 = k - 1 by omega] at h'
    show 3 ^ (k - 2) * 3 = 3 * q3 k
    unfold q3
    nring
  unfold nk
  show (3 ^ (2 * k - 1) + 3 ^ k + 1) ^ 3 =
    1 + 3 ^ (k + 1) *
      (1 + 3 ^ (k - 1) *
        (1 + 3 ^ 1 *
          (1 + 3 ^ k *
            (1 + 3 ^ (k - 2) *
              (1 + 3 ^ 1 *
                (1 + 3 ^ (k - 1) *
                  (1 + 3 ^ (k - 2) * 1)))))))
  rw [e1, e2, e3, e4, Nat.pow_one, pow_three, show 3 ^ (k - 2) = q3 k from rfl]
  have sq : (27 * q3 k * q3 k + 9 * q3 k + 1) * (27 * q3 k * q3 k + 9 * q3 k + 1) =
      729 * q3 k * q3 k * q3 k * q3 k + 486 * q3 k * q3 k * q3 k + 135 * q3 k * q3 k +
        18 * q3 k + 1 := by nring
  have lhs : (729 * q3 k * q3 k * q3 k * q3 k + 486 * q3 k * q3 k * q3 k + 135 * q3 k * q3 k +
        18 * q3 k + 1) * (27 * q3 k * q3 k + 9 * q3 k + 1) =
      19683 * q3 k * q3 k * q3 k * q3 k * q3 k * q3 k + 19683 * q3 k * q3 k * q3 k * q3 k * q3 k +
        8748 * q3 k * q3 k * q3 k * q3 k + 2187 * q3 k * q3 k * q3 k + 324 * q3 k * q3 k +
        27 * q3 k + 1 := by nring
  have r2 : 1 + 3 * q3 k * (1 + q3 k) = 1 + 3 * q3 k + 3 * q3 k * q3 k := by nring
  have r3 : 1 + 3 * (1 + 3 * q3 k + 3 * q3 k * q3 k) = 4 + 9 * q3 k + 9 * q3 k * q3 k := by nring
  have r4 : 1 + q3 k * (4 + 9 * q3 k + 9 * q3 k * q3 k) =
      1 + 4 * q3 k + 9 * q3 k * q3 k + 9 * q3 k * q3 k * q3 k := by nring
  have r5 : 1 + 9 * q3 k * (1 + 4 * q3 k + 9 * q3 k * q3 k + 9 * q3 k * q3 k * q3 k) =
      1 + 9 * q3 k + 36 * q3 k * q3 k + 81 * q3 k * q3 k * q3 k +
        81 * q3 k * q3 k * q3 k * q3 k := by nring
  have r6 : 1 + 3 * (1 + 9 * q3 k + 36 * q3 k * q3 k + 81 * q3 k * q3 k * q3 k +
      81 * q3 k * q3 k * q3 k * q3 k) =
      4 + 27 * q3 k + 108 * q3 k * q3 k + 243 * q3 k * q3 k * q3 k +
        243 * q3 k * q3 k * q3 k * q3 k := by nring
  have r7 : 1 + 3 * q3 k * (4 + 27 * q3 k + 108 * q3 k * q3 k + 243 * q3 k * q3 k * q3 k +
      243 * q3 k * q3 k * q3 k * q3 k) =
      1 + 12 * q3 k + 81 * q3 k * q3 k + 324 * q3 k * q3 k * q3 k + 729 * q3 k * q3 k * q3 k * q3 k +
        729 * q3 k * q3 k * q3 k * q3 k * q3 k := by nring
  have r8 : 1 + 27 * q3 k * (1 + 12 * q3 k + 81 * q3 k * q3 k + 324 * q3 k * q3 k * q3 k +
      729 * q3 k * q3 k * q3 k * q3 k + 729 * q3 k * q3 k * q3 k * q3 k * q3 k) =
      1 + 27 * q3 k + 324 * q3 k * q3 k + 2187 * q3 k * q3 k * q3 k + 8748 * q3 k * q3 k * q3 k * q3 k +
        19683 * q3 k * q3 k * q3 k * q3 k * q3 k +
        19683 * q3 k * q3 k * q3 k * q3 k * q3 k * q3 k := by nring
  rw [sq, lhs, r2, r3, r4, r5, r6, r7, r8]

/-- The nine-power expansion of n k ^ 3 (k >= 3): nine distinct powers of 3, so n k ^ 3 is quiet. -/
theorem nk_cube (k : Nat) (hk : 3 ≤ k) :
    nk k ^ 3 = 3 ^ (6 * k - 3) + 3 ^ (5 * k - 1) + 3 ^ (4 * k - 1) + 3 ^ (4 * k) + 3 ^ (3 * k + 1) +
      3 ^ (2 * k + 1) + 3 ^ (2 * k) + 3 ^ (k + 1) + 1 := by
  rw [nk_cube_sparse k hk]
  exact sparse_nk_gaps k hk

/-- Every n k with k >= 3 lies in F0. -/
theorem nk_mem_F0 (k : Nat) (hk : 3 ≤ k) : F0 (nk k) := by
  unfold F0
  rw [nk_cube_sparse k hk]
  apply sparse_quiet
  intro g hg
  rcases List.mem_cons.1 hg with h | hg
  · omega
  rcases List.mem_cons.1 hg with h | hg
  · omega
  rcases List.mem_cons.1 hg with h | hg
  · omega
  rcases List.mem_cons.1 hg with h | hg
  · omega
  rcases List.mem_cons.1 hg with h | hg
  · omega
  rcases List.mem_cons.1 hg with h | hg
  · omega
  rcases List.mem_cons.1 hg with h | hg
  · omega
  rcases List.mem_cons.1 hg with h | hg
  · omega
  cases hg

/-- Column 2 k + 1 of 4 * n k ^ 3 carries the digit 2 (k >= 3). -/
theorem nk_four_digit (k : Nat) (hk : 3 ≤ k) : d (2 * k + 1) (4 * nk k ^ 3) = 2 := by
  have hH : sparse [k, k - 2, 1, k - 1, k - 2] % 3 = 1 := by
    show (1 + 3 ^ k * sparse [k - 2, 1, k - 1, k - 2]) % 3 = 1
    have h' : 3 ^ ((k - 1) + 1) = 3 ^ (k - 1) * 3 := Nat.pow_succ 3 (k - 1)
    rw [show (k - 1) + 1 = k by omega] at h'
    have hk1 : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [h']; nring
    rw [hk1, Nat.mul_assoc]
    omega
  have hsplit : nk k ^ 3 =
      1 + 3 ^ (k + 1) * (1 + 3 ^ (k - 1) * (1 + 3 * sparse [k, k - 2, 1, k - 1, k - 2])) :=
    nk_cube_sparse k hk
  have h3 : (3 : Nat) ^ 3 = 27 := by decide
  have h4 : (3 : Nat) ^ 4 = 81 := by decide
  have e1 : 3 ^ (k + 1) = 27 * q3 k := by
    have he : k + 1 = (k - 2) + 3 := by omega
    rw [he, Nat.pow_add, h3]
    show 3 ^ (k - 2) * 27 = 27 * q3 k
    unfold q3
    nring
  have e2 : 3 ^ (k - 1) = 3 * q3 k := by
    have h' : 3 ^ ((k - 2) + 1) = 3 ^ (k - 2) * 3 := Nat.pow_succ 3 (k - 2)
    rw [show (k - 2) + 1 = k - 1 by omega] at h'
    show 3 ^ (k - 2) * 3 = 3 * q3 k
    unfold q3
    nring
  have e3 : 3 ^ (k + 2) = 81 * q3 k := by
    have he : k + 2 = (k - 2) + 4 := by omega
    rw [he, Nat.pow_add, h4]
    show 3 ^ (k - 2) * 81 = 81 * q3 k
    unfold q3
    nring
  have e4 : 3 ^ (2 * k) = 81 * q3 k * q3 k := by
    have he : 2 * k = (k - 2) + (k - 2) + 4 := by omega
    rw [he, Nat.pow_add, Nat.pow_add, h4]
    show 3 ^ (k - 2) * (3 ^ (k - 2) * 81) = 81 * q3 k * q3 k
    unfold q3
    nring
  have e5 : 3 ^ (2 * k + 1) = 243 * q3 k * q3 k := by
    rw [Nat.pow_succ, e4]
    nring
  have hfive : 4 * (1 + 3 ^ (k + 1) * (1 + 3 ^ (k - 1) * (1 + 3 * sparse [k, k - 2, 1, k - 1, k - 2]))) =
      (1 + 3 + 3 ^ (k + 1) + 3 ^ (k + 2) + 3 ^ (2 * k)) +
        3 ^ (2 * k + 1) * (1 + 4 * sparse [k, k - 2, 1, k - 1, k - 2]) := by
    rw [e1, e2, e3, e4, e5]
    nring
  have hu : 1 + 3 + 3 ^ (k + 1) + 3 ^ (k + 2) + 3 ^ (2 * k) < 3 ^ (2 * k + 1) := by
    have p1 : 3 ^ (k + 1) = 3 * 3 ^ k := by
      rw [Nat.pow_succ]
      nring
    have p2 : 3 ^ (k + 2) = 9 * 3 ^ k := by
      have he : k + 2 = (k + 1) + 1 := by omega
      rw [he, Nat.pow_succ, Nat.pow_succ]
      nring
    have p3 : 3 ^ (2 * k + 1) = 3 * 3 ^ (2 * k) := by
      rw [Nat.pow_succ]
      nring
    have p4 : 3 ^ (2 * k) = 3 ^ k * 3 ^ k := by
      have he : 2 * k = k + k := by omega
      rw [he, Nat.pow_add]
    have h27 : (27 : Nat) ≤ 3 ^ k := by
      have h := Nat.pow_le_pow_right (show 1 ≤ 3 by decide) (show 3 ≤ k by omega)
      omega
    have hmul : 27 * 3 ^ k ≤ 3 ^ k * 3 ^ k := Nat.mul_le_mul_right _ h27
    have hpos := three_pow_pos k
    omega
  rw [hsplit, hfive, digit_add_block_ge _ _ (2 * k + 1) (2 * k + 1) hu (by omega), Nat.sub_self,
    digit_zero]
  omega

/-- No n k with k >= 3 lies in F1. -/
theorem nk_not_mem_F1 (k : Nat) (hk : 3 ≤ k) : ¬ F1 (nk k) := by
  unfold F1
  intro h
  have h2 := h (2 * k + 1)
  rw [nk_four_digit k hk] at h2
  exact absurd rfl h2

/-! ### 3. Finite sums and the column coefficients -/

/-- The finite sum of f over the list `List.range N` (the indices 0, ..., N - 1). -/
def sumTo (f : Nat → Nat) (N : Nat) : Nat := (List.range N).map f |>.sum

/-- Sums over concatenated lists add. -/
theorem sum_append (l₁ l₂ : List Nat) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    show a + (l ++ l₂).sum = (a + l.sum) + l₂.sum
    rw [ih]
    omega

/-- The sum over the empty range. -/
theorem sumTo_zero (f : Nat → Nat) : sumTo f 0 = 0 := by
  simp [sumTo]

/-- The sum over the range 0..N. -/
theorem sumTo_succ (f : Nat → Nat) (N : Nat) : sumTo f (N + 1) = sumTo f N + f N := by
  unfold sumTo
  rw [List.range_succ, List.map_append, sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

/-- The sum of a pointwise sum. -/
theorem sumTo_add (f g : Nat → Nat) (N : Nat) :
    sumTo (fun i => f i + g i) N = sumTo f N + sumTo g N := by
  induction N with
  | zero => simp [sumTo_zero]
  | succ N ih =>
    rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]
    show sumTo f N + sumTo g N + (f N + g N) = sumTo f N + f N + (sumTo g N + g N)
    omega

/-- Multiplying every term by c. -/
theorem sumTo_mul_const (f : Nat → Nat) (c N : Nat) : sumTo (fun i => c * f i) N = c * sumTo f N := by
  induction N with
  | zero => simp [sumTo_zero]
  | succ N ih =>
    rw [sumTo_succ, sumTo_succ, ih]
    show c * sumTo f N + c * f N = c * (sumTo f N + f N)
    nring

/-- Terms that agree below N give the same sum. -/
theorem sumTo_congr (f g : Nat → Nat) (N : Nat) : (∀ i, i < N → f i = g i) →
    sumTo f N = sumTo g N := by
  induction N with
  | zero => intro _; rw [sumTo_zero, sumTo_zero]
  | succ N ih =>
    intro h
    rw [sumTo_succ, sumTo_succ, ih (fun i hi => h i (by omega)), h N (by omega)]

/-- A sum of zeros is zero. -/
theorem sumTo_eq_zero (f : Nat → Nat) (N : Nat) : (∀ i, i < N → f i = 0) → sumTo f N = 0 := by
  induction N with
  | zero => intro _; rw [sumTo_zero]
  | succ N ih =>
    intro h
    rw [sumTo_succ, h N (by omega), ih (fun i hi => h i (by omega)), Nat.add_zero]

/-- Extending the range with vanishing terms does not change the sum. -/
theorem sumTo_extend (f : Nat → Nat) (L N : Nat) : L ≤ N → (∀ i, L ≤ i → i < N → f i = 0) →
    sumTo f N = sumTo f L := by
  induction N with
  | zero =>
    intro hL _
    have h0 : L = 0 := by omega
    subst h0
    rfl
  | succ N ih =>
    intro hL h
    by_cases hLN : L = N + 1
    · subst hLN
      rfl
    · rw [sumTo_succ, h N (by omega) (by omega), Nat.add_zero]
      exact ih (by omega) (fun i hi hiN => h i hi (by omega))

/-- A range sum splits at N. -/
theorem sumTo_shift (f : Nat → Nat) (N r : Nat) :
    sumTo f (N + r) = sumTo f N + sumTo (fun i => f (N + i)) r := by
  induction r with
  | zero => simp [sumTo_zero]
  | succ r ih =>
    have e1 : sumTo f (N + (r + 1)) = sumTo f (N + r) + f (N + r) := by
      have he : N + (r + 1) = (N + r) + 1 := by omega
      rw [he, sumTo_succ]
    have e2 : sumTo (fun i => f (N + i)) (r + 1) =
        sumTo (fun i => f (N + i)) r + f (N + r) :=
      sumTo_succ (fun i => f (N + i)) r
    rw [e1, ih, e2]
    omega

/-- The summand of the column coefficient n of the cube of the digit sequence a:
a i * a j * a k when i + j + k = n, and 0 otherwise. -/
def ind (a : Nat → Nat) (n i j k : Nat) : Nat := if i + j + k = n then a i * a j * a k else 0

/-- The column coefficient n of the cube of the digit sequence a, summed over the indices below N. -/
def colB (a : Nat → Nat) (N n : Nat) : Nat :=
  sumTo (fun i => sumTo (fun j => sumTo (fun k => ind a n i j k) N) N) N

/-- Column coefficient n of the cube of y: the sum of d i y * d j y * d k y over all
i + j + k = n with i, j, k <= n (a finite sum over `List.range (n + 1)`). -/
def col (y n : Nat) : Nat := colB (fun i => d i y) (n + 1) n

/-- The summand is symmetric in its first two indices. -/
theorem ind_swap12 (a : Nat → Nat) (n i j k : Nat) : ind a n i j k = ind a n j i k := by
  unfold ind
  by_cases h : i + j + k = n
  · rw [if_pos h, if_pos (show j + i + k = n by omega)]
    nring
  · rw [if_neg h, if_neg (show ¬ j + i + k = n by omega)]

/-- The summand is symmetric in its last two indices. -/
theorem ind_swap23 (a : Nat → Nat) (n i j k : Nat) : ind a n i j k = ind a n i k j := by
  unfold ind
  by_cases h : i + j + k = n
  · rw [if_pos h, if_pos (show i + k + j = n by omega)]
    nring
  · rw [if_neg h, if_neg (show ¬ i + k + j = n by omega)]

/-- The summand is invariant under the cyclic permutation of its indices. -/
theorem ind_cyclic (a : Nat → Nat) (n i j k : Nat) : ind a n i j k = ind a n j k i :=
  (ind_swap12 a n i j k).trans (ind_swap23 a n j i k)

/-- The column coefficient does not depend on the range once every term with an index in
[N, N') vanishes. -/
theorem colB_bound (a : Nat → Nat) (N N' n : Nat) (hN : N ≤ N')
    (hz : ∀ i j k, N ≤ i → i < N' → j < N' → k < N' → ind a n i j k = 0) :
    colB a N' n = colB a N n := by
  have hzj : ∀ i j k, N ≤ j → i < N' → j < N' → k < N' → ind a n i j k = 0 := by
    intro i j k hj hi hjN hk
    exact (ind_swap12 a n i j k).trans (hz j i k hj hjN hi hk)
  have hzk : ∀ i j k, N ≤ k → i < N' → j < N' → k < N' → ind a n i j k = 0 := by
    intro i j k hk hi hjN hkN
    exact (ind_cyclic a n i j k).trans ((ind_cyclic a n j k i).trans (hz k i j hk hkN hi hjN))
  have hout : ∀ i, N ≤ i → i < N' →
      sumTo (fun j => sumTo (fun k => ind a n i j k) N') N' = 0 := by
    intro i hi hiN
    apply sumTo_eq_zero
    intro j hj
    apply sumTo_eq_zero
    intro k hk
    exact hz i j k hi hiN hj hk
  have hmid : ∀ i j, N ≤ j → i < N' → j < N' → sumTo (fun k => ind a n i j k) N' = 0 := by
    intro i j hj hi hjN
    apply sumTo_eq_zero
    intro k hk
    exact hzj i j k hj hi hjN hk
  have h1 := sumTo_extend (fun i => sumTo (fun j => sumTo (fun k => ind a n i j k) N') N') N N' hN hout
  unfold colB
  rw [h1]
  apply sumTo_congr
  intro i hi
  have hiN : i < N' := by omega
  show sumTo (fun j => sumTo (fun k => ind a n i j k) N') N' =
    sumTo (fun j => sumTo (fun k => ind a n i j k) N) N
  rw [sumTo_extend (fun j => sumTo (fun k => ind a n i j k) N') N N' hN
      (fun j hj hjN => hmid i j hj hiN hjN)]
  apply sumTo_congr
  intro j hj
  have hjN : j < N' := by omega
  exact sumTo_extend (fun k => ind a n i j k) N N' hN (fun k hk hkN => hzk i j k hk hiN hjN hkN)

/-- The digit expansion of y: 3 ^ L * (y / 3 ^ L) + Σ_{i < L} d i y * 3 ^ i = y. -/
theorem digit_expansion (y L : Nat) : 3 ^ L * (y / 3 ^ L) + sumTo (fun i => d i y * 3 ^ i) L = y := by
  induction L with
  | zero => simp [sumTo_zero]
  | succ L ih =>
    have hdd : y / 3 ^ L / 3 = y / 3 ^ (L + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have hdm : 3 * (y / 3 ^ L / 3) + (y / 3 ^ L) % 3 = y / 3 ^ L := Nat.div_add_mod (y / 3 ^ L) 3
    have hd : d L y = (y / 3 ^ L) % 3 := rfl
    have heq : 3 * (y / 3 ^ L / 3) + d L y = y / 3 ^ L := by
      rw [hd]
      exact hdm
    have hsplit : 3 ^ (L + 1) * (y / 3 ^ (L + 1)) +
        (sumTo (fun i => d i y * 3 ^ i) L + d L y * 3 ^ L) =
        3 ^ L * (3 * (y / 3 ^ (L + 1)) + d L y) + sumTo (fun i => d i y * 3 ^ i) L := by
      rw [Nat.pow_succ]
      nring
    rw [sumTo_succ]
    show 3 ^ (L + 1) * (y / 3 ^ (L + 1)) +
        (sumTo (fun i => d i y * 3 ^ i) L + d L y * 3 ^ L) = y
    rw [hsplit, ← hdd, heq, ih]

/-- The product of three range sums as a triple range sum. -/
theorem sumTo_mul3 (f g h : Nat → Nat) (I J K : Nat) :
    sumTo f I * sumTo g J * sumTo h K =
      sumTo (fun i => sumTo (fun j => sumTo (fun k => f i * g j * h k) K) J) I := by
  induction I with
  | zero => simp [sumTo_zero]
  | succ I ih =>
    rw [sumTo_succ, sumTo_succ, ← ih]
    show (sumTo f I + f I) * sumTo g J * sumTo h K =
      sumTo f I * sumTo g J * sumTo h K +
        sumTo (fun j => sumTo (fun k => f I * g j * h k) K) J
    have e1 : sumTo (fun j => sumTo (fun k => f I * g j * h k) K) J =
        sumTo (fun j => f I * (sumTo h K * g j)) J := by
      apply sumTo_congr
      intro j _
      show sumTo (fun k => f I * g j * h k) K = f I * (sumTo h K * g j)
      rw [sumTo_mul_const (fun k => h k) (f I * g j) K]
      nring
    have e2 : sumTo (fun j => f I * (sumTo h K * g j)) J =
        f I * sumTo (fun j => sumTo h K * g j) J :=
      sumTo_mul_const (fun j => sumTo h K * g j) (f I) J
    have e3 : sumTo (fun j => sumTo h K * g j) J = sumTo h K * sumTo g J := by
      show sumTo (fun i => sumTo h K * g i) J = _
      exact sumTo_mul_const (fun j => g j) (sumTo h K) J
    have h2 : sumTo (fun j => sumTo (fun k => f I * g j * h k) K) J = f I * sumTo g J * sumTo h K := by
      rw [e1, e2, e3]
      nring
    rw [h2]
    nring

/-- The cube of y (y < 3 ^ L) as the triple range sum over its digits. -/
theorem cube_triple (y L : Nat) (hy : y < 3 ^ L) :
    y ^ 3 = sumTo (fun i => sumTo (fun j => sumTo (fun k =>
      d i y * d j y * d k y * 3 ^ (i + j + k)) L) L) L := by
  have hexp : sumTo (fun i => d i y * 3 ^ i) L = y := by
    have h := digit_expansion y L
    rw [Nat.div_eq_of_lt hy, Nat.mul_zero, Nat.zero_add] at h
    exact h
  have h : y * y * y = sumTo (fun i => sumTo (fun j => sumTo (fun k =>
        d i y * 3 ^ i * (d j y * 3 ^ j) * (d k y * 3 ^ k)) L) L) L := by
    have h' := sumTo_mul3 (fun i => d i y * 3 ^ i) (fun i => d i y * 3 ^ i)
      (fun i => d i y * 3 ^ i) L L L
    rw [hexp] at h'
    exact h'
  rw [pow_three, h]
  apply sumTo_congr
  intro i _
  apply sumTo_congr
  intro j _
  apply sumTo_congr
  intro k _
  show d i y * 3 ^ i * (d j y * 3 ^ j) * (d k y * 3 ^ k) = d i y * d j y * d k y * 3 ^ (i + j + k)
  rw [Nat.pow_add, Nat.pow_add]
  nring

/-- Grouping a triple range sum by the value of i + j + k below N. -/
theorem sumTo_group (g : Nat → Nat → Nat → Nat) (L N : Nat) :
    sumTo (fun m => sumTo (fun i => sumTo (fun j => sumTo (fun k =>
      if i + j + k = m then g i j k else 0) L) L) L) N =
    sumTo (fun i => sumTo (fun j => sumTo (fun k => if i + j + k < N then g i j k else 0) L) L) L := by
  induction N with
  | zero =>
    rw [sumTo_zero]
    symm
    apply sumTo_eq_zero
    intro i _
    apply sumTo_eq_zero
    intro j _
    apply sumTo_eq_zero
    intro k _
    show (if i + j + k < 0 then g i j k else 0) = 0
    rw [if_neg (by omega)]
  | succ N ih =>
    have hsplit : ∀ i j k, (if i + j + k < N + 1 then g i j k else 0) =
        (if i + j + k < N then g i j k else 0) + (if i + j + k = N then g i j k else 0) := by
      intro i j k
      by_cases h1 : i + j + k < N
      · rw [if_pos (show i + j + k < N + 1 by omega), if_pos h1,
          if_neg (show ¬ i + j + k = N by omega), Nat.add_zero]
      · by_cases h2 : i + j + k = N
        · rw [if_pos (show i + j + k < N + 1 by omega), if_neg h1, if_pos h2, Nat.zero_add]
        · rw [if_neg (show ¬ i + j + k < N + 1 by omega), if_neg h1, if_neg h2, Nat.add_zero]
    rw [sumTo_succ, ih]
    simp only [hsplit, sumTo_add]

/-- Below the range L the column coefficient of y is `col y m` (y < 3 ^ L, m < 3 L). -/
theorem colB_eq_col (y L m : Nat) (hy : y < 3 ^ L) (_hm : m < 3 * L) :
    colB (fun i => d i y) L m = col y m := by
  unfold col
  by_cases h : L ≤ m + 1
  · refine (colB_bound _ L (m + 1) m h ?_).symm
    intro i j k hi hiN hjN hkN
    have hd : d i y = 0 := digit_small y i
      (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (show 1 ≤ 3 by decide) hi))
    unfold ind
    by_cases hc : i + j + k = m
    · rw [if_pos hc]
      show d i y * d j y * d k y = 0
      rw [hd]
      omega
    · rw [if_neg hc]
  · refine colB_bound _ (m + 1) L m (by omega) ?_
    intro i j k hi _ hj hk
    unfold ind
    exact if_neg (show ¬ i + j + k = m by omega)

/-- The cube of y (y < 3 ^ L) as the sum of its column coefficients:
y ^ 3 = Σ_{m < 3 L} col y m * 3 ^ m. -/
theorem cube_columns (y L : Nat) (hy : y < 3 ^ L) :
    y ^ 3 = sumTo (fun m => col y m * 3 ^ m) (3 * L) := by
  have htriple := cube_triple y L hy
  have hgroup : sumTo (fun m => sumTo (fun i => sumTo (fun j => sumTo (fun k =>
        if i + j + k = m then d i y * d j y * d k y * 3 ^ (i + j + k) else 0) L) L) L) (3 * L) =
      sumTo (fun i => sumTo (fun j => sumTo (fun k =>
        if i + j + k < 3 * L then d i y * d j y * d k y * 3 ^ (i + j + k) else 0) L) L) L :=
    sumTo_group (fun i j k => d i y * d j y * d k y * 3 ^ (i + j + k)) L (3 * L)
  have hlow : sumTo (fun i => sumTo (fun j => sumTo (fun k =>
        if i + j + k < 3 * L then d i y * d j y * d k y * 3 ^ (i + j + k) else 0) L) L) L =
      sumTo (fun i => sumTo (fun j => sumTo (fun k => d i y * d j y * d k y * 3 ^ (i + j + k)) L) L) L := by
    apply sumTo_congr
    intro i hi
    apply sumTo_congr
    intro j hj
    apply sumTo_congr
    intro k hk
    show (if i + j + k < 3 * L then d i y * d j y * d k y * 3 ^ (i + j + k) else 0) =
      d i y * d j y * d k y * 3 ^ (i + j + k)
    rw [if_pos (show i + j + k < 3 * L by omega)]
  have h1 : ∀ m, sumTo (fun i => sumTo (fun j => sumTo (fun k =>
        if i + j + k = m then d i y * d j y * d k y * 3 ^ (i + j + k) else 0) L) L) L =
      sumTo (fun i => sumTo (fun j => sumTo (fun k =>
        3 ^ m * ind (fun i => d i y) m i j k) L) L) L := by
    intro m
    apply sumTo_congr
    intro i _
    apply sumTo_congr
    intro j _
    apply sumTo_congr
    intro k _
    show (if i + j + k = m then d i y * d j y * d k y * 3 ^ (i + j + k) else 0) =
      3 ^ m * ind (fun i => d i y) m i j k
    unfold ind
    by_cases hc : i + j + k = m
    · rw [if_pos hc, if_pos hc, hc]
      show d i y * d j y * d k y * 3 ^ m = 3 ^ m * (d i y * d j y * d k y)
      nring
    · rw [if_neg hc, if_neg hc, Nat.mul_zero]
  have hinner : ∀ m, sumTo (fun i => sumTo (fun j => sumTo (fun k =>
        if i + j + k = m then d i y * d j y * d k y * 3 ^ (i + j + k) else 0) L) L) L =
      3 ^ m * colB (fun i => d i y) L m := by
    intro m
    rw [h1 m]
    have e1 : sumTo (fun i => sumTo (fun j => sumTo (fun k =>
          3 ^ m * ind (fun i => d i y) m i j k) L) L) L =
        sumTo (fun i => sumTo (fun j => 3 ^ m * sumTo (fun k => ind (fun i => d i y) m i j k) L) L) L := by
      apply sumTo_congr
      intro i _
      apply sumTo_congr
      intro j _
      exact sumTo_mul_const (fun k => ind (fun i => d i y) m i j k) (3 ^ m) L
    have e2 : sumTo (fun i => sumTo (fun j => 3 ^ m * sumTo (fun k => ind (fun i => d i y) m i j k) L) L) L =
        sumTo (fun i => 3 ^ m * sumTo (fun j => sumTo (fun k => ind (fun i => d i y) m i j k) L) L) L := by
      apply sumTo_congr
      intro i _
      exact sumTo_mul_const (fun j => sumTo (fun k => ind (fun i => d i y) m i j k) L) (3 ^ m) L
    rw [e1, e2, sumTo_mul_const _ (3 ^ m) L]
    rfl
  have hface : ∀ m, m < 3 * L →
      sumTo (fun i => sumTo (fun j => sumTo (fun k =>
        if i + j + k = m then d i y * d j y * d k y * 3 ^ (i + j + k) else 0) L) L) L =
        col y m * 3 ^ m := by
    intro m hm
    rw [hinner m, colB_eq_col y L m hy hm]
    nring
  rw [htriple, ← hlow, ← hgroup]
  exact sumTo_congr _ _ (3 * L) hface

/-! ### 4. The carry law -/

/-- The carry sequence of the cube of y: kappa y 0 = 0 and
kappa y (n + 1) = (col y n + kappa y n) / 3. -/
def kappa (y : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (col y n + kappa y n) / 3

/-- The carry sequence of 4 y ^ 3: kappa4 y 0 = 0 and
kappa4 y (n + 1) = (4 * col y n + kappa4 y n) / 3. -/
def kappa4 (y : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (4 * col y n + kappa4 y n) / 3

/-- kappa y 0 = 0. -/
theorem kappa_zero (y : Nat) : kappa y 0 = 0 := rfl

/-- kappa y (n + 1) = (col y n + kappa y n) / 3. -/
theorem kappa_succ (y n : Nat) : kappa y (n + 1) = (col y n + kappa y n) / 3 := rfl

/-- kappa4 y 0 = 0. -/
theorem kappa4_zero (y : Nat) : kappa4 y 0 = 0 := rfl

/-- kappa4 y (n + 1) = (4 * col y n + kappa4 y n) / 3. -/
theorem kappa4_succ (y n : Nat) : kappa4 y (n + 1) = (4 * col y n + kappa4 y n) / 3 := rfl

/-- The carry identity: for a scale c and a carry sequence k with k 0 = 0 and
k (n + 1) = (c * col y n + k n) / 3, the weighted column sum below N equals the carried
digits below N plus the carry leaving column N - 1 (times 3 ^ N). -/
theorem carry_identity (c y : Nat) (k : Nat → Nat) (hk0 : k 0 = 0)
    (hks : ∀ n, k (n + 1) = (c * col y n + k n) / 3) (N : Nat) :
    sumTo (fun m => c * col y m * 3 ^ m) N =
      sumTo (fun m => (c * col y m + k m) % 3 * 3 ^ m) N + k N * 3 ^ N := by
  induction N with
  | zero => rw [sumTo_zero, sumTo_zero, hk0]
  | succ N ih =>
    have hdm := Nat.div_add_mod (c * col y N + k N) 3
    rw [← hks] at hdm
    obtain ⟨Z, hZ⟩ : ∃ Z, (c * col y N + k N) % 3 = Z := ⟨_, rfl⟩
    rw [hZ] at hdm
    have hD : k N * 3 ^ N + c * col y N * 3 ^ N = Z * 3 ^ N + 3 * (k (N + 1) * 3 ^ N) := by
      rw [Nat.add_comm (k N * 3 ^ N) (c * col y N * 3 ^ N), ← Nat.add_mul, ← hdm]
      nring
    have hA : k (N + 1) * (3 ^ N * 3) = 3 * (k (N + 1) * 3 ^ N) := by nring
    rw [sumTo_succ, sumTo_succ, ih, Nat.pow_succ]
    show sumTo (fun m => (c * col y m + k m) % 3 * 3 ^ m) N + k N * 3 ^ N +
        c * col y N * 3 ^ N =
      sumTo (fun m => (c * col y m + k m) % 3 * 3 ^ m) N +
        (c * col y N + k N) % 3 * 3 ^ N + k (N + 1) * (3 ^ N * 3)
    rw [hZ, hA, Nat.add_assoc, Nat.add_assoc, hD]

/-- A sum of digits below 3 stays below the next power of 3. -/
theorem sumTo_digits_lt (z : Nat → Nat) (N : Nat) : (∀ m, m < N → z m < 3) →
    sumTo (fun m => z m * 3 ^ m) N < 3 ^ N := by
  induction N with
  | zero => intro _; rw [sumTo_zero]; exact three_pow_pos 0
  | succ N ih =>
    intro hz
    have hs := ih (fun m hm => hz m (by omega))
    have hlt := hz N (by omega)
    rw [sumTo_succ]
    show sumTo (fun m => z m * 3 ^ m) N + z N * 3 ^ N < 3 ^ (N + 1)
    rw [Nat.pow_succ]
    rcases (show z N = 0 ∨ z N = 1 ∨ z N = 2 by omega) with h | h | h <;> rw [h] <;> omega

/-- The assembled number Σ_{m < N} z m * 3 ^ m (all z m < 3) has digit z n in column n < N. -/
theorem digit_sumTo (z : Nat → Nat) (N : Nat) : (∀ m, m < N → z m < 3) → ∀ n, n < N →
    d n (sumTo (fun m => z m * 3 ^ m) N) = z n := by
  induction N with
  | zero => intro _ n hn; omega
  | succ N ih =>
    intro hz n hn
    rw [sumTo_succ]
    show d n (sumTo (fun m => z m * 3 ^ m) N + z N * 3 ^ N) = z n
    rcases Nat.lt_or_ge n N with hlt | hge
    · obtain ⟨q, hq⟩ : ∃ q, N = n + 1 + q := ⟨N - n - 1, by omega⟩
      subst hq
      have hp : z (n + 1 + q) * 3 ^ (n + 1 + q) = 3 ^ n * (3 * (3 ^ q * z (n + 1 + q))) := by
        rw [Nat.pow_add, Nat.pow_succ]
        nring
      rw [hp, digit_add_shift, ih (fun m hm => hz m (by omega)) n hlt]
      have hzn : z n < 3 := hz n (by omega)
      omega
    · have hne : n = N := by omega
      rw [hne]
      have hs : sumTo (fun m => z m * 3 ^ m) N < 3 ^ N :=
        sumTo_digits_lt z N (fun m hm => hz m (by omega))
      rw [Nat.mul_comm (z N) (3 ^ N), digit_add_shift, digit_small _ _ hs, Nat.zero_add]
      have hzN := hz N (by omega)
      omega

/-- Every number lies below 3 ^ y. -/
theorem lt_pow3 (y : Nat) : y < 3 ^ y := by
  induction y with
  | zero => exact three_pow_pos 0
  | succ y ih =>
    have hp : 3 ^ (y + 1) = 3 ^ y * 3 := Nat.pow_succ 3 y
    rw [hp]
    have := three_pow_pos y
    omega

/-- The carry law: column n of c * y ^ 3 is (c * col y n + k n) % 3 for every carry sequence k
of scale c (k 0 = 0, k (n + 1) = (c * col y n + k n) / 3). -/
/-- Every column of the cube at or beyond 3 y vanishes. -/
theorem col_zero (y m : Nat) (hm : 3 * y ≤ m) : col y m = 0 := by
  have hy : y < 3 ^ y := lt_pow3 y
  have hd : ∀ i, y ≤ i → d i y = 0 := fun i hi =>
    digit_small y i (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (show 1 ≤ 3 by decide) hi))
  unfold col colB
  apply sumTo_eq_zero
  intro i _
  apply sumTo_eq_zero
  intro j _
  apply sumTo_eq_zero
  intro k _
  unfold ind
  by_cases hc : i + j + k = m
  · rw [if_pos hc]
    show d i y * d j y * d k y = 0
    rcases Nat.lt_or_ge y i with h | h
    · rcases Nat.lt_or_ge y j with h2 | h2
      · have hk' : y ≤ k := by omega
        rw [hd k hk']
        omega
      · rw [hd j h2]
        omega
    · rw [hd i h]
      omega
  · rw [if_neg hc]

/-- The carry law: column n of c * y ^ 3 is (c * col y n + k n) % 3 for every carry sequence k
of scale c (k 0 = 0, k (n + 1) = (c * col y n + k n) / 3). -/
theorem cube_digit_gen (c y : Nat) (k : Nat → Nat) (hk0 : k 0 = 0)
    (hks : ∀ n, k (n + 1) = (c * col y n + k n) / 3) (n : Nat) :
    d n (c * y ^ 3) = (c * col y n + k n) % 3 := by
  have hy : y < 3 ^ y := lt_pow3 y
  have h1 : sumTo (fun m => c * col y m * 3 ^ m) (3 * y) =
      c * sumTo (fun m => col y m * 3 ^ m) (3 * y) := by
    have e1 : sumTo (fun m => c * col y m * 3 ^ m) (3 * y) =
        sumTo (fun i => c * (col y i * 3 ^ i)) (3 * y) := by
      apply sumTo_congr
      intro m _
      show c * col y m * 3 ^ m = c * (col y m * 3 ^ m)
      nring
    rw [e1, sumTo_mul_const (fun i => col y i * 3 ^ i) c (3 * y)]
  have hscale : c * y ^ 3 = sumTo (fun m => c * col y m * 3 ^ m) (3 * y) := by
    rw [cube_columns y y hy, ← h1]
  have hz : ∀ m, 3 * y ≤ m → c * col y m * 3 ^ m = 0 := by
    intro m hm
    rw [col_zero y m hm, Nat.mul_zero, Nat.zero_mul]
  have hbig : sumTo (fun m => c * col y m * 3 ^ m) (3 * y + (n + 1)) =
      sumTo (fun m => c * col y m * 3 ^ m) (3 * y) :=
    sumTo_extend _ (3 * y) (3 * y + (n + 1)) (by omega) (fun m hm _ => hz m hm)
  have hsplit : sumTo (fun m => c * col y m * 3 ^ m) (3 * y + (n + 1)) =
      sumTo (fun m => c * col y m * 3 ^ m) (n + 1) +
        sumTo (fun m => c * col y (n + 1 + m) * 3 ^ (n + 1 + m)) (3 * y) := by
    have hs := sumTo_shift (fun m => c * col y m * 3 ^ m) (n + 1) (3 * y)
    rw [Nat.add_comm (3 * y) (n + 1)]
    exact hs
  have htail : sumTo (fun m => c * col y (n + 1 + m) * 3 ^ (n + 1 + m)) (3 * y) =
      3 ^ (n + 1) * sumTo (fun m => c * col y (n + 1 + m) * 3 ^ m) (3 * y) := by
    have e1 : sumTo (fun m => c * col y (n + 1 + m) * 3 ^ (n + 1 + m)) (3 * y) =
        sumTo (fun i => 3 ^ (n + 1) * (c * col y (n + 1 + i) * 3 ^ i)) (3 * y) := by
      apply sumTo_congr
      intro m _
      show c * col y (n + 1 + m) * 3 ^ (n + 1 + m) = 3 ^ (n + 1) * (c * col y (n + 1 + m) * 3 ^ m)
      rw [Nat.pow_add]
      nring
    rw [e1, sumTo_mul_const (fun i => c * col y (n + 1 + i) * 3 ^ i) (3 ^ (n + 1)) (3 * y)]
  have hci := carry_identity c y k hk0 hks (n + 1)
  rw [hscale, ← hbig, hsplit, htail, hci]
  generalize hW : sumTo (fun m => c * col y (n + 1 + m) * 3 ^ m) (3 * y) = W
  have hp : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
  have hA : k (n + 1) * (3 ^ n * 3) + 3 ^ n * 3 * W = 3 ^ n * (3 * (k (n + 1) + W)) := by nring
  show d n (sumTo (fun m => (c * col y m + k m) % 3 * 3 ^ m) (n + 1) +
      (k (n + 1) * 3 ^ (n + 1) + 3 ^ (n + 1) * W)) = (c * col y n + k n) % 3
  rw [hp, Nat.add_assoc, hA, digit_add_shift,
    digit_sumTo _ (n + 1) (fun m _ => Nat.mod_lt _ (by decide)) n (by omega)]
  show ((c * col y n + k n) % 3 * 3 ^ n + 3 * (k (n + 1) + W)) % 3 = (c * col y n + k n) % 3
  omega

/-- Column n of y ^ 3 is (col y n + kappa y n) % 3 (the carry law). -/
theorem cube_digit (y n : Nat) : d n (y ^ 3) = (col y n + kappa y n) % 3 := by
  have h := cube_digit_gen 1 y (kappa y) (kappa_zero y)
    (fun m => by rw [kappa_succ]; omega) n
  simp only [Nat.one_mul] at h
  exact h

/-- Column n of 4 * y ^ 3 is (4 * col y n + kappa4 y n) % 3. -/
theorem cube_digit_four (y n : Nat) : d n (4 * y ^ 3) = (4 * col y n + kappa4 y n) % 3 :=
  cube_digit_gen 4 y (kappa4 y) (kappa4_zero y) (fun m => kappa4_succ y m) n

/-! ### 5. The mod-3 law -/

/-- a * a * a = a (mod 3). -/
theorem cube_mod_three (a : Nat) : a * a * a % 3 = a % 3 := by
  have h1 : a * a * a % 3 = (a * a % 3 * (a % 3)) % 3 := Nat.mul_mod (a * a) a 3
  have h2 : a * a % 3 = (a % 3 * (a % 3)) % 3 := Nat.mul_mod a a 3
  have hlt : a % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [h1, h2]
  rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h | h | h <;>
    rw [h] <;> omega

/-- One more index in the range adds, modulo 3, only the all-equal term. -/
theorem colB_succ_mod (a : Nat → Nat) (N n : Nat) :
    colB a (N + 1) n % 3 = (colB a N n + ind a n N N N) % 3 := by
  have hB1 : sumTo (fun i => sumTo (fun k => ind a n i N k) N) N =
      sumTo (fun i => sumTo (fun j => ind a n i j N) N) N := by
    apply sumTo_congr
    intro i _
    apply sumTo_congr
    intro k _
    exact ind_swap23 a n i N k
  have hC1 : sumTo (fun j => sumTo (fun k => ind a n N j k) N) N =
      sumTo (fun i => sumTo (fun j => ind a n i j N) N) N := by
    apply sumTo_congr
    intro j _
    apply sumTo_congr
    intro k _
    exact ind_cyclic a n N j k
  have hC2 : sumTo (fun j => ind a n N j N) N = sumTo (fun i => ind a n i N N) N := by
    apply sumTo_congr
    intro j _
    exact ind_swap12 a n N j N
  have hD : sumTo (fun k => ind a n N N k) N = sumTo (fun i => ind a n i N N) N := by
    apply sumTo_congr
    intro k _
    exact (ind_cyclic a n N N k).trans (ind_swap12 a n N k N)
  simp only [colB, sumTo_succ, sumTo_add]
  rw [hB1, hC1, hC2, hD]
  omega

/-- The mod-3 law of the column coefficients (Frobenius): colB a N n = a (n / 3) (mod 3) when
3 divides n and n / 3 < N, and = 0 (mod 3) otherwise. -/
theorem colB_mod (a : Nat → Nat) (N n : Nat) :
    colB a N n % 3 = if n % 3 = 0 ∧ n / 3 < N then a (n / 3) % 3 else 0 := by
  induction N with
  | zero =>
    simp only [colB, sumTo_zero, Nat.zero_mod]
    rw [if_neg (show ¬ (n % 3 = 0 ∧ n / 3 < 0) by omega)]
  | succ N ih =>
    rw [colB_succ_mod]
    unfold ind
    by_cases h3 : N + N + N = n
    · rw [if_pos h3]
      rw [if_neg (show ¬ (n % 3 = 0 ∧ n / 3 < N) by omega)] at ih
      rw [if_pos (show n % 3 = 0 ∧ n / 3 < N + 1 by omega), show n / 3 = N by omega]
      have hc := cube_mod_three (a N)
      omega
    · rw [if_neg h3]
      by_cases hn0 : n % 3 = 0
      · by_cases hlt : n / 3 < N
        · rw [if_pos ⟨hn0, hlt⟩] at ih
          rw [if_pos (show n % 3 = 0 ∧ n / 3 < N + 1 by omega)]
          omega
        · rw [if_neg (show ¬ (n % 3 = 0 ∧ n / 3 < N) by omega)] at ih
          rw [if_neg (show ¬ (n % 3 = 0 ∧ n / 3 < N + 1) by omega)]
          omega
      · rw [if_neg (show ¬ (n % 3 = 0 ∧ n / 3 < N) by omega)] at ih
        rw [if_neg (show ¬ (n % 3 = 0 ∧ n / 3 < N + 1) by omega)]
        omega

/-- Column n of the cube (3 ∤ n) is 0 modulo 3. -/
theorem col_mod (y n : Nat) (hn : ¬ 3 ∣ n) : col y n % 3 = 0 := by
  have h3 : n % 3 ≠ 0 := by omega
  unfold col
  rw [colB_mod, if_neg (show ¬ (n % 3 = 0 ∧ n / 3 < n + 1) by omega)]

/-- Column 3 i of the cube is d i y modulo 3. -/
theorem col_three (y i : Nat) : col y (3 * i) % 3 = d i y % 3 := by
  unfold col
  rw [colB_mod, if_pos (show (3 * i) % 3 = 0 ∧ 3 * i / 3 < 3 * i + 1 by omega)]
  show d (3 * i / 3) y % 3 = d i y % 3
  rw [show 3 * i / 3 = i by omega]

/-- Column n (3 ∤ n) of y ^ 3 is the carry alone, modulo 3. -/
theorem cube_digit_nonmult (y n : Nat) (hn : ¬ 3 ∣ n) : d n (y ^ 3) = kappa y n % 3 := by
  rw [cube_digit]
  have h := col_mod y n hn
  omega

/-- Column 3 i of y ^ 3 is d i y plus the carry, modulo 3. -/
theorem cube_digit_mult (y i : Nat) : d (3 * i) (y ^ 3) = (d i y + kappa y (3 * i)) % 3 := by
  rw [cube_digit]
  have h := col_three y i
  omega

/-! ### 6. The low-digit conditions (Corollary C1) -/

/-- (a) Multiplying n by a power of 3 does not change membership in F0. -/
theorem F0_shift (a n : Nat) : F0 (3 ^ a * n) ↔ F0 n := by
  unfold F0
  have h : (3 ^ a * n) ^ 3 = 3 ^ (3 * a) * n ^ 3 := by
    rw [pow_three, pow_three]
    have he : 3 * a = a + a + a := by omega
    rw [he, Nat.pow_add, Nat.pow_add]
    nring
  rw [h, quiet_mul_pow]

/-- (a) Multiplying n by a power of 3 does not change membership in F1. -/
theorem F1_shift (a n : Nat) : F1 (3 ^ a * n) ↔ F1 n := by
  unfold F1
  have h : 4 * (3 ^ a * n) ^ 3 = 3 ^ (3 * a) * (4 * n ^ 3) := by
    rw [pow_three, pow_three]
    have he : 3 * a = a + a + a := by omega
    rw [he, Nat.pow_add, Nat.pow_add]
    nring
  rw [h, quiet_mul_pow]

/-- Column 0 of y ^ 3 is column 0 of y. -/
theorem digit_zero_cube (y : Nat) : d 0 (y ^ 3) = d 0 y := by
  rw [digit_zero, pow_three, cube_mod_three]
  exact (digit_zero y).symm

/-- Column 0 of 4 * y ^ 3 is column 0 of y. -/
theorem digit_zero_cube_four (y : Nat) : d 0 (4 * y ^ 3) = d 0 y := by
  rw [digit_zero, digit_zero, pow_three, Nat.mul_mod, cube_mod_three]
  omega

/-- (b) A member of F0 not divisible by 3 has digit 1 in column 0. -/
theorem member_digit_zero (y : Nat) (h : F0 y) (h3 : ¬ 3 ∣ y) : d 0 y = 1 := by
  have hd : d 0 (y ^ 3) ≠ 2 := h 0
  rw [digit_zero_cube] at hd
  have hmod : y % 3 ≠ 0 := by omega
  have hz : d 0 y ≠ 0 := by
    intro h0
    rw [digit_zero] at h0
    exact hmod h0
  have := digit_lt 0 y
  omega

/-- (b) A member of F1 not divisible by 3 has digit 1 in column 0. -/
theorem member_digit_zero_F1 (y : Nat) (h : F1 y) (h3 : ¬ 3 ∣ y) : d 0 y = 1 := by
  have hd : d 0 (4 * y ^ 3) ≠ 2 := h 0
  rw [digit_zero_cube_four] at hd
  have hmod : y % 3 ≠ 0 := by omega
  have hz : d 0 y ≠ 0 := by
    intro h0
    rw [digit_zero] at h0
    exact hmod h0
  have := digit_lt 0 y
  omega

/-- The number y without its last ternary digit (y / 3); used as the atom of the cube expansion. -/
def m3 (y : Nat) : Nat := y / 3

/-- The low part of the cube of a number with digit 1 in column 0, with m = y / 3:
y ^ 3 = 1 + 9 d 1 y + 27 (d 2 y + m ^ 2 + m ^ 3) + 81 m' for some m' (namely m / 9). -/
theorem cube_low (y : Nat) (h1 : d 0 y = 1) :
    ∃ m', y ^ 3 = 1 + 9 * d 1 y +
      27 * (d 2 y + (y / 3) * (y / 3) + (y / 3) * (y / 3) * (y / 3)) + 81 * m' := by
  have hy : y % 3 = 1 := by
    rw [← digit_zero]
    exact h1
  have hm : y = 1 + 3 * (y / 3) := by
    have := Nat.div_add_mod y 3
    omega
  have hdiv1 : y / 3 / 3 = y / 9 := Nat.div_div_eq_div_mul y 3 3
  have hdiv2 : y / 9 / 3 = y / 27 := Nat.div_div_eq_div_mul y 9 3
  have h1' : 3 * (y / 9) + (y / 3) % 3 = y / 3 := by
    have h := Nat.div_add_mod (y / 3) 3
    rw [hdiv1] at h
    exact h
  have h2' : 3 * (y / 27) + (y / 9) % 3 = y / 9 := by
    have h := Nat.div_add_mod (y / 9) 3
    rw [hdiv2] at h
    exact h
  have hd1 : d 1 y = (y / 3) % 3 := rfl
  have hd2 : d 2 y = (y / 9) % 3 := rfl
  have hsplit : y / 3 = d 1 y + 3 * d 2 y + 9 * (y / 27) := by
    omega
  have hcube : (1 + 3 * m3 y) * (1 + 3 * m3 y) * (1 + 3 * m3 y) =
      1 + 9 * m3 y + 27 * (m3 y * m3 y + m3 y * m3 y * m3 y) := by
    nring
  have hy3 : y ^ 3 = (1 + 3 * m3 y) * (1 + 3 * m3 y) * (1 + 3 * m3 y) := by
    show y ^ 3 = (1 + 3 * (y / 3)) * (1 + 3 * (y / 3)) * (1 + 3 * (y / 3))
    rw [← hm]
    exact pow_three y
  have h9 : 9 * (y / 3) = 9 * d 1 y + 27 * d 2 y + 81 * (y / 27) := by
    omega
  refine ⟨y / 27, ?_⟩
  rw [hy3, hcube]
  show 1 + 9 * m3 y + 27 * (m3 y * m3 y + m3 y * m3 y * m3 y) =
    1 + 9 * d 1 y + 27 * (d 2 y + (y / 3) * (y / 3) + (y / 3) * (y / 3) * (y / 3)) + 81 * (y / 27)
  rw [show m3 y = y / 3 from rfl, h9]
  nring

/-- Column 2 of y ^ 3 for y with digit 1 in column 0: the digit d 1 y. -/
theorem cube_digit_two (y : Nat) (h1 : d 0 y = 1) : d 2 (y ^ 3) = d 1 y := by
  obtain ⟨m', hm'⟩ := cube_low y h1
  have hlt : d 1 y < 3 := digit_lt 1 y
  show (y ^ 3) / 3 ^ 2 % 3 = d 1 y
  rw [show (3 : Nat) ^ 2 = 9 from rfl, hm']
  omega

/-- Column 2 of 4 * y ^ 3 for y with digit 1 in column 0: the digit d 1 y. -/
theorem cube_digit_two_four (y : Nat) (h1 : d 0 y = 1) : d 2 (4 * y ^ 3) = d 1 y := by
  obtain ⟨m', hm'⟩ := cube_low y h1
  have hlt : d 1 y < 3 := digit_lt 1 y
  show (4 * y ^ 3) / 3 ^ 2 % 3 = d 1 y
  rw [show (3 : Nat) ^ 2 = 9 from rfl, hm']
  omega

/-- (c) A member of F0 with digit 1 in column 0 has digit 0 or 1 in column 1. -/
theorem member_digit_one (y : Nat) (h : F0 y) (h1 : d 0 y = 1) : d 1 y ≠ 2 := by
  have hd : d 2 (y ^ 3) ≠ 2 := h 2
  rw [cube_digit_two y h1] at hd
  exact hd

/-- (c) A member of F1 with digit 1 in column 0 has digit 0 or 1 in column 1. -/
theorem member_digit_one_F1 (y : Nat) (h : F1 y) (h1 : d 0 y = 1) : d 1 y ≠ 2 := by
  have hd : d 2 (4 * y ^ 3) ≠ 2 := h 2
  rw [cube_digit_two_four y h1] at hd
  exact hd

/-- The residue modulo 9 is d 0 y + 3 d 1 y. -/
theorem mod_nine (y : Nat) : y % 9 = d 0 y + 3 * d 1 y := by
  have h1 := Nat.div_add_mod y 3
  have h2 := Nat.div_add_mod (y / 3) 3
  have hd0 : d 0 y = y % 3 := digit_zero y
  have hd1 : d 1 y = (y / 3) % 3 := rfl
  omega

/-- (c) A member of F0 not divisible by 3 is 1 or 4 modulo 9. -/
theorem member_mod_nine (y : Nat) (h : F0 y) (h3 : ¬ 3 ∣ y) : y % 9 = 1 ∨ y % 9 = 4 := by
  have h1 := member_digit_zero y h h3
  have h2 := member_digit_one y h h1
  rw [mod_nine, h1]
  have := digit_lt 1 y
  omega

/-- (c) A member of F1 not divisible by 3 is 1 or 4 modulo 9. -/
theorem member_mod_nine_F1 (y : Nat) (h : F1 y) (h3 : ¬ 3 ∣ y) : y % 9 = 1 ∨ y % 9 = 4 := by
  have h1 := member_digit_zero_F1 y h h3
  have h2 := member_digit_one_F1 y h h1
  rw [mod_nine, h1]
  have := digit_lt 1 y
  omega

/-- The face of F0 at depth 4: for y with digit 1 in column 0 and digit 0 or 1 in column 1,
column 3 of y ^ 3 is (2 d 1 y + d 2 y) modulo 3.  (Both hypotheses are needed: y = 7 is a
counterexample to the formula without the second one.) -/
theorem face_zero (y : Nat) (h1 : d 0 y = 1) (h2 : d 1 y ≠ 2) :
    d 3 (y ^ 3) = (2 * d 1 y + d 2 y) % 3 := by
  obtain ⟨m', hm'⟩ := cube_low y h1
  have hlt : d 1 y < 3 := digit_lt 1 y
  have hd1 : d 1 y = (y / 3) % 3 := rfl
  have hm2 : (y / 3) * (y / 3) % 3 = d 1 y * d 1 y % 3 := by
    rw [Nat.mul_mod, ← hd1]
  have hm3 : (y / 3) * (y / 3) * (y / 3) % 3 = d 1 y % 3 := by
    rw [cube_mod_three, ← hd1]
    omega
  show (y ^ 3) / 3 ^ 3 % 3 = (2 * d 1 y + d 2 y) % 3
  rw [show (3 : Nat) ^ 3 = 27 from rfl, hm']
  rcases (show d 1 y = 0 ∨ d 1 y = 1 by omega) with h | h <;>
    rw [h] at hm2 hm3 ⊢ <;> omega

/-- The face of F1 at depth 4: for y with digit 1 in column 0 and digit 0 or 1 in column 1,
column 3 of 4 * y ^ 3 is d 2 y modulo 3.  (y = 7 is a counterexample without the second
hypothesis.) -/
theorem face_four (y : Nat) (h1 : d 0 y = 1) (h2 : d 1 y ≠ 2) :
    d 3 (4 * y ^ 3) = d 2 y % 3 := by
  obtain ⟨m', hm'⟩ := cube_low y h1
  have hlt : d 1 y < 3 := digit_lt 1 y
  have hd1 : d 1 y = (y / 3) % 3 := rfl
  have hm2 : (y / 3) * (y / 3) % 3 = d 1 y * d 1 y % 3 := by
    rw [Nat.mul_mod, ← hd1]
  have hm3 : (y / 3) * (y / 3) * (y / 3) % 3 = d 1 y % 3 := by
    rw [cube_mod_three, ← hd1]
    omega
  show (4 * y ^ 3) / 3 ^ 3 % 3 = d 2 y % 3
  rw [show (3 : Nat) ^ 3 = 27 from rfl, hm']
  rcases (show d 1 y = 0 ∨ d 1 y = 1 by omega) with h | h <;>
    rw [h] at hm2 hm3 ⊢ <;> omega

/-- Every positive integer is a power of 3 times a number not divisible by 3. -/
theorem three_free_decomp (n : Nat) (hn : 1 ≤ n) : ∃ a n', n = 3 ^ a * n' ∧ ¬ 3 ∣ n' := by
  have h := v3_spec n hn
  refine ⟨v3 n, n / 3 ^ v3 n, h.1, ?_⟩
  intro hd
  exact h.2 (by omega)

/-- Corollary C1 for the face F0: a positive member n of F0 is 3 ^ a * n' with 3 ∤ n', the
number n' lies in F0, has digit 1 in column 0, is 1 or 4 modulo 9, and column 3 of its cube
is (2 d 1 n' + d 2 n') modulo 3. -/
theorem C1_F0 (n : Nat) (hn : 1 ≤ n) (h : F0 n) :
    ∃ a n', n = 3 ^ a * n' ∧ ¬ 3 ∣ n' ∧ F0 n' ∧ d 0 n' = 1 ∧ (n' % 9 = 1 ∨ n' % 9 = 4) ∧
      d 3 (n' ^ 3) = (2 * d 1 n' + d 2 n') % 3 := by
  obtain ⟨a, n', hr, hr3⟩ := three_free_decomp n hn
  have hn' : F0 n' := by
    rw [hr] at h
    exact (F0_shift a n').mp h
  have hd0 := member_digit_zero n' hn' hr3
  have hd1 := member_digit_one n' hn' hd0
  have hm9 := member_mod_nine n' hn' hr3
  exact ⟨a, n', hr, hr3, hn', hd0, hm9, face_zero n' hd0 hd1⟩

/-- Corollary C1 for the face F1: a positive member n of F1 is 3 ^ a * n' with 3 ∤ n', the
number n' lies in F1, has digit 1 in column 0, is 1 or 4 modulo 9, and column 3 of 4 * n' ^ 3
is d 2 n' modulo 3. -/
theorem C1_F1 (n : Nat) (hn : 1 ≤ n) (h : F1 n) :
    ∃ a n', n = 3 ^ a * n' ∧ ¬ 3 ∣ n' ∧ F1 n' ∧ d 0 n' = 1 ∧ (n' % 9 = 1 ∨ n' % 9 = 4) ∧
      d 3 (4 * n' ^ 3) = d 2 n' % 3 := by
  obtain ⟨a, n', hr, hr3⟩ := three_free_decomp n hn
  have hn' : F1 n' := by
    rw [hr] at h
    exact (F1_shift a n').mp h
  have hd0 := member_digit_zero_F1 n' hn' hr3
  have hd1 := member_digit_one_F1 n' hn' hd0
  have hm9 := member_mod_nine_F1 n' hn' hr3
  exact ⟨a, n', hr, hr3, hn', hd0, hm9, face_four n' hd0 hd1⟩

#print axioms repunit_cube
#print axioms rep_cube_blocks
#print axioms rep_cube_digits
#print axioms rep_mem_F1
#print axioms rep_mem_F0_iff
#print axioms nk_cube
#print axioms nk_mem_F0
#print axioms nk_four_digit
#print axioms nk_not_mem_F1
#print axioms cube_columns
#print axioms cube_digit
#print axioms cube_digit_four
#print axioms col_mod
#print axioms col_three
#print axioms cube_digit_nonmult
#print axioms cube_digit_mult
#print axioms mod_nine
#print axioms member_mod_nine
#print axioms member_mod_nine_F1
#print axioms face_zero
#print axioms face_four
#print axioms C1_F0
#print axioms C1_F1

end R6C
