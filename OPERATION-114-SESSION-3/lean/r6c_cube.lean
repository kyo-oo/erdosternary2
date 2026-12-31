/-
r6c_cube.lean — SELECTOR ROUND r6c — THE TWO CUBE FACES OF THE GATE: REPUNITS, AN ODD CORE FAMILY,
THE CARRY LAW, THE MOD-3 LAW AND THE LOW-DIGIT CONDITIONS (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`).  No placeholders, no new axioms, no kernel-bypass
tactics, no options.  Kernel evaluation (`decide`) only on closed numerals.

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

/-- Column p of `3 ^ s * x` below s is 0. -/
theorem digit_mul_pow_lt (s p x : Nat) (hp : p < s) : d p (3 ^ s * x) = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, s = p + (q + 1) := ⟨s - p - 1, by omega⟩
  have hsplit : 3 ^ (p + (q + 1)) * x = 3 ^ p * (3 * (3 ^ q * x)) := by
    rw [Nat.pow_add, Nat.pow_succ]
    nring
  rw [hsplit, digit_add_shift, digit_small 0 p (three_pow_pos p), Nat.zero_add,
    Nat.mul_mod_right]

/-- Column p of `3 ^ s * x` at or above s is column p - s of x. -/
theorem digit_mul_pow_ge (s p x : Nat) (hp : s ≤ p) : d p (3 ^ s * x) = d (p - s) x := by
  obtain ⟨q, rfl⟩ : ∃ q, p = s + q := ⟨p - s, by omega⟩
  unfold d
  have hdiv : (3 ^ s * x) / 3 ^ s = x := Nat.div_eq_of_eq_mul_right (three_pow_pos s) rfl
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv, Nat.add_sub_cancel_left]

/-- Multiplying by a power of 3 shifts the columns: `3 ^ s * x` is quiet exactly when x is. -/
theorem quiet_mul_pow (s x : Nat) : quiet (3 ^ s * x) ↔ quiet x := by
  constructor
  · intro h p
    have hq := h (s + p)
    rwa [digit_mul_pow_ge s (s + p) x (Nat.le_refl s), Nat.add_sub_cancel_left] at hq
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
  obtain ⟨r, rfl⟩ : ∃ q, q = s + r := ⟨q - s, by omega⟩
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
    · have he := digit_add_block_ge u v s (s + p) hu (Nat.le_refl s)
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
    have h1 : (1 : Nat) < 3 ^ (p + 1) :=
      Nat.lt_of_lt_of_le (by decide) (Nat.one_le_pow _ _ (by decide))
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
    omega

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

/-- The cube law of the repunits: 4 r t ^ 3 = r (3 t) - 3 ^ (t + 1) * r t for t >= 1. -/
theorem repunit_cube (t : Nat) (ht : 1 ≤ t) :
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
  rfl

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
  rw [rep_odd_cube, quiet_add_block _ _ _ hlt, quiet_mul_pow]
  exact ⟨geo_quiet _, geo_quiet _⟩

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
  have h1 : 2 * (2 * m) + 1 = 2 * m + 2 * m + 1 := by omega
  have p1 : 2 * (2 * m) + 1 = 3 * (3 ^ (2 * m) * 3 ^ (2 * m)) := by
    rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    nring
  have p2 : 3 ^ (2 * m + 1) = 3 * 3 ^ (2 * m) := by rw [Nat.pow_succ]
  have hG : 3 ^ (2 * m) = 8 * geo m + 1 := by
    rw [pow3_two_mul]
    exact (geo_eq m).symm
  rw [e1, e2, p1] at hb
  rw [p2]
  have key : 4 * (geo (m + 1) + 3 * 3 ^ (2 * m) * (2 * geo m + 3 * 3 ^ (2 * m) * geo (m - 1))) =
      (12 * geo m + 1) + 3 * (3 ^ (2 * m) * 3 ^ (2 * m)) * (12 * geo (m - 1) + 1) := by
    rw [geo_succ]
    nringh hG
  have h4 : 4 * rep (2 * m) ^ 3 =
      4 * (geo (m + 1) + 3 * 3 ^ (2 * m) * (2 * geo m + 3 * 3 ^ (2 * m) * geo (m - 1))) :=
    hb.trans key.symm
  omega

/-- For m >= 1 the cube of r (2 m) carries the digit 2 in column 2 m + 1. -/
theorem rep_even_digit_two (m : Nat) (hm : 1 ≤ m) : d (2 * m + 1) (rep (2 * m) ^ 3) = 2 := by
  rw [rep_even_cube m hm]
  rw [digit_add_block_ge _ _ (2 * m + 1) (2 * m + 1) (geo_lt_block m) (Nat.le_refl _),
    Nat.add_sub_cancel_left, digit_zero]
  have hp : 3 ^ (2 * m + 1) = 3 * 3 ^ (2 * m) := by rw [Nat.pow_succ]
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
    have hg : 1 ≤ g := h g (List.mem_cons_self g gs)
    have hrest : ∀ g' ∈ gs, 1 ≤ g := fun g' hg' => h g' (List.mem_cons_of_mem g hg')
    show quiet (1 + 3 ^ g * sparse gs)
    exact (quiet_add_block 1 (sparse gs) g (one_lt_pow3 g hg)).mp ⟨quiet_one, ih hrest⟩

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

/-- The cube of n k (k >= 3) as the sparse number with the gaps above. -/
theorem nk_cube_sparse (k : Nat) (hk : 3 ≤ k) :
    nk k ^ 3 = sparse [k + 1, k - 1, 1, k, k - 2, 1, k - 1, k - 2] := by
  have h3 : (3 : Nat) ^ 3 = 27 := by decide
  have h2 : (3 : Nat) ^ 2 = 9 := by decide
  have e1 : 3 ^ (2 * k - 1) = 27 * 3 ^ (k - 2) * 3 ^ (k - 2) := by
    have he : 2 * k - 1 = (k - 2) + (k - 2) + 3 := by omega
    rw [he, Nat.pow_add, Nat.pow_add, h3]
    nring
  have e2 : 3 ^ k = 9 * 3 ^ (k - 2) := by
    have he : k = (k - 2) + 2 := by omega
    rw [he, Nat.pow_add, h2]
    nring
  have e3 : 3 ^ (k + 1) = 27 * 3 ^ (k - 2) := by
    have he : k + 1 = (k - 2) + 3 := by omega
    rw [he, Nat.pow_add, h3]
    nring
  have e4 : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by
    have he : k - 1 = (k - 2) + 1 := by omega
    rw [he, Nat.pow_add, Nat.pow_one]
    nring
  unfold nk
  show (3 ^ (2 * k - 1) + 3 ^ k + 1) ^ 3 =
    1 + 3 ^ (k + 1) * (1 + 3 ^ (k - 1) * (1 + 3 ^ 1 * (1 + 3 ^ k * (1 + 3 ^ (k - 2) *
      (1 + 3 ^ 1 * (1 + 3 ^ (k - 1) * (1 + 3 ^ (k - 2) * 1))))))))
  rw [e1, e2, e3, e4, Nat.pow_one, pow_three]
  nring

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
  simp only [List.mem_cons, List.mem_singleton] at hg
  omega

/-- Column 2 k + 1 of 4 * n k ^ 3 carries the digit 2 (k >= 3). -/
theorem nk_four_digit (k : Nat) (hk : 3 ≤ k) : d (2 * k + 1) (4 * nk k ^ 3) = 2 := by
  have hH : sparse [k, k - 2, 1, k - 1, k - 2] % 3 = 1 := by
    show (1 + 3 ^ k * sparse [k - 2, 1, k - 1, k - 2]) % 3 = 1
    have hk1 : 3 ^ k = 3 * 3 ^ (k - 1) := by
      have he : k = (k - 1) + 1 := by omega
      rw [he, Nat.pow_succ]
    rw [hk1]
    omega
  have hsplit : nk k ^ 3 =
      1 + 3 ^ (k + 1) * (1 + 3 ^ (k - 1) * (1 + 3 * sparse [k, k - 2, 1, k - 1, k - 2])) :=
    nk_cube_sparse k hk
  have h3 : (3 : Nat) ^ 3 = 27 := by decide
  have h2 : (3 : Nat) ^ 2 = 9 := by decide
  have h4 : (3 : Nat) ^ 4 = 81 := by decide
  have e1 : 3 ^ (k + 1) = 27 * 3 ^ (k - 2) := by
    have he : k + 1 = (k - 2) + 3 := by omega
    rw [he, Nat.pow_add, h3]
    nring
  have e2 : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by
    have he : k - 1 = (k - 2) + 1 := by omega
    rw [he, Nat.pow_add, Nat.pow_one]
    nring
  have e3 : 3 ^ (k + 2) = 81 * 3 ^ (k - 2) := by
    have he : k + 2 = (k - 2) + 4 := by omega
    rw [he, Nat.pow_add, h4]
    nring
  have e4 : 3 ^ (2 * k) = 81 * 3 ^ (k - 2) * 3 ^ (k - 2) := by
    have he : 2 * k = (k - 2) + (k - 2) + 4 := by omega
    rw [he, Nat.pow_add, Nat.pow_add, h4]
    nring
  have e5 : 3 ^ (2 * k + 1) = 3 * (81 * 3 ^ (k - 2) * 3 ^ (k - 2)) := by
    rw [Nat.pow_succ, e4]
  have hfive : 4 * (1 + 3 ^ (k + 1) * (1 + 3 ^ (k - 1) * (1 + 3 * sparse [k, k - 2, 1, k - 1, k - 2]))) =
      (1 + 3 + 3 ^ (k + 1) + 3 ^ (k + 2) + 3 ^ (2 * k)) +
        3 ^ (2 * k + 1) * (1 + 4 * sparse [k, k - 2, 1, k - 1, k - 2]) := by
    rw [e1, e2, e3, e4, e5]
    nring
  have hu : 1 + 3 + 3 ^ (k + 1) + 3 ^ (k + 2) + 3 ^ (2 * k) < 3 ^ (2 * k + 1) := by
    have p1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ]
    have p2 : 3 ^ (k + 2) = 9 * 3 ^ k := by
      have he : k + 2 = (k + 1) + 1 := by omega
      rw [he, Nat.pow_succ, Nat.pow_succ]
      nring
    have p3 : 3 ^ (2 * k + 1) = 3 * 3 ^ (2 * k) := by rw [Nat.pow_succ]
    have p4 : 3 ^ (2 * k) = 3 ^ k * 3 ^ k := by
      have he : 2 * k = k + k := by omega
      rw [he, Nat.pow_add]
    have h27 : (27 : Nat) ≤ 3 ^ k := by
      have h := Nat.pow_le_pow_right (show 1 ≤ 3 by decide) (show 3 ≤ k by omega)
      omega
    have hmul : 27 * 3 ^ k ≤ 3 ^ k * 3 ^ k := Nat.mul_le_mul_right _ h27
    have hpos := three_pow_pos k
    omega
  rw [hsplit, hfive, digit_add_block_ge _ _ (2 * k + 1) (2 * k + 1) hu (Nat.le_refl _),
    Nat.add_sub_cancel_left, digit_zero]
  omega

/-- No n k with k >= 3 lies in F1. -/
theorem nk_not_mem_F1 (k : Nat) (hk : 3 ≤ k) : ¬ F1 (nk k) := by
  unfold F1
  intro h
  have h2 := h (2 * k + 1)
  rw [nk_four_digit k hk] at h2
  exact absurd rfl h2

#print axioms repunit_cube
#print axioms rep_cube_blocks
#print axioms rep_cube_digits
#print axioms rep_mem_F1
#print axioms rep_mem_F0_iff
#print axioms nk_cube
#print axioms nk_mem_F0
#print axioms nk_four_digit
#print axioms nk_not_mem_F1

end R6C
