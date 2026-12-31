import r4c_transducers
import r5b_order

-- The kernel receipt `cube_residues_kernel` nests 243 bounded quantifiers (each with 15 inner ones);
-- the default recursion depth of the evaluator is too small for it.  This changes no rule of inference.
set_option maxRecDepth 8192

namespace R6B

/-
r6b_distances.lean — SELECTOR ROUND r6b — WHICH DISTANCES CAN SEPARATE TWO QUIET POWERS OF 4
(Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `r4c_transducers`, `r5b_order` and, through them, the earlier lane
modules).  Every statement is unconditional; the only hypotheses are the mathematical ones written in
each statement.  No placeholders, no new axioms, no kernel-bypass tactics.  Kernel evaluation is used
on closed constants only (digit lists, the size receipts of Section 2, the small tables).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.
`quiet x` : no ternary digit of x equals 2.

A distance is a number dd; two powers 4 ^ K and 4 ^ (K + dd) are at distance dd, and
4 ^ (K + dd) = 4 ^ dd * 4 ^ K.  A distance is DEAD when no quiet y > 0 has a quiet multiple 4 ^ dd * y
(then no two quiet powers sit at that distance); it is LIVE otherwise.

The only option of this file is `maxRecDepth 8192` (as in r4a_kill.lean): the kernel receipt
`cube_residues_kernel` nests 243 bounded quantifiers and exceeds the default recursion depth.

Contents.
  1. A generic carry transducer for a list of weights (`wcol`, `wtail`, `wdecomp`, `digit_law`,
     `wcar_bound`), the
     digits-of-y form `digit_mul_pow`, and the digit law of 4 ^ dd (`digit_mul_pow4`) with the carry
     bound for quiet y (`carry_bound_pow4`).  Works for every dd.
  2. THE SIZE CRITERION FOR DEAD DISTANCES.  If m lies in the upper half of the block of numbers
     with its digit count and leading digit 1 (`Half m j` : 3 ^ (j+1) + 1 ≤ 2 m < 4 * 3 ^ j), then
     m * y is quiet for no quiet y > 0 (`dead_of_half`).  In digits: this is exactly the case where
     the leading ternary digits of m are a run of digits 1 followed by a digit 2 (`TopRun`,
     `half_of_top_run`).  The criterion gives `dead_distance` and `no_shadow_pair` for the
     distances 2, 6, 10, 13, 17, 21 by kernel receipts, and the converse law `lower_half_of_quiet`:
     a multiplier with a quiet nonzero multiple lies in the lower half.
  3. The live distance 3 (multiplier 64): the exact criterion (`quiet_sixty_four_iff`, the digits
     of y together with the carries of R4C's transducer), the forced start 110 (`sixty_four_start`),
     receipts and the infinite families 4 * 3 ^ k, 12 * 3 ^ k, 36 * 3 ^ k.
  4. THE CUBE LAW.  For y = 1 + 3 u (y ≡ 1 [3]) the cube is y ^ 3 = 1 + 9 * (u + 3 u ^ 2 + 3 u ^ 3),
     so y ^ 3 is quiet exactly when u * (1 + 3 u + u * (3 u)) = u + 3 u ^ 2 + 3 u ^ 3 is quiet
     (`cube_quiet_of_one`); for
     y ≡ 0 [3] the cube is 27 times a cube (`cube_quiet_of_zero`).  Forced digits of a quiet y with a
     quiet cube (`cube_force`, `cube_force'`): d 1 y = 1 forces d 2 y = 1, and then d 3 y = 1 forces
     d 4 y = 1.  Consequence for exponents: no K ≡ 1 [9] gives two quiet powers 4 ^ K, 4 ^ (3 K)
     (`cube_shadow_nine`).

Refuted forms (exact arithmetic, script `../scripts/r6b_check.py`).
  * "the carry into the block of leading digits of m decides deadness, i.e. for every m the
    deadness of m can be read off from the columns above the top digit of y alone": false.
    Smallest counterexample m = 14 = 112₃: the digits of y above its top digit never force a digit 2
    (y = 3 ^ t gives the loud digit at the top column t itself, not above it), yet 14 is dead
    (14 lies in the upper half: 3 ^ 3 + 1 = 28 ≤ 28 = 2 * 14 < 54).
  * "every multiplier m without a quiet nonzero multiple lies in the upper half of its block":
    not a theorem of this file (the criterion is sufficient, not necessary).  The data below
    3 ^ 16: 4 ^ 11 = 21220002111121₃, 4 ^ 12 = 1011120101000101₃ and 4 ^ 14 = 200201002221012221₃
    have no quiet y > 0 with a quiet multiple 4 ^ dd * y, and none of them lies in the upper half
    (2 * 4 ^ 11 = 8388608 < 3 ^ 14 + 1 = 4782970 is false, so 4 ^ 11 does not start with the digit
    1; 2 * 4 ^ 12 < 3 ^ 16 + 1).
  * "a quiet y with a quiet cube has no two adjacent digits 1 at odd distance from its lowest 1":
    false.  Smallest counterexample y = 28 = 1001₃ (28 ^ 3 = 1010010001₃ is quiet) whose digits
    1 at columns 0 and 3 are three columns apart.  The forced conditions are `cube_force`,
    `cube_force'`; the full list of residues below 243 is `cube_small`.
-/

/-- All ternary digits of x lie in {0, 1}. -/
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

/-! ### 0. Digit helpers -/

/-- Dividing by 3 ^ t shifts the digits down by t columns. -/
theorem digit_div_pow (x t i : Nat) : d i (x / 3 ^ t) = d (i + t) x := by
  unfold d
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm t i]

/-- Dividing by 3 ^ n splits off the digit n: y / 3 ^ n = 3 * (y / 3 ^ (n + 1)) + d n y. -/
theorem div_succ_pow (y n : Nat) : y / 3 ^ n = 3 * (y / 3 ^ (n + 1)) + d n y := by
  have h1 : y / 3 ^ n / 3 = y / 3 ^ (n + 1) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have h3 : 3 * (y / 3 ^ n / 3) + y / 3 ^ n % 3 = y / 3 ^ n := Nat.div_add_mod (y / 3 ^ n) 3
  rw [h1] at h3
  unfold d
  omega

/-- DIGITS OF A SHIFTED NUMBER.  Column j of y * 3 ^ k is 0 below column k and the digit j - k of
y from column k on. -/
theorem digit_mul_pow (y k j : Nat) : d j (y * 3 ^ k) = if j < k then 0 else d (j - k) y := by
  by_cases hj : j < k
  · rw [if_pos hj]
    have hp : 3 ^ j * (y * 3 ^ (k - j)) = y * 3 ^ k := by
      rw [Nat.mul_left_comm (3 ^ j) y (3 ^ (k - j)), ← Nat.pow_add, show j + (k - j) = k from by omega]
    have hkj : k - j = (k - j - 1) + 1 := by omega
    unfold d
    rw [← hp, Nat.mul_div_cancel_left _ (three_pow_pos j), Nat.mul_mod, hkj, pow3_succ_mod]
    simp
  · rw [if_neg hj]
    by_cases hk : k = 0
    · subst hk
      simp
    · obtain ⟨s, hs⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
      subst hs
      have h := digit_shift (3 ^ (s + 1) * y) s (j - (s + 1))
      rw [Nat.mul_div_cancel_left _ (three_pow_pos (s + 1)),
        show s + 1 + (j - (s + 1)) = j from by omega] at h
      rw [Nat.mul_comm y (3 ^ (s + 1))]
      exact h

/-- Shifting by one column: column p + 1 of 3 * y is column p of y. -/
theorem digit_three_mul_succ (y p : Nat) : d (p + 1) (3 * y) = d p y := by
  have h := digit_div_pow (3 * y) 1 p
  rw [Nat.pow_one, Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at h
  exact h.symm

/-- Column 0 of 3 * y is 0. -/
theorem digit_three_mul_zero (y : Nat) : d 0 (3 * y) = 0 := by
  rw [R1B.digit_zero, Nat.mul_mod]
  simp

/-- Shifting by a column preserves quietness. -/
theorem quiet_three_mul (y : Nat) : quiet (3 * y) ↔ quiet y := by
  constructor
  · intro h p
    have h1 := h (p + 1)
    rwa [digit_three_mul_succ y p] at h1
  · intro h p
    cases p with
    | zero => rw [digit_three_mul_zero]; decide
    | succ p =>
      rw [digit_three_mul_succ]
      exact h p

/-- A number all of whose digits vanish is 0: here, a number whose digits above column t vanish
is below 3 ^ (t + 1). -/
theorem lt_three_pow_succ_of_digits (y t : Nat) (hvan : ∀ j, t < j → d j y = 0) : y < 3 ^ (t + 1) := by
  apply Classical.byContradiction
  intro hge
  have hd : ∀ i, d i (y / 3 ^ (t + 1)) = 0 := fun i =>
    (digit_div_pow y (t + 1) i).trans (hvan (i + (t + 1)) (by omega))
  have hpos : 0 < y / 3 ^ (t + 1) := by
    apply Nat.pos_of_ne_zero
    intro h0
    have h1 := Nat.div_add_mod y (3 ^ (t + 1))
    rw [h0] at h1
    simp only [Nat.mul_zero, Nat.zero_add] at h1
    have h2 : y % 3 ^ (t + 1) < 3 ^ (t + 1) := Nat.mod_lt _ (three_pow_pos (t + 1))
    omega
  have hx : y / 3 ^ (t + 1) % 3 ^ (y / 3 ^ (t + 1) + 1) = y / 3 ^ (t + 1) := by
    apply Nat.mod_eq_of_lt
    have h1 := R4C.lt_three_pow_self (y / 3 ^ (t + 1))
    have h2 := R1A.three_pow_le (Nat.le_succ (y / 3 ^ (t + 1)))
    omega
  obtain ⟨i, hi, hne⟩ := R4C.exists_digit (y / 3 ^ (t + 1) + 1) (y / 3 ^ (t + 1)) (by rw [hx]; omega)
  exact hne (hd i)

/-! ### 1. A generic carry transducer for a list of weights -/

/-- The value of the weight list w (LSB first) at y: Σ_k w_k · 3 ^ k · y. -/
def wval : List Nat → Nat → Nat
  | [], _ => 0
  | a :: w, y => a * y + wval w (3 * y)

/-- Raw sum of column j for the weights w: Σ_k w_k · d j (y · 3 ^ k). -/
def wcol : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | a :: w, y, j => a * d j y + wcol w (3 * y) j

/-- The digits of y at or above column n, weighted: Σ_k w_k · (y · 3 ^ k) / 3 ^ n. -/
def wtail : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | a :: w, y, n => a * (y / 3 ^ n) + wtail w (3 * y) n

/-- The digit sum of the weights with their place values: Σ_k w_k · 3 ^ k. -/
def wsum : List Nat → Nat
  | [] => 0
  | a :: w => a + 3 * wsum w

/-- The value of the weights at y is their place-value sum times y. -/
theorem wval_wsum (w : List Nat) : ∀ y, wval w y = wsum w * y := by
  induction w with
  | nil => intro y; simp [wval, wsum]
  | cons a w ih =>
    intro y
    simp only [wval, wsum, ih (3 * y)]
    nring

theorem wsum_append (l₂ : List Nat) : ∀ (l₁ : List Nat),
    wsum (l₁ ++ l₂) = wsum l₁ + 3 ^ l₁.length * wsum l₂ := by
  intro l₁
  induction l₁ with
  | nil => simp [wsum]
  | cons a l ih =>
    simp only [List.cons_append, wsum, List.length_cons, ih, Nat.pow_succ]
    nring

theorem wtail_zero (w : List Nat) : ∀ y, wtail w y 0 = wval w y := by
  induction w with
  | nil => intro y; rfl
  | cons a w ih => intro y; simp only [wtail, wval, ih (3 * y), Nat.pow_zero, Nat.div_one]

/-- THE STEP OF THE TAIL.  The weighted tail at column n is the raw sum of column n plus three
times the tail at column n + 1. -/
theorem wtail_step (w : List Nat) : ∀ (y n : Nat), wtail w y n = wcol w y n + 3 * wtail w y (n + 1) := by
  induction w with
  | nil => intro y n; rfl
  | cons a w ih =>
    intro y n
    have h : a * (y / 3 ^ n) = 3 * (a * (y / 3 ^ (n + 1))) + a * d n y := by
      have h0 := div_succ_pow y n
      nringh h0
    simp only [wtail, wcol, ih (3 * y) n, h]
    nring

/-- THE DECOMPOSITION.  If m * y is the value of the weights w at y, then for every n the
product m * y is the number wacc formed by the first n output digits plus 3 ^ n times (carry into
column n + weighted tail at column n). -/
theorem wdecomp (w : List Nat) (m y : Nat) (hm : m * y = wval w y) : ∀ n,
    m * y = R4C.trAcc (wcol w) y n + 3 ^ n * (R4C.trCar (wcol w) y n + wtail w y n) := by
  intro n
  induction n with
  | zero =>
    rw [wtail_zero w y, hm]
    simp [R4C.trAcc, R4C.trCar]
  | succ n ih =>
    have hstep := wtail_step w y n
    have hcar : R4C.trCar (wcol w) y n + wtail w y n
        = R4C.trDig (wcol w) y n + 3 * (R4C.trCar (wcol w) y (n + 1) + wtail w y (n + 1)) := by
      have hdm : 3 * ((wcol w y n + R4C.trCar (wcol w) y n) / 3)
          + (wcol w y n + R4C.trCar (wcol w) y n) % 3 = wcol w y n + R4C.trCar (wcol w) y n :=
        Nat.div_add_mod _ 3
      have he : R4C.trDig (wcol w) y n = (wcol w y n + R4C.trCar (wcol w) y n) % 3 := rfl
      have hc : R4C.trCar (wcol w) y (n + 1) = (wcol w y n + R4C.trCar (wcol w) y n) / 3 := rfl
      rw [he, hc, hstep]
      omega
    rw [ih, R4C.trAcc_succ (wcol w) y n, hcar, Nat.pow_succ 3 n]
    nring

/-- THE DIGIT LAW, GENERIC FORM.  If m * y is the value of the weights w at y, then every column
of m * y is the raw sum of the column plus the carry into the column, modulo 3. -/
theorem digit_law (w : List Nat) (m y : Nat) (hm : m * y = wval w y) (j : Nat) :
    d j (m * y) = (wcol w y j + R4C.trCar (wcol w) y j) % 3 := by
  have h := wdecomp w m y hm (j + 1)
  exact R4C.digit_of_decomp (wcol w) y m (j + 1) _ h j (by omega)

/-- For quiet y every raw sum is at most the digit sum of the weights. -/
theorem wcol_le_sum (w : List Nat) : ∀ (y j : Nat), quiet y → wcol w y j ≤ w.sum := by
  induction w with
  | nil => intro y j _; exact Nat.zero_le _
  | cons a w ih =>
    intro y j hy
    have hd : d j y ≤ 1 := by
      have hne := hy j
      have hlt := R1B.digit_lt j y
      omega
    have h3 : quiet (3 * y) := (quiet_three_mul y).mpr hy
    have hrec := ih (3 * y) j h3
    simp only [wcol, List.sum_cons]
    have hmul : a * d j y ≤ a * 1 := Nat.mul_le_mul_left _ hd
    omega

/-- CARRY BOUND.  If the digit sum of the weights is at most 2 C + 2, then for quiet y every
carry of the transducer is at most C. -/
theorem wcar_bound (w : List Nat) (y C : Nat) (hS : w.sum ≤ 2 * C + 2) (hy : quiet y) :
    ∀ j, R4C.trCar (wcol w) y j ≤ C := by
  have hcol : ∀ j, wcol w y j ≤ w.sum := fun j => wcol_le_sum w y j hy
  intro j
  induction j with
  | zero => exact Nat.zero_le C
  | succ j ih =>
    have h : R4C.trCar (wcol w) y (j + 1) = (wcol w y j + R4C.trCar (wcol w) y j) / 3 := rfl
    rw [h]
    have hc := hcol j
    omega

/-- The low digits of m below column L, LSB first. -/
def dlow (m : Nat) : Nat → List Nat
  | 0 => []
  | L + 1 => dlow m L ++ [d L m]

theorem dlow_length (m : Nat) : ∀ L, (dlow m L).length = L := by
  intro L
  induction L with
  | zero => rfl
  | succ L ih => simp [dlow, ih]

/-- The place-value sum of a single weight is that weight. -/
theorem wsum_singleton (a : Nat) : wsum [a] = a := rfl

/-- The place-value sum of the low digits of m is the residue of m below column L. -/
theorem wsum_dlow (m : Nat) : ∀ L, wsum (dlow m L) = m % 3 ^ L := by
  intro L
  induction L with
  | zero =>
    show (0 : Nat) = m % 3 ^ 0
    rw [Nat.pow_zero, Nat.mod_one]
  | succ L ih =>
    have hs := R1B.mod_split m L
    rw [dlow, wsum_append, dlow_length, ih, wsum_singleton, hs]
    omega

/-- A number below 3 ^ L is the value of its low digits at every y. -/
theorem dlow_val (m L y : Nat) (hm : m < 3 ^ L) : m * y = wval (dlow m L) y := by
  rw [wval_wsum, wsum_dlow, Nat.mod_eq_of_lt hm]

/-- THE DIGIT LAW OF 4 ^ dd.  Below column L (with 4 ^ dd < 3 ^ L) every column of 4 ^ dd * y is
the raw sum Σ_k d k (4 ^ dd) · d j (y · 3 ^ k) — by `digit_mul_pow`, the digits of y in columns
j - k weighted by the ternary digits of 4 ^ dd — plus the carry into the column, modulo 3. -/
theorem digit_mul_pow4 (dd y j L : Nat) (hL : 4 ^ dd < 3 ^ L) :
    d j (4 ^ dd * y) = (wcol (dlow (4 ^ dd) L) y j + R4C.trCar (wcol (dlow (4 ^ dd) L)) y j) % 3 :=
  digit_law _ _ _ (dlow_val _ L y hL) j

/-- CARRY BOUND FOR 4 ^ dd.  If the ternary digit sum of 4 ^ dd below column L is at most 2 C + 2,
then for quiet y every carry of the transducer of 4 ^ dd is at most C. -/
theorem carry_bound_pow4 (dd y C L : Nat)
    (hS : (dlow (4 ^ dd) L).sum ≤ 2 * C + 2) (hy : quiet y) (j : Nat) :
    R4C.trCar (wcol (dlow (4 ^ dd) L)) y j ≤ C :=
  wcar_bound _ y C hS hy j

/-- Receipt: the ternary digits of 4 ^ 2 = 121₃ below column 3. -/
theorem dlow_two : dlow (4 ^ 2) 3 = [1, 2, 1] := by decide

/-- Receipt: the ternary digits of 4 ^ 6 = 12121201₃ below column 8. -/
theorem dlow_six : dlow (4 ^ 6) 8 = [1, 0, 2, 1, 2, 1, 2, 1] := by decide

/-- Receipt: 4 ^ 2 < 3 ^ 3, its digit sum is 4 and the carries are at most 1 for quiet y. -/
theorem carry_two : (4 ^ 2 : Nat) < 3 ^ 3 ∧ (dlow (4 ^ 2) 3).sum = 4 := by decide

/-- Receipt: 4 ^ 6 < 3 ^ 8 and its digit sum is 10 (carries at most 4 for quiet y). -/
theorem carry_six : (4 ^ 6 : Nat) < 3 ^ 8 ∧ (dlow (4 ^ 6) 8).sum = 10 := by decide

/-! ### 2. Dead distances: the size criterion -/

/-- m lies in the upper half of the block of j + 1 digit numbers with leading digit 1:
3 ^ (j + 1) + 1 ≤ 2 m and m < 2 * 3 ^ j. -/
def Half (m j : Nat) : Prop := 3 ^ (j + 1) + 1 ≤ 2 * m ∧ m < 2 * 3 ^ j

/-- THE SIZE CRITERION.  If m lies in the upper half of its block, then m * y is quiet for no
quiet y except 0.  Proof by sizes: above the top column t of y the product m * y is a quiet
number Z with m ≤ Z < 3 m / 2; a quiet number at least m is at least 3 ^ (j + 1) (no quiet
number lies between (3 ^ (j + 1) - 1) / 2 and 3 ^ (j + 1)), and 3 m / 2 ≤ 3 ^ (j + 1). -/
theorem dead_of_half (m j : Nat) (h : Half m j) (y : Nat) (hy : quiet y) : quiet (m * y) ↔ y = 0 := by
  have h' : 3 ^ (j + 1) + 1 ≤ 2 * m ∧ m < 2 * 3 ^ j := h
  obtain ⟨hA, hB⟩ := h'
  constructor
  · intro hq
    apply Classical.byContradiction
    intro hne
    have hypos : 0 < y := by omega
    obtain ⟨t, ht1, htvan⟩ := R4C.top_column y hy hypos
    have hylt : y < 3 ^ (t + 1) := lt_three_pow_succ_of_digits y t htvan
    have hmod : y % 3 ^ (t + 1) = y := Nat.mod_eq_of_lt hylt
    have hb := R1B.quiet_mod_bound (t + 1) y hy
    rw [hmod] at hb
    have hs := R1B.mod_split y t
    rw [ht1, hmod] at hs
    have hge : 3 ^ t ≤ y := by omega
    have hZquiet : quiet (m * y / 3 ^ t) := by
      intro p
      have hd : d p (m * y / 3 ^ t) = d (p + t) (m * y) := digit_div_pow (m * y) t p
      rw [hd]
      exact hq (p + t)
    have hZge : m ≤ m * y / 3 ^ t := by
      have h1 : 3 ^ t * m ≤ m * y := by
        rw [Nat.mul_comm (3 ^ t) m]
        exact Nat.mul_le_mul_left _ hge
      have h2 : 3 ^ t * m / 3 ^ t = m := Nat.mul_div_cancel_left _ (three_pow_pos t)
      have h3 : m ≤ 3 ^ t * m / 3 ^ t := by omega
      have h4 : 3 ^ t * m / 3 ^ t ≤ m * y / 3 ^ t := Nat.div_le_div_right h1
      exact Nat.le_trans h3 h4
    have hZbig : 3 ^ (j + 1) ≤ m * y / 3 ^ t := by
      apply Classical.byContradiction
      intro hlt
      have hm : m * y / 3 ^ t % 3 ^ (j + 1) = m * y / 3 ^ t := Nat.mod_eq_of_lt (by omega)
      have hb2 := R1B.quiet_mod_bound (j + 1) (m * y / 3 ^ t) hZquiet
      rw [hm] at hb2
      have h2m : 2 * m ≤ 2 * (m * y / 3 ^ t) := Nat.mul_le_mul_left _ hZge
      omega
    have hdiv : m * y / 3 ^ t * 3 ^ t ≤ m * y := Nat.div_mul_le_self _ _
    have h1 : 2 * (m * y / 3 ^ t * 3 ^ t) ≤ 2 * (m * y) := Nat.mul_le_mul_left _ hdiv
    have hpow : 3 ^ (t + 1) = 3 ^ t * 3 := Nat.pow_succ 3 t
    have h2 : 2 * (m * y) + m ≤ 3 * (m * 3 ^ t) := by
      have h2a := Nat.mul_le_mul_left m hb
      rw [hpow] at h2a
      calc 2 * (m * y) + m = m * (2 * y + 1) := by nring
        _ ≤ m * (3 ^ t * 3) := h2a
        _ = 3 * (m * 3 ^ t) := by nring
    have h3 : 2 * (m * y / 3 ^ t * 3 ^ t) < 3 * (m * 3 ^ t) := by omega
    have h4 : 2 * (m * y / 3 ^ t) * 3 ^ t < 3 * m * 3 ^ t := by
      calc 2 * (m * y / 3 ^ t) * 3 ^ t = 2 * (m * y / 3 ^ t * 3 ^ t) := by nring
        _ < 3 * (m * 3 ^ t) := h3
        _ = 3 * m * 3 ^ t := by nring
    have hlt : 2 * (m * y / 3 ^ t) < 3 * m := Nat.lt_of_mul_lt_mul_right h4
    have h5 : 2 * 3 ^ (j + 1) ≤ 2 * (m * y / 3 ^ t) := Nat.mul_le_mul_left _ hZbig
    have h6 : 3 * m < 6 * 3 ^ j := by
      have h6' : 3 * (2 * 3 ^ j) = 6 * 3 ^ j := by
        rw [← Nat.mul_assoc]
      rw [← h6']
      exact Nat.mul_lt_mul_of_pos_left hB (by decide)
    have h7 : 2 * 3 ^ (j + 1) = 6 * 3 ^ j := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ j) 3, ← Nat.mul_assoc]
    omega
  · rintro rfl
    rw [Nat.mul_zero]
    exact R4C.quiet_zero

/-- CONVERSE LAW.  A multiplier with a quiet nonzero multiple lies in no upper half. -/
theorem lower_half_of_quiet (m y : Nat) (hy : quiet y) (hne : y ≠ 0) (hq : quiet (m * y)) (j : Nat) :
    ¬ Half m j := fun h => by
  have := (dead_of_half m j h y hy).mp hq
  exact hne this

/-- The repunit with k digits 1: 1 + 3 + ... + 3 ^ (k - 1). -/
def rep : Nat → Nat
  | 0 => 0
  | k + 1 => 3 * rep k + 1

theorem two_rep (k : Nat) : 2 * rep k + 1 = 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [rep, Nat.pow_succ]; omega

theorem rep_pos (k : Nat) (hk : 1 ≤ k) : 1 ≤ rep k := by
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  subst hk'
  rw [rep]
  omega

/-- The leading ternary digits of m are k digits 1 (k ≥ 1) followed by a digit 2 at column b. -/
def TopRun (m : Nat) : Prop := ∃ b k, 1 ≤ k ∧ m / 3 ^ (b + 1) = rep k ∧ d b m = 2

/-- DIGIT FORM OF THE CRITERION.  If the leading digits of m are a run of digits 1 followed by
a digit 2, then m lies in the upper half of its block. -/
theorem half_of_top_run (m : Nat) (h : TopRun m) : ∃ j, Half m j := by
  obtain ⟨b, k, hk, hdiv, hd⟩ := h
  have hdm : m = 3 ^ (b + 1) * (m / 3 ^ (b + 1)) + m % 3 ^ (b + 1) := (Nat.div_add_mod m (3 ^ (b + 1))).symm
  rw [hdiv] at hdm
  have hs := R1B.mod_split m b
  rw [hd] at hs
  rw [hs] at hdm
  -- m = 3 * (3 ^ b * rep k) + (2 * 3 ^ b + m % 3 ^ b)
  rw [Nat.pow_succ 3 b, Nat.mul_comm (3 ^ b) 3, Nat.mul_assoc 3 (3 ^ b) (rep k),
    Nat.mul_comm (3 ^ b) 2] at hdm
  have hlo : m % 3 ^ b < 3 ^ b := Nat.mod_lt _ (three_pow_pos b)
  have hpos : 0 < 3 ^ b := three_pow_pos b
  have hrep := two_rep k
  have hR1 := rep_pos k hk
  have hkey : 3 ^ (b + k + 1) = 6 * (3 ^ b * rep k) + 3 * 3 ^ b := by
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ (b + k)) 3, Nat.pow_add, ← hrep, Nat.mul_add, Nat.mul_one,
      Nat.mul_left_comm (3 ^ b) 2 (rep k)]
    omega
  have hkey2 : 2 * 3 ^ (b + k) = 4 * (3 ^ b * rep k) + 2 * 3 ^ b := by
    rw [Nat.pow_add, ← hrep, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (3 ^ b) 2 (rep k)]
    omega
  have hA : 3 ^ b ≤ 3 ^ b * rep k := by
    have hA' := Nat.mul_le_mul_left (3 ^ b) hR1
    omega
  refine ⟨b + k, ?_⟩
  show 3 ^ (b + k + 1) + 1 ≤ 2 * m ∧ m < 2 * 3 ^ (b + k)
  constructor <;> omega

/-- A dead distance: 4 ^ dd lies in the upper half of its block. -/
def DeadDist (dd : Nat) : Prop := ∃ j, Half (4 ^ dd) j

/-- DEAD DISTANCE.  For a dead distance dd, the only quiet y with a quiet multiple 4 ^ dd * y is 0. -/
theorem dead_distance (dd : Nat) (h : DeadDist dd) (y : Nat) (hy : quiet y) :
    quiet (4 ^ dd * y) ↔ y = 0 := by
  obtain ⟨j, hj⟩ := h
  exact dead_of_half _ j hj y hy

/-- NO SHADOW PAIR AT A DEAD DISTANCE.  For a dead distance dd no exponent K gives two quiet
powers 4 ^ K and 4 ^ (K + dd). -/
theorem no_shadow_pair (dd : Nat) (h : DeadDist dd) (K : Nat) :
    ¬ (quiet (4 ^ K) ∧ quiet (4 ^ (K + dd))) := by
  rintro ⟨hq, hqd⟩
  have hp : 4 ^ dd * 4 ^ K = 4 ^ (K + dd) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [← hp] at hqd
  have h0 : 4 ^ K = 0 := (dead_distance dd h _ hq).mp hqd
  have hpos : 0 < 4 ^ K := Nat.pow_pos (by decide)
  omega

/-- Receipts: the distances 2, 6, 10, 13, 17, 21 are dead (4 ^ dd lies in the upper half). -/
theorem dead_two : DeadDist 2 :=
  ⟨2, by show 3 ^ (2 + 1) + 1 ≤ 2 * 4 ^ 2 ∧ 4 ^ 2 < 2 * 3 ^ 2; decide⟩
theorem dead_six : DeadDist 6 :=
  ⟨7, by show 3 ^ (7 + 1) + 1 ≤ 2 * 4 ^ 6 ∧ 4 ^ 6 < 2 * 3 ^ 7; decide⟩
theorem dead_ten : DeadDist 10 :=
  ⟨12, by show 3 ^ (12 + 1) + 1 ≤ 2 * 4 ^ 10 ∧ 4 ^ 10 < 2 * 3 ^ 12; decide⟩
theorem dead_thirteen : DeadDist 13 :=
  ⟨16, by show 3 ^ (16 + 1) + 1 ≤ 2 * 4 ^ 13 ∧ 4 ^ 13 < 2 * 3 ^ 16; decide⟩
theorem dead_seventeen : DeadDist 17 :=
  ⟨21, by show 3 ^ (21 + 1) + 1 ≤ 2 * 4 ^ 17 ∧ 4 ^ 17 < 2 * 3 ^ 21; decide⟩
theorem dead_twentyone : DeadDist 21 :=
  ⟨26, by show 3 ^ (26 + 1) + 1 ≤ 2 * 4 ^ 21 ∧ 4 ^ 21 < 2 * 3 ^ 26; decide⟩

/-- The dead distances of this file. -/
theorem dead_list : ∀ dd ∈ [2, 6, 10, 13, 17, 21], DeadDist dd := by
  intro dd hdd
  rcases List.mem_cons.mp hdd with rfl | h1
  · exact dead_two
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact dead_six
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact dead_ten
      · rcases List.mem_cons.mp h3 with rfl | h4
        · exact dead_thirteen
        · rcases List.mem_cons.mp h4 with rfl | h5
          · exact dead_seventeen
          · rcases List.mem_cons.mp h5 with rfl | h6
            · exact dead_twentyone
            · cases h6

/-- Receipt in digit form: 16 = 121₃ and 4096 = 12121201₃ start with the digit 1 followed by a 2. -/
theorem top_run_sixteen : TopRun (4 ^ 2) :=
  ⟨1, 1, by decide, by show (4 ^ (2 : Nat)) / 3 ^ (1 + 1) = rep 1; decide, by decide⟩
theorem top_run_4096 : TopRun (4 ^ 6) :=
  ⟨6, 1, by decide, by show (4 ^ (6 : Nat)) / 3 ^ (6 + 1) = rep 1; decide, by decide⟩

/-- Distance 2 (R4C's rigidity theorem, recovered from the size criterion). -/
theorem dead_two_inst (y : Nat) (hy : quiet y) : quiet (4 ^ 2 * y) ↔ y = 0 :=
  dead_distance 2 dead_two y hy

/-- Distance 6. -/
theorem dead_six_inst (y : Nat) (hy : quiet y) : quiet (4 ^ 6 * y) ↔ y = 0 :=
  dead_distance 6 dead_six y hy

/-- No two quiet powers at distance 6. -/
theorem no_pair_six (K : Nat) : ¬ (quiet (4 ^ K) ∧ quiet (4 ^ (K + 6))) := no_shadow_pair 6 dead_six K

/-- No two quiet powers at distance 10. -/
theorem no_pair_ten (K : Nat) : ¬ (quiet (4 ^ K) ∧ quiet (4 ^ (K + 10))) := no_shadow_pair 10 dead_ten K

/-! ### 3. The live distance 3 (multiplier 64 = 2101₃) -/

/-- FORCED START.  A quiet y with a quiet multiple 64 * y whose digit 0 is 1 starts with the
digits 1, 1, 0. -/
theorem sixty_four_start (y : Nat) (hy : quiet y) (hY : quiet (64 * y)) (h0 : d 0 y = 1) :
    d 1 y = 1 ∧ d 2 y = 0 := by
  have hlt1 : d 1 y < 3 := R1B.digit_lt 1 y
  have hne1 : d 1 y ≠ 2 := hy 1
  have hlt2 : d 2 y < 3 := R1B.digit_lt 2 y
  have hne2 : d 2 y ≠ 2 := hy 2
  have hd2 : d 2 (64 * y) = (d 2 y + d 0 y) % 3 := R4C.digit_mul_sixty_four_two y
  have hY2 : d 2 (64 * y) ≠ 2 := hY 2
  rw [h0] at hd2
  by_cases h1 : d 1 y = 0
  · exact absurd hY (R4C.sixty_four_loud_of_ten y hy h0 h1)
  · omega

/-- THE EXACT CRITERION AT DISTANCE 3.  For every y (no hypothesis): 64 * y is quiet exactly
when the digits of y in columns 0 and 1 avoid 2, the raw sum of column 2 avoids 2, and in every
column i + 3 the raw sum d (i+3) y + d (i+1) y + 2 d i y plus the carry of R4C's transducer avoids
the residue 2.  The carry is indispensable: no condition on a window of digits of y alone
expresses this (R4C, refuted forms). -/
theorem quiet_sixty_four_iff (y : Nat) :
    quiet (64 * y) ↔ d 0 y ≠ 2 ∧ d 1 y ≠ 2 ∧ d 2 y + d 0 y ≠ 2 ∧
      ∀ i, (d (i + 3) y + d (i + 1) y + 2 * d i y + R4C.c64 y (i + 3)) % 3 ≠ 2 := by
  have hlt2 : d 2 y < 3 := R1B.digit_lt 2 y
  have hlt0 : d 0 y < 3 := R1B.digit_lt 0 y
  constructor
  · intro h
    have hd2 := R4C.digit_mul_sixty_four_two y
    have h2 := h 2
    rw [hd2] at h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← R4C.digit_mul_sixty_four_zero]; exact h 0
    · rw [← R4C.digit_mul_sixty_four_one]; exact h 1
    · omega
    · intro i
      rw [← R4C.digit_mul_sixty_four_succ]
      exact h (i + 3)
  · rintro ⟨h0, h1, h2, hi⟩ p
    by_cases hp : p = 0
    · rw [hp, R4C.digit_mul_sixty_four_zero]
      exact h0
    · by_cases hp1 : p = 1
      · rw [hp1, R4C.digit_mul_sixty_four_one]
        exact h1
      · by_cases hp2 : p = 2
        · rw [hp2, R4C.digit_mul_sixty_four_two]
          omega
        · obtain ⟨i, rfl⟩ : ∃ i, p = i + 3 := ⟨p - 3, by omega⟩
          rw [R4C.digit_mul_sixty_four_succ]
          exact hi i

/-- Receipt: 64 * 4 = 256 = 100111₃ is quiet. -/
theorem sixty_four_four_quiet : quiet (64 * 4) := R4C.sixty_four_four_quiet

/-- Receipt: 64 * 12 = 768 = 1001110₃ is quiet. -/
theorem sixty_four_twelve_quiet : quiet (64 * 12) := by
  have h : (64 : Nat) * 12 = 768 := by decide
  rw [h]
  exact R1A.quiet_of_lt (show 768 < 3 ^ 7 by decide) (by decide)

/-- Receipt: 64 * 36 = 2304 = 10011100₃ is quiet. -/
theorem sixty_four_thirty_six_quiet : quiet (64 * 36) := by
  have h : (64 : Nat) * 36 = 2304 := by decide
  rw [h]
  exact R1A.quiet_of_lt (show 2304 < 3 ^ 8 by decide) (by decide)

/-- Receipt: the quiet y < 100 with a quiet multiple 64 * y are exactly 0, 4, 12, 36. -/
theorem sixty_four_small (y : Nat) (hy : y < 100) (hq : quiet y) :
    quiet (64 * y) ↔ (y = 0 ∨ y = 4 ∨ y = 12 ∨ y = 36) := by
  have h1 : ∀ p, p < 5 → d p y ≠ 2 := fun p _ => hq p
  have h2 := R4C.sixty_four_instances y hy h1
  have hlt : 64 * y < 3 ^ 8 := by
    have hmul : 64 * y ≤ 64 * 99 := Nat.mul_le_mul_left _ (by omega)
    have h99 : (64 : Nat) * 99 < 3 ^ 8 := by decide
    omega
  constructor
  · intro h
    exact h2.mp (fun p _ => h p)
  · intro h
    exact R1A.quiet_of_lt hlt (fun p hp => h2.mpr h p hp)

/-- Shifting y by k columns shifts 64 * y by k columns. -/
theorem quiet_mul_three_pow (x k : Nat) (hx : quiet x) : quiet (x * 3 ^ k) := by
  intro p
  rw [digit_mul_pow]
  by_cases h : p < k
  · rw [if_pos h]; decide
  · rw [if_neg h]; exact hx (p - k)

/-- The infinite family of live y at distance 3: 64 * 4 * 3 ^ k = 100111₃ · 3 ^ k is quiet. -/
theorem sixty_four_family_four (k : Nat) : quiet (64 * (4 * 3 ^ k)) := by
  have h : (64 : Nat) * (4 * 3 ^ k) = 256 * 3 ^ k := by
    rw [← Nat.mul_assoc]
  rw [h]
  have hq : quiet (256 : Nat) := by
    have h2 : (4 : Nat) ^ 4 = 256 := by decide
    rw [← h2]
    exact R1B.quiet_four_four
  exact quiet_mul_three_pow 256 k hq

/-- The infinite family 64 * 12 * 3 ^ k = 1001110₃ · 3 ^ k. -/
theorem sixty_four_family_twelve (k : Nat) : quiet (64 * (12 * 3 ^ k)) := by
  have h : (64 : Nat) * (12 * 3 ^ k) = 768 * 3 ^ k := by
    rw [← Nat.mul_assoc]
  rw [h]
  exact quiet_mul_three_pow 768 k sixty_four_twelve_quiet

/-- The infinite family 64 * 36 * 3 ^ k = 10011100₃ · 3 ^ k. -/
theorem sixty_four_family_thirty_six (k : Nat) : quiet (64 * (36 * 3 ^ k)) := by
  have h : (64 : Nat) * (36 * 3 ^ k) = 2304 * 3 ^ k := by
    rw [← Nat.mul_assoc]
  rw [h]
  exact quiet_mul_three_pow 2304 k sixty_four_thirty_six_quiet

/-! ### 4. The cube law -/

/-- Column 0 of 1 + 3 ^ t · z. -/
theorem quiet_one_add_three (u : Nat) : quiet (1 + 3 * u) ↔ quiet u := by
  have hd0 : d 0 (1 + 3 * u) = d 0 1 := digit_eq_of_mod (k := 1) (p := 0) (by decide)
    (by show (1 + 3 * u) % 3 = 1 % 3; rw [Nat.add_mul_mod_self_left])
  have hd : ∀ p, d (p + 1) (1 + 3 * u) = d p u := by
    intro p
    have h := digit_div_pow (1 + 3 * u) 1 p
    rw [Nat.pow_one, Nat.add_mul_div_left _ _ (by decide : 0 < 3),
      Nat.div_eq_of_lt (by decide : (1 : Nat) < 3), Nat.zero_add] at h
    exact h.symm
  constructor
  · intro h p
    have h1 := h (p + 1)
    rw [hd p] at h1
    exact h1
  · intro h p
    cases p with
    | zero => rw [hd0]; decide
    | succ p =>
      rw [hd]
      exact h p

/-- Column 0 of 1 + 9 · Y is 1, column 1 is 0 and column p + 2 is column p of Y. -/
theorem quiet_one_add_nine (Y : Nat) : quiet (1 + 9 * Y) ↔ quiet Y := by
  have h9 : 9 * Y = 3 * (3 * Y) := by
    rw [← Nat.mul_assoc]
  have hdiv : (1 + 9 * Y) / 9 = Y := by
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 9), Nat.div_eq_of_lt (by decide : (1 : Nat) < 9),
      Nat.zero_add]
  have hd0 : d 0 (1 + 9 * Y) = d 0 1 := by
    rw [R1B.digit_zero, R1B.digit_zero, h9, Nat.add_mul_mod_self_left]
  have hd1 : d 1 (1 + 9 * Y) = 0 := by
    have hdiv : (1 + 9 * Y) / 3 = 3 * Y := by
      rw [h9, Nat.add_mul_div_left _ _ (by decide : 0 < 3),
        Nat.div_eq_of_lt (by decide : (1 : Nat) < 3), Nat.zero_add]
    have h : d 1 (1 + 9 * Y) = d 0 ((1 + 9 * Y) / 3 ^ 1) := (digit_div_pow (1 + 9 * Y) 1 0).symm
    rw [Nat.pow_one, hdiv] at h
    rw [h]
    exact digit_three_mul_zero Y
  have hd : ∀ p, d (p + 2) (1 + 9 * Y) = d p Y := by
    intro p
    have h := digit_div_pow (1 + 9 * Y) 2 p
    rw [show (3 : Nat) ^ 2 = 9 from rfl, hdiv] at h
    exact h.symm
  constructor
  · intro h p
    have h1 := h (p + 2)
    rw [hd p] at h1
    exact h1
  · intro h p
    by_cases hp : p = 0
    · rw [hp, hd0]; decide
    · by_cases hp1 : p = 1
      · rw [hp1, hd1]; decide
      · obtain ⟨p', hp'⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
        rw [hp', hd]
        exact h p'

/-- THE CUBE OF 1 + 3 u: (1 + 3 u) ^ 3 = 1 + 9 * (u * (1 + 3 u + u * (3 u))). -/
theorem cube_one (u : Nat) : (1 + 3 * u) ^ 3 = 1 + 9 * (u * (1 + 3 * u + u * (3 * u))) := by
  rw [pow_three, cube_fact, three_unit (3 * u) u rfl,
    Nat.mul_assoc 3 u (3 * (1 + 3 * u + u * (3 * u))),
    Nat.mul_left_comm u 3 (1 + 3 * u + u * (3 * u)),
    ← Nat.mul_assoc 3 3 (u * (1 + 3 * u + u * (3 * u)))]

/-- CUBE LAW FOR y ≡ 1 [3].  The cube of 1 + 3 u is quiet exactly when u * (1 + 3 u + u * (3 u))
(that is u + 3 u ^ 2 + 3 u ^ 3) is quiet. -/
theorem cube_quiet_of_one (u : Nat) :
    quiet ((1 + 3 * u) ^ 3) ↔ quiet (u * (1 + 3 * u + u * (3 * u))) := by
  rw [cube_one, quiet_one_add_nine]

/-- 3 * v cubed, as a number: 27 times v * (v * v). -/
theorem three_mul_cube (v : Nat) : (3 * v) ^ 3 = 3 * (3 * (3 * (v * (v * v)))) := by
  rw [pow_three]
  nring

/-- CUBE LAW FOR y ≡ 0 [3].  The cube of 3 v is 27 times the cube of v, so it is quiet exactly
when the cube of v is quiet. -/
theorem cube_quiet_of_zero (v : Nat) : quiet ((3 * v) ^ 3) ↔ quiet (v ^ 3) := by
  rw [three_mul_cube, pow_three v, Nat.mul_assoc v v v]
  exact ((quiet_three_mul (3 * (3 * (v * (v * v))))).trans (quiet_three_mul (3 * (v * (v * v))))).trans
    (quiet_three_mul (v * (v * v)))

/-- CONGRUENCE, FIRST LEVEL.  For u ≡ 1 [9] the number u * (1 + 3 u + u * (3 u)) is ≡ 7 [9]. -/
theorem cube_res_one (u : Nat) (h : u % 9 = 1) : u * (1 + 3 * u + u * (3 * u)) % 9 = 7 := by
  simp [Nat.add_mod, Nat.mul_mod, h]

/-- CONGRUENCE, SECOND LEVEL.  For u ≡ 13 [81] the number u * (1 + 3 u + u * (3 u)) is ≡ 64 [81]. -/
theorem cube_res_thirteen (u : Nat) (h : u % 81 = 13) : u * (1 + 3 * u + u * (3 * u)) % 81 = 64 := by
  simp [Nat.add_mod, Nat.mul_mod, h]

/-- FORCED DIGIT, FIRST LEVEL.  If u and u * (1 + 3 u + u * (3 u)) are quiet and d 0 u = 1, then
d 1 u = 1: for u ≡ 1 [9] the number is ≡ 7 [9] and its column 1 is 2. -/
theorem cube_force_u (u : Nat) (hu : quiet u) (h1 : d 0 u = 1)
    (hY : quiet (u * (1 + 3 * u + u * (3 * u)))) : d 1 u = 1 := by
  have hb : d 1 u = 0 ∨ d 1 u = 1 := by
    have hne := hu 1
    have hlt := R1B.digit_lt 1 u
    omega
  rcases hb with hb | hb
  · exfalso
    have hm := R1B.mod_split u 1
    have hz := R1B.digit_zero u
    rw [h1] at hz
    have hm' : u % 9 = 3 * d 1 u + u % 3 := hm
    rw [hb] at hm'
    have hu9 : u % 9 = 1 := by omega
    have hY9 := cube_res_one u hu9
    have hs : u * (1 + 3 * u + u * (3 * u)) % 9 = 3 * d 1 (u * (1 + 3 * u + u * (3 * u)))
        + u * (1 + 3 * u + u * (3 * u)) % 3 := R1B.mod_split _ 1
    rw [hY9] at hs
    have hm3 : u * (1 + 3 * u + u * (3 * u)) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hd1 : d 1 (u * (1 + 3 * u + u * (3 * u))) = 2 := by omega
    exact hY 1 hd1
  · exact hb

/-- FORCED DIGIT, SECOND LEVEL.  If u and u * (1 + 3 u + u * (3 u)) are quiet and the digits of u
start with 1, 1, 1, then the fourth digit is 1: for u ≡ 13 [81] the number is ≡ 64 [81] and its
column 3 is 2. -/
theorem cube_force_u' (u : Nat) (hu : quiet u) (h1 : d 0 u = 1) (h2 : d 1 u = 1) (h3 : d 2 u = 1)
    (hY : quiet (u * (1 + 3 * u + u * (3 * u)))) : d 3 u = 1 := by
  have hb : d 3 u = 0 ∨ d 3 u = 1 := by
    have hne := hu 3
    have hlt := R1B.digit_lt 3 u
    omega
  rcases hb with hb | hb
  · exfalso
    have hm9 := R1B.mod_split u 1
    have hm27 := R1B.mod_split u 2
    have hm81 := R1B.mod_split u 3
    have hz := R1B.digit_zero u
    rw [h1] at hz
    have hm9' : u % 9 = 3 * d 1 u + u % 3 := hm9
    rw [h2] at hm9'
    have hm27' : u % 27 = 9 * d 2 u + u % 9 := hm27
    rw [h3] at hm27'
    rw [hm9'] at hm27'
    have hm81' : u % 81 = 27 * d 3 u + u % 27 := hm81
    rw [hb, hm27'] at hm81'
    have hu81 : u % 81 = 13 := by omega
    have hY81 := cube_res_thirteen u hu81
    have hs : u * (1 + 3 * u + u * (3 * u)) % 81 = 27 * d 3 (u * (1 + 3 * u + u * (3 * u)))
        + u * (1 + 3 * u + u * (3 * u)) % 27 := R1B.mod_split _ 3
    rw [hY81] at hs
    have hm27 : u * (1 + 3 * u + u * (3 * u)) % 27 < 27 := Nat.mod_lt _ (by decide)
    have hd3 : d 3 (u * (1 + 3 * u + u * (3 * u))) = 2 := by omega
    exact hY 3 hd3
  · exact hb

/-- FORCED DIGITS OF A QUIET y WITH A QUIET CUBE.  If y and y ^ 3 are quiet, d 0 y = 1 and
d 1 y = 1, then d 2 y = 1; and if moreover d 3 y = 1 then d 4 y = 1. -/
theorem cube_force (y : Nat) (hy : quiet y) (h3 : quiet (y ^ 3)) (h0 : d 0 y = 1) (h1 : d 1 y = 1) :
    d 2 y = 1 := by
  have hy3 : y % 3 = 1 := by
    rw [← R1B.digit_zero]
    exact h0
  have hd : y = 1 + 3 * ((y - 1) / 3) := by
    have h := Nat.div_add_mod y 3
    rw [hy3] at h
    have hq : (y - 1) / 3 = y / 3 := by omega
    omega
  have hy' : quiet (1 + 3 * ((y - 1) / 3)) := by
    rw [← hd]
    exact hy
  have hu : quiet ((y - 1) / 3) := (quiet_one_add_three _).mp hy'
  have hq : (y - 1) / 3 = y / 3 := by omega
  rw [hq] at hu
  have hu0 : d 0 (y / 3) = 1 := by
    have h : d 0 (y / 3) = d 1 y := digit_div_pow y 1 0
    omega
  have hy3' : quiet ((1 + 3 * (y / 3)) ^ 3) := by
    rw [← hq, ← hd]
    exact h3
  have hY : quiet ((y / 3) * (1 + 3 * (y / 3) + (y / 3) * (3 * (y / 3)))) :=
    (cube_quiet_of_one (y / 3)).mp hy3'
  have hu1 := cube_force_u (y / 3) hu hu0 hY
  have he : d 1 (y / 3) = d 2 y := digit_div_pow y 1 1
  rw [hu1] at he
  omega

theorem cube_force' (y : Nat) (hy : quiet y) (h3 : quiet (y ^ 3)) (h0 : d 0 y = 1) (h1 : d 1 y = 1)
    (h3d : d 3 y = 1) : d 4 y = 1 := by
  have hy3 : y % 3 = 1 := by
    rw [← R1B.digit_zero]
    exact h0
  have hd : y = 1 + 3 * ((y - 1) / 3) := by
    have h := Nat.div_add_mod y 3
    rw [hy3] at h
    have hq : (y - 1) / 3 = y / 3 := by omega
    omega
  have hy' : quiet (1 + 3 * ((y - 1) / 3)) := by
    rw [← hd]
    exact hy
  have hu : quiet ((y - 1) / 3) := (quiet_one_add_three _).mp hy'
  have hq : (y - 1) / 3 = y / 3 := by omega
  rw [hq] at hu
  have hy3' : quiet ((1 + 3 * (y / 3)) ^ 3) := by
    rw [← hq, ← hd]
    exact h3
  have hY : quiet ((y / 3) * (1 + 3 * (y / 3) + (y / 3) * (3 * (y / 3)))) :=
    (cube_quiet_of_one (y / 3)).mp hy3'
  have hu0 : d 0 (y / 3) = 1 := by
    have h : d 0 (y / 3) = d 1 y := digit_div_pow y 1 0
    omega
  have h2y : d 2 y = 1 := cube_force y hy h3 h0 h1
  have hu1 : d 1 (y / 3) = 1 := by
    have h : d 1 (y / 3) = d 2 y := digit_div_pow y 1 1
    omega
  have hu2 : d 2 (y / 3) = 1 := by
    have h : d 2 (y / 3) = d 3 y := digit_div_pow y 1 2
    omega
  have hu3 := cube_force_u' (y / 3) hu hu0 hu1 hu2 hY
  have he : d 3 (y / 3) = d 4 y := digit_div_pow y 1 3
  rw [hu3] at he
  omega

/-- The quiet residues below 243 whose cubes are quiet. -/
def cube_list : List Nat := [0, 1, 3, 9, 10, 13, 27, 28, 30, 39, 81, 82, 84, 90, 117, 121]

/-- Kernel receipt for the cube law below 243 (digits below column 6, cube below column 15). -/
theorem cube_residues_kernel : ∀ y, y < 243 → (∀ p, p < 6 → d p y ≠ 2) →
    ((∀ p, p < 15 → d p (y ^ 3) ≠ 2) ↔ y ∈ cube_list) := by decide

/-- Receipt: the quiet y < 243 with a quiet cube are exactly the 16 numbers of `cube_list`. -/
theorem cube_small (y : Nat) (hy : y < 243) (hq : quiet y) : quiet (y ^ 3) ↔ y ∈ cube_list := by
  have h1 : ∀ p, p < 6 → d p y ≠ 2 := fun p _ => hq p
  have h2 := cube_residues_kernel y hy h1
  constructor
  · intro h
    exact h2.mp (fun p _ => h p)
  · intro h
    have hlt : y ^ 3 < 3 ^ 15 := by
      have hp : y ^ 3 ≤ 242 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h242 : (242 : Nat) ^ 3 < 3 ^ 15 := by decide
      omega
    exact R1A.quiet_of_lt hlt (fun p hp => h2.mpr h p hp)

/-- NO SHADOW PAIR AT RATIO 3 FOR K ≡ 1 [9].  For every t the powers 4 ^ (1 + 9 t) and
4 ^ (3 (1 + 9 t)) = (4 ^ (1 + 9 t)) ^ 3 are not both quiet: 4 ^ (1 + 9 t) ≡ 4 [27] has the digits
1, 1, 0, and the cube law forces the digit 1 in column 2. -/
theorem cube_shadow_nine (t : Nat) : ¬ (quiet (4 ^ (1 + 9 * t)) ∧ quiet (4 ^ (3 * (1 + 9 * t)))) := by
  rintro ⟨hq, hq3⟩
  have hmod : 4 ^ (1 + 9 * t) % 27 = 4 % 27 := R5B.four_pow_mod_period_mul 1 2 t
  have hd0 : d 0 (4 ^ (1 + 9 * t)) = d 0 4 := digit_eq_of_mod (k := 3) (p := 0) (by decide) hmod
  have hd1 : d 1 (4 ^ (1 + 9 * t)) = d 1 4 := digit_eq_of_mod (k := 3) (p := 1) (by decide) hmod
  have hd2 : d 2 (4 ^ (1 + 9 * t)) = d 2 4 := digit_eq_of_mod (k := 3) (p := 2) (by decide) hmod
  have he : (4 ^ (1 + 9 * t)) ^ 3 = 4 ^ (3 * (1 + 9 * t)) := by
    rw [pow_three, ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  rw [← he] at hq3
  have h2 := cube_force (4 ^ (1 + 9 * t)) hq hq3 (by rw [hd0]; decide) (by rw [hd1]; decide)
  have hz : d 2 4 = 0 := by decide
  rw [hd2, hz] at h2
  omega

/-! ### Audit: axioms of every theorem in this file -/
#print axioms digit_div_pow
#print axioms div_succ_pow
#print axioms digit_mul_pow
#print axioms digit_three_mul_succ
#print axioms digit_three_mul_zero
#print axioms quiet_three_mul
#print axioms lt_three_pow_succ_of_digits
#print axioms wval_wsum
#print axioms wsum_append
#print axioms wsum_singleton
#print axioms wtail_zero
#print axioms wtail_step
#print axioms wdecomp
#print axioms digit_law
#print axioms wcol_le_sum
#print axioms wcar_bound
#print axioms dlow_length
#print axioms wsum_dlow
#print axioms dlow_val
#print axioms digit_mul_pow4
#print axioms carry_bound_pow4
#print axioms dlow_two
#print axioms dlow_six
#print axioms carry_two
#print axioms carry_six
#print axioms dead_of_half
#print axioms lower_half_of_quiet
#print axioms two_rep
#print axioms rep_pos
#print axioms half_of_top_run
#print axioms dead_distance
#print axioms no_shadow_pair
#print axioms dead_two
#print axioms dead_six
#print axioms dead_ten
#print axioms dead_thirteen
#print axioms dead_seventeen
#print axioms dead_twentyone
#print axioms dead_list
#print axioms top_run_sixteen
#print axioms top_run_4096
#print axioms dead_two_inst
#print axioms dead_six_inst
#print axioms no_pair_six
#print axioms no_pair_ten
#print axioms sixty_four_start
#print axioms quiet_sixty_four_iff
#print axioms sixty_four_four_quiet
#print axioms sixty_four_twelve_quiet
#print axioms sixty_four_thirty_six_quiet
#print axioms sixty_four_small
#print axioms quiet_mul_three_pow
#print axioms sixty_four_family_four
#print axioms sixty_four_family_twelve
#print axioms sixty_four_family_thirty_six
#print axioms quiet_one_add_three
#print axioms quiet_one_add_nine
#print axioms cube_one
#print axioms cube_quiet_of_one
#print axioms three_mul_cube
#print axioms cube_quiet_of_zero
#print axioms cube_res_one
#print axioms cube_res_thirteen
#print axioms cube_force_u
#print axioms cube_force_u'
#print axioms cube_force
#print axioms cube_force'
#print axioms cube_residues_kernel
#print axioms cube_small
#print axioms cube_shadow_nine

end R6B
