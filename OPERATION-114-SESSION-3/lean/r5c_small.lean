/-
r5c_small.lean — SELECTOR ROUND r5c — SMALL INTEGERS DEEP IN THE QUIET TREE: EXISTENCE FROM THE SURVIVOR
COUNT, THE LOW-DIGIT LAWS IN KILL-COLUMN FORM, THE SHIFT LAW OF THE KILL COLUMN, THE ALL-ONES FAMILY AND
THE SECOND LOW-DIGIT LAW (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r3a_descent`, `r4a_kill`, `r4b_phi`).
No placeholders, no new axioms, no kernel-bypass tactics, no options. Kernel evaluation (`decide`)
only on closed numerals.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed ternary digit.
`R4A.killColumn K` : the least column of 4 ^ K carrying the digit 2 (`none` when 4 ^ K is quiet).
`surv (n + 1)` : level n + 1 of the survivor tree, the 2 ^ n classes below 3 ^ n whose power of 4
has no digit 2 in the columns 0..n (`surv_mem`, `surv_length`, `surv_nodup`).
`e s` : the stabilised unit (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1) of spine.lean.

Contents.
  0. Arithmetic helpers: `mul_mod_three_ne_zero`, `dvd_three_of_mul` (Euclid's lemma for 3),
     `dvd_cancel_three`, `dvd_three_pow_of_mul` (for powers of 3), `digits_all_one`
     (3 ^ n | 2 y + 1 forces the n low digits of y to be 1), `eq_of_digits_below`,
     `pow3_mod_nine`, `pow3_add_two`, `three_pow_lt_succ`, `two_pow_ge_sixteen`.
  1. Existence from the survivor count (no bounded window can settle the gate):
     `surv_five`, `small_deep_exist`, `deep_count`.
  2. The low-digit laws in kill-column form: `digit_pow4_zero_ne_two`, `kill_ge_of_mod`,
     `kill_ge_of_lowest_one`, `kill_of_lowest_two`.
  3. The shift law of the kill column: `mod_lift`, `digits_shift`, `kill_shift`, `kill_shift_ge`,
     `kill_shift_bound`.
  4. The all-ones family: `ones`, `ones_two_mul`, `ones_lt`, `ones_digits`, `pow4_sq_of_odd`,
     `two_mul_add_one_lift`, `ones_pow_dvd`, `ones_pow_digits`, `ones_pow_digits'`,
     `pow4_ones_mod`, `ones_mod_of_pow4`, `ones_pow_digit`, `digitsOf_ones`, `phi_ones`,
     `ones_surv`, `small_deep_ones`.
  5. The second low-digit law: `e_mod_nine`, `second_digit`, `kill_of_second_digit`,
     `second_digit_surv`.

Research behind the file (exact arithmetic, `../scripts/r5c_research.py` and `r5c_check.py`; every
statement was checked on all K < 3 ^ 13 before it was proved).  A class K < 3 ^ D with kill column
c(K) >= 2.5 D exists at every digit count D >= 3; their number below 3 ^ 16 (9 at the threshold
3 D, against the random-model expectation 10.2) and their record columns (21 at D = 6, 36 at D = 11,
42 at D = 14) show no structure beyond the laws below: the maximum of c(K) - 3 D(K) is 3 (K = 567
and K = 124984), the cut descent explains none of them, and the low-digit law of R3A explains only
their first two columns.

Refuted forms (exact arithmetic; smallest counterexamples):
  * "a class with a large kill column is a lift of a smaller class with the same kill column"
    (cut descent): false at K = 12 (c = 10); its residues 0, 3 modulo 3, 9 are quiet or killed
    in column 3.  The true statement is the shift law `kill_shift`: the kill column is transferred
    only when it lies below the period L.
  * "the low-digit law of R3A explains the depth": false at K = 12 = 110₃ (lowest digit 1 in column
    1 gives c >= 3; the kill column is 10).
  * "the second low digit follows the exponent: K ≡ 3 ^ j (mod 3 ^ (j + 1)) gives digit j + 2 of
    4 ^ K equal to digit j + 1 of K": false at K = 3 (j = 1, digit 2 of K is 0, digit 3 of 4 ^ 3 is
    2).  The true law `second_digit` has the shift by 2 for j >= 1.
  * "the residue (4 ^ K - 1) / 3 of the digit string agrees with K modulo 27 on the classes":
    false at K = 12 ((4 ^ 12 - 1) / 3 = 5592405 ≡ 3, K ≡ 12 modulo 27); it agrees modulo 9.
-/

import spine
import quiet_tree
import r3a_descent
import r4a_kill
import r4b_phi

namespace R5C

/-! ### 0. Arithmetic helpers -/

/-- A product of two numbers below 3, neither of which is 0, is not 0 modulo 3. -/
theorem mul_mod_three_ne_zero (x y : Nat) (hx : x < 3) (hy : y < 3) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    (x * y) % 3 ≠ 0 := by
  rcases (show x = 1 ∨ x = 2 from by omega) with rfl | rfl <;>
    rcases (show y = 1 ∨ y = 2 from by omega) with rfl | rfl <;>
    decide

/-- EUCLID'S LEMMA FOR 3.  If 3 divides a product and does not divide its second factor, it divides
the first one. -/
theorem dvd_three_of_mul (a b : Nat) (h : 3 ∣ a * b) (hb : ¬ 3 ∣ b) : 3 ∣ a := by
  refine Classical.byContradiction fun ha => ?_
  have h1 : a % 3 ≠ 0 := fun h0 => ha ⟨a / 3, by omega⟩
  have h2 : b % 3 ≠ 0 := fun h0 => hb ⟨b / 3, by omega⟩
  have h3 : (a * b) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at h3
  exact mul_mod_three_ne_zero (a % 3) (b % 3) (by omega) (by omega) h1 h2 h3

/-- Cancelling a factor 3 in a divisibility. -/
theorem dvd_cancel_three (n a : Nat) (h : 3 ^ (n + 1) ∣ 3 * a) : 3 ^ n ∣ a := by
  obtain ⟨w, hw⟩ := h
  have hpow : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
  rw [hpow] at hw
  refine ⟨w, ?_⟩
  have h3 : 3 * a = 3 * (3 ^ n * w) := calc
    3 * a = 3 ^ n * 3 * w := hw
    _ = 3 * (3 ^ n * w) := by nring
  omega

/-- EUCLID'S LEMMA FOR POWERS OF 3.  If 3 ^ n divides a product and 3 does not divide its second
factor, then 3 ^ n divides the first one (induction on n). -/
theorem dvd_three_pow_of_mul : ∀ (n a b : Nat), 3 ^ n ∣ a * b → ¬ 3 ∣ b → 3 ^ n ∣ a := by
  intro n
  induction n with
  | zero =>
      intro a b _ _
      rw [Nat.pow_zero]
      exact Nat.one_dvd a
  | succ n ih =>
      intro a b h hb
      have hd3 : 3 ∣ 3 ^ (n + 1) := ⟨3 ^ n, by rw [Nat.pow_succ]; nring⟩
      have h3 : 3 ∣ a * b := Nat.dvd_trans hd3 h
      have ha : 3 ∣ a := dvd_three_of_mul a b h3 hb
      have ha' : a = 3 * (a / 3) := by
        have h0 : a % 3 = 0 := Nat.mod_eq_zero_of_dvd ha
        omega
      have hprod : 3 ^ (n + 1) ∣ 3 * ((a / 3) * b) := by
        rw [← Nat.mul_assoc, ← ha']
        exact h
      obtain ⟨w, hw⟩ := ih (a / 3) b (dvd_cancel_three n ((a / 3) * b) hprod) hb
      refine ⟨w, ?_⟩
      calc a = 3 * (a / 3) := ha'
        _ = 3 * (3 ^ n * w) := by rw [hw]
        _ = 3 ^ (n + 1) * w := by rw [Nat.pow_succ]; nring

/-- ALL ONES.  If 3 ^ n divides 2 * y + 1, the n low ternary digits of y are all 1 (induction on n:
3 | 2y + 1 gives y % 3 = 1, and y = 3 * (y / 3) + 1 turns 3 ^ (n + 1) | 2y + 1 into
3 ^ n | 2 * (y / 3) + 1). -/
theorem digits_all_one : ∀ (n y : Nat), 3 ^ n ∣ 2 * y + 1 → ∀ i, i < n → d i y = 1 := by
  intro n
  induction n with
  | zero => intro y _ i hi; omega
  | succ n ih =>
      intro y h i hi
      have hd3 : 3 ∣ 3 ^ (n + 1) := ⟨3 ^ n, by rw [Nat.pow_succ]; nring⟩
      have h3 : (2 * y + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd3 h)
      have hy : y % 3 = 1 := by omega
      cases i with
      | zero => rw [R1B.digit_zero, hy]
      | succ j =>
          have hsplit : 2 * y + 1 = 3 * (2 * (y / 3) + 1) := by omega
          rw [hsplit] at h
          rw [← R4B.digit_shift_down]
          exact ih (y / 3) (dvd_cancel_three n (2 * (y / 3) + 1) h) j (by omega)

/-- Numbers below 3 ^ n with the same digits in the columns 0..n - 1 are equal (induction on n). -/
theorem eq_of_digits_below : ∀ (n x y : Nat), x < 3 ^ n → y < 3 ^ n →
    (∀ q, q < n → d q x = d q y) → x = y := by
  intro n
  induction n with
  | zero =>
      intro x y hx hy _
      rw [Nat.pow_zero] at hx hy
      omega
  | succ n ih =>
      intro x y hx hy h
      have hpow : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
      rw [hpow] at hx hy
      have h0 : x % 3 = y % 3 := by
        rw [← R1B.digit_zero, ← R1B.digit_zero]
        exact h 0 (by omega)
      have hlow : ∀ q, q < n → d q (x / 3) = d q (y / 3) := by
        intro q hq
        rw [R4B.digit_shift_down x q, R4B.digit_shift_down y q]
        exact h (q + 1) (by omega)
      have hdiv := ih (x / 3) (y / 3) (by omega) (by omega) hlow
      omega

/-- 3 ^ k is 0 modulo 9 for k >= 2. -/
theorem pow3_mod_nine (k : Nat) (hk : 2 ≤ k) : 3 ^ k % 9 = 0 := by
  have h9 : (9 : Nat) = 3 ^ 2 := by decide
  rw [h9]
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 hk)

/-- 3 ^ (j + 2) = 3 ^ j · 3 · 3. -/
theorem pow3_add_two (j : Nat) : 3 ^ (j + 2) = 3 ^ j * 3 * 3 := by
  have h1 : 3 ^ (j + 2) = 3 ^ (j + 1) * 3 := Nat.pow_succ 3 (j + 1)
  have h2 : 3 ^ (j + 1) = 3 ^ j * 3 := Nat.pow_succ 3 j
  rw [h1, h2]

/-- The powers of 3 grow strictly: 3 ^ j < 3 ^ (j + 1). -/
theorem three_pow_lt_succ (j : Nat) : 3 ^ j < 3 ^ (j + 1) := by
  rw [Nat.pow_succ]
  have hpos := three_pow_pos j
  omega

/-- 16 <= 2 ^ n for n >= 4. -/
theorem two_pow_ge_sixteen : ∀ n : Nat, 4 ≤ n → 16 ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
      intro h
      by_cases h4 : 4 ≤ n
      · have h1 := ih h4
        have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
        omega
      · have hn3 : n = 3 := by omega
        subst hn3
        decide

/-! ### 1. Existence from the survivor count -/

/-- NO BOUNDED WINDOW (SURVIVOR COUNT).  For n >= 4 some class of level n + 1 is at least 5: the level
has 2 ^ n >= 16 pairwise distinct members below 3 ^ n (`surv_nodup`, `surv_length`), and at most five
numbers are below 5 (`R1C.length_le_of_subset` against `List.range 5`). -/
theorem surv_five (n : Nat) (hn : 4 ≤ n) : ∃ K, K ∈ surv (n + 1) ∧ 5 ≤ K := by
  refine Classical.byContradiction fun hc => ?_
  have hall : ∀ x ∈ surv (n + 1), x < 5 := by
    intro x hx
    by_cases h5 : 5 ≤ x
    · exact (hc ⟨x, hx, h5⟩).elim
    · omega
  have hsub : ∀ x ∈ surv (n + 1), x ∈ List.range 5 := fun x hx => List.mem_range.mpr (hall x hx)
  have hle := R1C.length_le_of_subset (surv (n + 1)) (surv_nodup n) (List.range 5) hsub
  have hlen : (List.range 5).length = 5 := by decide
  rw [hlen, surv_length n] at hle
  have h2 := two_pow_ge_sixteen n hn
  omega

/-- SMALL INTEGERS DEEP IN THE TREE EXIST AT EVERY DEPTH.  For every n >= 4 there is an exponent
K >= 5 below 3 ^ n whose power of 4 has no digit 2 in the columns 0..n - 1: K is a class of level
n + 1.  No window of columns bounded independently of K can settle the gate. -/
theorem small_deep_exist : ∀ n : Nat, 4 ≤ n →
    ∃ K, 5 ≤ K ∧ K < 3 ^ n ∧ ∀ p < n, d p (4 ^ K) ≠ 2 := by
  intro n hn
  obtain ⟨K, hK, h5⟩ := surv_five n hn
  obtain ⟨hlt, hq⟩ := (surv_mem n K).mp hK
  exact ⟨K, h5, hlt, fun p hp => hq p (by omega)⟩

/-- THE COUNT BEHIND `surv_five`.  At least 2 ^ n - 5 of the 2 ^ n classes of level n + 1 are at
least 5 (the classes below 5 are pairwise distinct and at most five). -/
theorem deep_count (n : Nat) :
    2 ^ n ≤ ((surv (n + 1)).filter (fun K => decide (5 ≤ K))).length + 5 := by
  have hnd := surv_nodup n
  have h1 : ((surv (n + 1)).filter (fun x => decide (x < 5))).Nodup := nodup_filter _ _ hnd
  have h1sub : ∀ x ∈ (surv (n + 1)).filter (fun x => decide (x < 5)), x ∈ List.range 5 := by
    intro x hx
    have hb : decide (x < 5) = true := (List.mem_filter.mp hx).2
    exact List.mem_range.mpr ((decide_eq_true_iff).mp hb)
  have h1le : ((surv (n + 1)).filter (fun x => decide (x < 5))).length ≤ 5 := by
    have h := R1C.length_le_of_subset _ h1 (List.range 5) h1sub
    have hlen : (List.range 5).length = 5 := by decide
    rw [hlen] at h
    exact h
  have hsub : ∀ x ∈ surv (n + 1), x ∈ ((surv (n + 1)).filter (fun x => decide (x < 5))) ++
      ((surv (n + 1)).filter (fun K => decide (5 ≤ K))) := by
    intro x hx
    by_cases h5 : x < 5
    · refine List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hx, ?_⟩))
      show decide (x < 5) = true
      rw [decide_eq_true_iff]
      exact h5
    · refine List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨hx, ?_⟩))
      show decide (5 ≤ x) = true
      rw [decide_eq_true_iff]
      omega
  have hle := R1C.length_le_of_subset (surv (n + 1)) hnd _ hsub
  rw [List.length_append, surv_length n] at hle
  omega

/-! ### 2. The low-digit laws in kill-column form -/

/-- The digits of 4 ^ 0 = 1 are 1, 0, 0, ... and are never 2. -/
theorem digit_pow4_zero_ne_two (q : Nat) : d q (4 ^ 0) ≠ 2 := by
  rw [Nat.pow_zero]
  by_cases hq0 : q = 0
  · subst hq0
    rw [R1B.digit_zero]
    decide
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [R1A.digit_zero_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 3)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ q' + 1 by omega)))]
    decide

/-- TRAILING ZEROS OF THE EXPONENT.  If 3 ^ j divides K, the columns 0..j - 1 of 4 ^ K are those of
4 ^ 0 = 1, so the kill column of K (when it exists) is at least j. -/
theorem kill_ge_of_mod (K j c : Nat) (h : K % 3 ^ j = 0) (hc : R4A.killColumn K = some c) : j ≤ c := by
  obtain ⟨_, hd, _⟩ := R4A.killColumn_some K c hc
  refine Classical.byContradiction fun hcon => ?_
  have hq : d c (4 ^ K) = d c (4 ^ 0) := by rw [R4A.digits_below_mod' j K c (by omega), h]
  rw [hq] at hd
  exact digit_pow4_zero_ne_two c hd

/-- LOWEST NONZERO DIGIT 1.  If the lowest nonzero ternary digit of K is a 1 in column j
(K ≡ 3 ^ j modulo 3 ^ (j + 1)), column j + 1 of 4 ^ K carries the digit 1 (`low_digit_lift`), so
the kill column of K (when it exists) is at least j + 2. -/
theorem kill_ge_of_lowest_one (K j c : Nat) (h : K % 3 ^ (j + 1) = 3 ^ j)
    (hc : R4A.killColumn K = some c) : j + 2 ≤ c := by
  have h1 : d (j + 1) (4 ^ K) = 1 := low_digit_lift K j 1 (Or.inl rfl) (by rw [Nat.one_mul]; exact h)
  have hmod : K % 3 ^ j = 0 := by
    have hK : K = 3 ^ j + 3 ^ (j + 1) * (K / 3 ^ (j + 1)) := by
      have hmd := Nat.mod_add_div K (3 ^ (j + 1))
      rw [h] at hmd
      exact hmd.symm
    rw [hK]
    have hsplit : 3 ^ j + 3 ^ (j + 1) * (K / 3 ^ (j + 1)) = 3 ^ j * (1 + 3 * (K / 3 ^ (j + 1))) := by
      rw [Nat.pow_succ]; nring
    exact Nat.mod_eq_zero_of_dvd (by rw [hsplit]; exact Nat.dvd_mul_right _ _)
  have hge := kill_ge_of_mod K j c hmod hc
  obtain ⟨_, hd, _⟩ := R4A.killColumn_some K c hc
  refine Classical.byContradiction fun hcon => ?_
  -- j <= c < j + 2: the kill column is j or j + 1; column j is a column of 4 ^ 0 (no 2 there) and
  -- column j + 1 carries the digit 1
  rcases (show c = j ∨ c = j + 1 from by omega) with hcj | hcj
  · rw [hcj, R4A.digits_below_mod' j K j (Nat.le_refl j), hmod] at hd
    exact digit_pow4_zero_ne_two j hd
  · rw [hcj, h1] at hd
    exact (by decide : (1 : Nat) ≠ 2) hd

/-- THE LOW-DIGIT LAW IN KILL-COLUMN FORM.  If the lowest nonzero ternary digit of K is a 2 in column j
(K ≡ 2 · 3 ^ j modulo 3 ^ (j + 1)), the kill column of K is exactly j + 1: column j + 1 carries the
digit 2 (`low_digit_lift`) and the columns below j + 1 are those of 4 ^ 0 = 1. -/
theorem kill_of_lowest_two (K j : Nat) (h : K % 3 ^ (j + 1) = 2 * 3 ^ j) :
    R4A.killColumn K = some (j + 1) := by
  have hd : d (j + 1) (4 ^ K) = 2 := low_digit_lift K j 2 (Or.inr rfl) h
  have hmod : K % 3 ^ j = 0 := by
    have hK : K = 2 * 3 ^ j + 3 ^ (j + 1) * (K / 3 ^ (j + 1)) := by
      have hmd := Nat.mod_add_div K (3 ^ (j + 1))
      rw [h] at hmd
      exact hmd.symm
    rw [hK]
    have hsplit : 2 * 3 ^ j + 3 ^ (j + 1) * (K / 3 ^ (j + 1)) = 3 ^ j * (2 + 3 * (K / 3 ^ (j + 1))) := by
      rw [Nat.pow_succ]; nring
    exact Nat.mod_eq_zero_of_dvd (by rw [hsplit]; exact Nat.dvd_mul_right _ _)
  have hlow : ∀ q, q < j + 1 → d q (4 ^ K) ≠ 2 := by
    intro q hq
    rw [R4A.digits_below_mod' j K q (by omega), hmod, Nat.pow_zero]
    exact digit_pow4_zero_ne_two q
  have hKge : 2 * 3 ^ j ≤ K := by
    rw [← h]
    exact Nat.mod_le K (3 ^ (j + 1))
  have hwin : j + 1 < 2 * K := by
    by_cases hj : j = 0
    · subst hj
      rw [Nat.pow_zero] at hKge
      omega
    · have hge := R2A.three_pow_ge j (by omega)
      omega
  show R4A.firstTwoFrom 0 (2 * K) K = some (j + 1)
  exact R4A.firstTwoFrom_eq_of_least 0 (2 * K) (j + 1) K (Nat.zero_le _) hwin hd
    (fun q _ hq => hlow q hq)

/-! ### 3. The shift law of the kill column -/

/-- The residue of a lift r + 3 ^ L · t modulo its period 3 ^ L is r. -/
theorem mod_lift (r t L : Nat) (hr : r < 3 ^ L) : (r + 3 ^ L * t) % 3 ^ L = r := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- THE SHIFT LAW (digits).  For r < 3 ^ L the digits of 4 ^ (r + 3 ^ L · t) in the columns 0..L are
those of 4 ^ r (`R4A.digits_below_mod'`). -/
theorem digits_shift (r t L q : Nat) (hr : r < 3 ^ L) (hq : q ≤ L) :
    d q (4 ^ (r + 3 ^ L * t)) = d q (4 ^ r) := by
  rw [R4A.digits_below_mod' L (r + 3 ^ L * t) q hq, mod_lift r t L hr]

/-- THE SHIFT LAW (KILL COLUMN).  For r < 3 ^ L and c <= L: the kill column of r + 3 ^ L · t is c
exactly when the kill column of r is c (the two powers agree in the columns 0..L). -/
theorem kill_shift (r t L c : Nat) (hr : r < 3 ^ L) (hc : c ≤ L) :
    R4A.killColumn (r + 3 ^ L * t) = some c ↔ R4A.killColumn r = some c := by
  constructor
  · intro h
    obtain ⟨_, hd, hlow⟩ := R4A.killColumn_some (r + 3 ^ L * t) c h
    have hd' : d c (4 ^ r) = 2 := by rw [← digits_shift r t L c hr hc]; exact hd
    have hwin : c < 2 * r := by
      by_cases hr0 : r = 0
      · subst hr0
        exact absurd hd' (digit_pow4_zero_ne_two c)
      · exact R4A.digit_lt_window r c (by omega) (by rw [hd']; decide)
    show R4A.firstTwoFrom 0 (2 * r) r = some c
    exact R4A.firstTwoFrom_eq_of_least 0 (2 * r) c r (Nat.zero_le _) hwin hd'
      (fun q _ hq => by rw [← digits_shift r t L q hr (by omega)]; exact hlow q hq)
  · intro h
    obtain ⟨hcwin, hd, hlow⟩ := R4A.killColumn_some r c h
    have hd' : d c (4 ^ (r + 3 ^ L * t)) = 2 := by rw [digits_shift r t L c hr hc]; exact hd
    show R4A.firstTwoFrom 0 (2 * (r + 3 ^ L * t)) (r + 3 ^ L * t) = some c
    exact R4A.firstTwoFrom_eq_of_least 0 (2 * (r + 3 ^ L * t)) c (r + 3 ^ L * t) (Nat.zero_le _)
      (by omega) hd' (fun q _ hq => by rw [digits_shift r t L q hr (by omega)]; exact hlow q hq)

/-- THE SHIFT LAW (LOWER BOUND).  If the kill column c of r lies above L, then the kill column of
r + 3 ^ L · t (when it exists) lies above L too: the two powers agree below column L + 1.  Together
with `kill_shift`: the kill column of r + 3 ^ L · t is at least the minimum of c and L + 1. -/
theorem kill_shift_ge (r t L c c' : Nat) (hr : r < 3 ^ L) (hc : R4A.killColumn r = some c)
    (hL : L < c) (hc' : R4A.killColumn (r + 3 ^ L * t) = some c') : L < c' := by
  obtain ⟨_, _, hlow⟩ := R4A.killColumn_some r c hc
  obtain ⟨_, hd', _⟩ := R4A.killColumn_some (r + 3 ^ L * t) c' hc'
  refine Classical.byContradiction fun hcon => ?_
  exact hlow c' (by omega) (by rw [← digits_shift r t L c' hr (by omega)]; exact hd')

/-- THE SHIFT LAW (COMBINED BOUND).  For r < 3 ^ L with kill column c, the kill column c' of a lift
r + 3 ^ L · t is c when c <= L (`kill_shift`), and otherwise it is at least L + 1 (`kill_shift_ge`):
in both cases the kill column of the lift is at least the kill column of r cut at L + 1. -/
theorem kill_shift_bound (r t L c c' : Nat) (hr : r < 3 ^ L) (hc : R4A.killColumn r = some c)
    (hc' : R4A.killColumn (r + 3 ^ L * t) = some c') : L + 1 ≤ c' ∨ c' = c := by
  by_cases hLe : c ≤ L
  · have heq : R4A.killColumn (r + 3 ^ L * t) = some c := (kill_shift r t L c hr hLe).mpr hc
    obtain ⟨_, hd', hlow'⟩ := R4A.killColumn_some (r + 3 ^ L * t) c' hc'
    obtain ⟨_, hd, hlow⟩ := R4A.killColumn_some (r + 3 ^ L * t) c heq
    refine Or.inr ?_
    refine Classical.byContradiction fun hne => ?_
    by_cases hcc' : c < c'
    · exact hlow' c hcc' hd
    · have hlt : c' < c := by omega
      exact hlow c' hlt hd'
  · exact Or.inl (kill_shift_ge r t L c c' hr hc (by omega) hc')

/-! ### 4. The all-ones family -/

/-- The all-ones exponent: ones D = 1 + 3 + ... + 3 ^ (D - 1) = (3 ^ D - 1) / 2. -/
def ones : Nat → Nat
  | 0 => 0
  | D + 1 => 3 * ones D + 1

theorem ones_zero : ones 0 = 0 := rfl

theorem ones_succ (D : Nat) : ones (D + 1) = 3 * ones D + 1 := rfl

/-- 2 · ones D + 1 = 3 ^ D. -/
theorem ones_two_mul (D : Nat) : 2 * ones D + 1 = 3 ^ D := by
  induction D with
  | zero => decide
  | succ D ih =>
      rw [ones_succ, Nat.pow_succ, ← ih]
      nring

/-- ones D is below 3 ^ D. -/
theorem ones_lt (D : Nat) : ones D < 3 ^ D := by
  have h := ones_two_mul D
  omega

/-- The ternary digits of ones D are all 1. -/
theorem ones_digits (D i : Nat) (hi : i < D) : d i (ones D) = 1 :=
  digits_all_one D (ones D) ⟨1, by rw [Nat.mul_one]; exact ones_two_mul D⟩ i hi

/-- AN ODD MULTIPLE OF 3 ^ D AS EXPONENT.  If 2K + 1 = 3 ^ D · (2t + 1), then 4 ^ (2K + 1) is a power
of 4 ^ (3 ^ D) = 1 + 3 ^ (D + 1) · e D, hence 4 · 4 ^ K · 4 ^ K = 1 + 3 ^ (D + 1) · E for some E. -/
theorem pow4_sq_of_odd (D t K : Nat) (hK : 2 * K + 1 = 3 ^ D * (2 * t + 1)) :
    ∃ E, 4 * 4 ^ K * 4 ^ K = 1 + 3 ^ (D + 1) * E := by
  obtain ⟨c, hc⟩ := binom_quad (3 ^ (D + 1) * e D) (2 * t + 1)
  refine ⟨(2 * t + 1) * e D + 3 ^ (D + 1) * (e D * e D * q (2 * t + 1))
    + 3 ^ (D + 1) * (3 ^ (D + 1) * (e D * e D * e D)) * c, ?_⟩
  have h4 : 4 * 4 ^ K * 4 ^ K = 4 ^ (2 * K + 1) := by
    rw [show 2 * K + 1 = K + K + 1 from by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    nring
  rw [h4, hK, Nat.pow_mul, pow4_3s_eq, hc]
  nring

/-- The lifted all-ones exponent: 2 · (ones D + 3 ^ D · t) + 1 = 3 ^ D · (2t + 1). -/
theorem two_mul_add_one_lift (D t : Nat) : 2 * (ones D + 3 ^ D * t) + 1 = 3 ^ D * (2 * t + 1) := by
  calc 2 * (ones D + 3 ^ D * t) + 1 = (2 * ones D + 1) + 3 ^ D * (2 * t) := by nring
    _ = 3 ^ D + 3 ^ D * (2 * t) := by rw [ones_two_mul]
    _ = 3 ^ D * (2 * t + 1) := by nring

/-- 3 ^ (D + 1) DIVIDES 2 · 4 ^ K + 1 FOR THE LIFTED ALL-ONES EXPONENT K = ones D + 3 ^ D · t.
From 4 · y · y = 1 + 3 ^ (D + 1) · E (`pow4_sq_of_odd`) and s + 1 = 2 · y one gets
(2y + 1) · s = 3 ^ (D + 1) · E; 3 does not divide s (s = 2y - 1 ≡ 1 modulo 3), so Euclid's lemma
gives 3 ^ (D + 1) | 2 · y + 1. -/
theorem ones_pow_dvd (D t : Nat) : 3 ^ (D + 1) ∣ 2 * 4 ^ (ones D + 3 ^ D * t) + 1 := by
  obtain ⟨E, hE⟩ := pow4_sq_of_odd D t (ones D + 3 ^ D * t) (two_mul_add_one_lift D t)
  have hy : 1 ≤ 4 ^ (ones D + 3 ^ D * t) := Nat.one_le_pow _ 4 (by decide)
  obtain ⟨s, hs⟩ : ∃ s, s + 1 = 2 * 4 ^ (ones D + 3 ^ D * t) :=
    ⟨2 * 4 ^ (ones D + 3 ^ D * t) - 1, by omega⟩
  have h2 : (s + 1) * (s + 1) = 4 * 4 ^ (ones D + 3 ^ D * t) * 4 ^ (ones D + 3 ^ D * t) := by
    rw [hs]
    nring
  have h3 : (s + 2) * s + 1 = 3 ^ (D + 1) * E + 1 := calc
    (s + 2) * s + 1 = (s + 1) * (s + 1) := by nring
    _ = 4 * 4 ^ (ones D + 3 ^ D * t) * 4 ^ (ones D + 3 ^ D * t) := h2
    _ = 1 + 3 ^ (D + 1) * E := hE
    _ = 3 ^ (D + 1) * E + 1 := Nat.add_comm _ _
  have hprod : (2 * 4 ^ (ones D + 3 ^ D * t) + 1) * s = 3 ^ (D + 1) * E := by
    have h5 : 2 * 4 ^ (ones D + 3 ^ D * t) + 1 = s + 2 := by omega
    rw [h5]
    exact Nat.add_right_cancel h3
  have hs3 : ¬ 3 ∣ s := by
    intro hd
    have h0 : s % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
    have h1 := pow4_mod_three (ones D + 3 ^ D * t)
    omega
  exact dvd_three_pow_of_mul (D + 1) (2 * 4 ^ (ones D + 3 ^ D * t) + 1) s ⟨E, hprod⟩ hs3

/-- THE ALL-ONES LAW (digits).  If K agrees with ones D modulo 3 ^ D — its low D ternary digits are
all 1 — then the digits of 4 ^ K in the columns 0..D are all 1 (`digits_all_one`). -/
theorem ones_pow_digits (D t i : Nat) (hi : i < D + 1) : d i (4 ^ (ones D + 3 ^ D * t)) = 1 :=
  digits_all_one (D + 1) _ (ones_pow_dvd D t) i hi

/-- The all-ones law for an arbitrary exponent with the all-ones residue. -/
theorem ones_pow_digits' (D K i : Nat) (hK : K % 3 ^ D = ones D) (hi : i < D + 1) : d i (4 ^ K) = 1 := by
  have hlift : K = ones D + 3 ^ D * (K / 3 ^ D) := by
    have h := Nat.mod_add_div K (3 ^ D)
    rw [hK] at h
    exact h.symm
  rw [hlift]
  exact ones_pow_digits D (K / 3 ^ D) i hi

/-- The digits 0..D of 4 ^ (ones D) are 1. -/
theorem ones_pow_digit (D i : Nat) (hi : i < D + 1) : d i (4 ^ ones D) = 1 := by
  have h := ones_pow_digits D 0 i hi
  rw [Nat.mul_zero, Nat.add_zero] at h
  exact h

/-- THE ALL-ONES LAW (residue form).  If the low D ternary digits of K are all 1, the residue of
4 ^ K modulo 3 ^ (D + 1) is ones (D + 1) = 111...1₃ (D + 1 ones). -/
theorem pow4_ones_mod (D K : Nat) (hK : K % 3 ^ D = ones D) : 4 ^ K % 3 ^ (D + 1) = ones (D + 1) := by
  have hlt : 4 ^ K % 3 ^ (D + 1) < 3 ^ (D + 1) := Nat.mod_lt _ (three_pow_pos _)
  have hlt2 : ones (D + 1) < 3 ^ (D + 1) := ones_lt (D + 1)
  refine eq_of_digits_below (D + 1) _ _ hlt hlt2 (fun q hq => ?_)
  rw [R4B.digit_residue D (4 ^ K) q (by omega), ones_pow_digits' D K q hK hq, ones_digits (D + 1) q hq]

/-- THE ALL-ONES LAW (converse).  If the residue of 4 ^ K modulo 3 ^ (D + 1) is 111...1₃, the residue
of K modulo 3 ^ D is ones D: K mod 3 ^ D and ones D are two classes of level D + 1 whose powers have
the same digits in the columns 0..D, hence are equal (`R4B.surv_digits_inj`). -/
theorem ones_mod_of_pow4 (D K : Nat) (h : 4 ^ K % 3 ^ (D + 1) = ones (D + 1)) : K % 3 ^ D = ones D := by
  have hr : K % 3 ^ D < 3 ^ D := Nat.mod_lt _ (three_pow_pos _)
  have hqr : quietN (D + 1) (K % 3 ^ D) := by
    intro q hq
    rw [← R4A.digits_below_mod' D K q (by omega), ← R4B.digit_residue D (4 ^ K) q (by omega), h,
      ones_digits (D + 1) q hq]
    decide
  have hqo : quietN (D + 1) (ones D) := by
    intro q hq
    rw [ones_pow_digit D q hq]
    decide
  refine R4B.surv_digits_inj D (K % 3 ^ D) (ones D) ((surv_mem D _).mpr ⟨hr, hqr⟩)
    ((surv_mem D _).mpr ⟨ones_lt D, hqo⟩) (fun q hq => ?_)
  rw [← R4A.digits_below_mod' D K q (by omega), ← R4B.digit_residue D (4 ^ K) q (by omega), h,
    ones_digits (D + 1) q hq, ones_pow_digit D q hq]

/-- The all-ones string of length n. -/
def onesB : Nat → List Bool
  | 0 => []
  | n + 1 => true :: onesB n

theorem onesB_length : ∀ n : Nat, (onesB n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      show (true :: onesB n).length = n + 1
      rw [List.length_cons, ih]

theorem onesB_getD : ∀ (n q : Nat), q < n → (onesB n).getD q false = true := by
  intro n
  induction n with
  | zero => intro q hq; omega
  | succ n ih =>
      intro q hq
      cases q with
      | zero => rfl
      | succ q => exact ih q (by omega)

theorem onesB_eq_replicate : ∀ n : Nat, onesB n = List.replicate n true := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun l => true :: l) ih

/-- The digit string of the class ones D at level D is the all-ones string. -/
theorem digitsOf_ones (D : Nat) : R4B.digitsOf (ones D) D = onesB D := by
  refine R4B.list_eq_of_getD D _ _ (R4B.digitsOf_length (ones D) D) (onesB_length D) (fun q hq => ?_)
  have h1 : (R4B.digitsOf (ones D) D).getD q false = true :=
    (R4B.digitsOf_getD (ones D) D q hq).trans
      ((decide_eq_true_iff).mpr (ones_pow_digit D (q + 1) (by omega)))
  rw [h1, onesB_getD D q hq]

/-- THE ALL-ONES STRING PARAMETRISES THE ALL-ONES EXPONENT: phi D (true, ..., true) = ones D.  The
exponent 111...1₃ (D digits) is the class of level D whose power of 4 has the digit 1 in the
columns 0..D. -/
theorem phi_ones (D : Nat) : R4B.phi D (List.replicate D true) = ones D := by
  have hq : quietN (D + 1) (ones D) := by
    intro q hq
    rw [ones_pow_digit D q hq]
    decide
  rw [← onesB_eq_replicate D, ← digitsOf_ones D]
  exact R4B.phi_digitsOf D (ones D) (ones_lt D) hq

/-- The all-ones exponent is a class of level D + 1. -/
theorem ones_surv (D : Nat) : ones D ∈ surv (D + 1) :=
  (surv_mem D _).mpr ⟨ones_lt D, fun q hq => by rw [ones_pow_digit D q hq]; decide⟩

/-- THE ALL-ONES FAMILY OF SMALL DEEP INTEGERS.  For D >= 3 the exponent ones D = 111...1₃ (D digits,
at least 13) is below 3 ^ (D + 1) and its power of 4 has no digit 2 in the columns 0..D: a small
integer that stays in the tree up to depth D + 1, for every D. -/
theorem small_deep_ones : ∀ D : Nat, 3 ≤ D → 5 ≤ ones D ∧ ones D < 3 ^ (D + 1) ∧
    ∀ p < D + 1, d p (4 ^ ones D) ≠ 2 := by
  intro D hD
  refine ⟨?_, Nat.lt_of_lt_of_le (ones_lt D) (R1C.three_pow_le_of_le (by omega)),
    fun p hp => by rw [ones_pow_digit D p hp]; decide⟩
  have hle := R1C.three_pow_le_of_le (show 3 ≤ D by omega)
  have h27 : (3 : Nat) ^ 3 = 27 := by decide
  rw [h27] at hle
  have h := ones_two_mul D
  omega

/-! ### 5. The second low-digit law -/

/-- The stabilised unit e (j + 1) is 7 modulo 9: e 1 = 7 and the recursion of e adds multiples of 9
from index 1 on. -/
theorem e_mod_nine : ∀ j : Nat, e (j + 1) % 9 = 7 := by
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
      rw [e_succ (j + 1)]
      have h1 : 3 ^ (j + 1 + 1) % 9 = 0 := pow3_mod_nine _ (by omega)
      have h2 : 3 ^ (2 * (j + 1) + 1) % 9 = 0 := pow3_mod_nine _ (by omega)
      simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod, h1, h2, ih, Nat.zero_mul] <;>
        omega

/-- THE SECOND LOW-DIGIT LAW.  If the lowest nonzero ternary digit of K is a 1 in column j (j >= 1)
and K = 3 ^ j + 3 ^ (j + 1) · b + 3 ^ (j + 2) · t, then the digit of 4 ^ K in column j + 2 is
(b + 2) % 3 (spine `theorem_I'` at i = 1: the digit is digit 1 of (1 + 3b + 9t) · e j, and
e j ≡ 7 modulo 9).  In particular b = 0 gives the digit 2. -/
theorem second_digit (j b t : Nat) (hj : 1 ≤ j) :
    d (j + 2) (4 ^ (3 ^ j + 3 ^ (j + 1) * b + 3 ^ (j + 2) * t)) = (b + 2) % 3 := by
  have h0 : 4 ^ 0 < 3 ^ (j + 1) := by
    rw [Nat.pow_zero, Nat.pow_succ]
    have hpos := three_pow_pos j
    omega
  have hmain : d (j + 1 + 1) (4 ^ (0 + 3 ^ j * (1 + 3 * (b + 3 * t)))) =
      d 1 (4 ^ 0 * (1 + 3 * (b + 3 * t)) * e j) := theorem_I' 0 (1 + 3 * (b + 3 * t)) j 1 h0 hj
  have hK : 3 ^ j + 3 ^ (j + 1) * b + 3 ^ (j + 2) * t = 3 ^ j * (1 + 3 * (b + 3 * t)) := by
    rw [Nat.pow_succ 3 j, pow3_add_two j]
    nring
  rw [Nat.zero_add, ← hK, Nat.pow_zero, Nat.one_mul] at hmain
  have hdiv : (1 + 3 * (b + 3 * t)) * e j = e j + 3 * ((b + 3 * t) * e j) := by nring
  have hshift : d 1 (e j + 3 * ((b + 3 * t) * e j)) = (d 1 (e j) + (b + 3 * t) * e j) % 3 := by
    have h := digit_add_shift 1 (e j) ((b + 3 * t) * e j)
    rw [Nat.pow_one] at h
    exact h
  have h2 : e j % 9 = 7 := by
    have hj1 : j - 1 + 1 = j := by omega
    have h := e_mod_nine (j - 1)
    rw [hj1] at h
    exact h
  have hd1 : d 1 (e j) = 2 := by
    unfold d
    rw [Nat.pow_one]
    omega
  have hm : (b + 3 * t) * e j % 3 = b % 3 := by
    have h1 : e j % 3 = 1 := e_mod_three j
    have hmul : (b + 3 * t) * e j = b * e j + 3 * (t * e j) := by nring
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mul_mod, h1, Nat.mul_one, Nat.mod_mod]
  show d (j + 1 + 1) (4 ^ (3 ^ j + 3 ^ (j + 1) * b + 3 ^ (j + 2) * t)) = (b + 2) % 3
  rw [hmain, hdiv, hshift, hd1, Nat.add_mod, hm]
  omega

/-- KILL AT COLUMN j + 2.  For j >= 1 every exponent K = 3 ^ j + 3 ^ (j + 2) · t (lowest nonzero digit
1 in column j, digit 0 in column j + 1) has kill column j + 2. -/
theorem kill_of_second_digit (j t : Nat) (hj : 1 ≤ j) :
    R4A.killColumn (3 ^ j + 3 ^ (j + 2) * t) = some (j + 2) := by
  have hK : 3 ^ j + 3 ^ (j + 2) * t = 3 ^ j + 3 ^ (j + 1) * 0 + 3 ^ (j + 2) * t := by omega
  have hd : d (j + 2) (4 ^ (3 ^ j + 3 ^ (j + 2) * t)) = 2 :=
    (by rw [hK]; exact second_digit j 0 t hj : d (j + 2) (4 ^ (3 ^ j + 3 ^ (j + 2) * t)) = (0 + 2) % 3)
      |>.trans (by decide : (0 + 2) % 3 = 2)
  have hmod : (3 ^ j + 3 ^ (j + 2) * t) % 3 ^ (j + 1) = 3 ^ j := by
    have hp : 3 ^ (j + 2) * t = 3 ^ (j + 1) * (3 * t) := by
      rw [show 3 ^ (j + 2) = 3 ^ (j + 1) * 3 from Nat.pow_succ 3 (j + 1)]
      nring
    rw [hp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (three_pow_lt_succ j)]
  have h1 : d (j + 1) (4 ^ (3 ^ j + 3 ^ (j + 2) * t)) = 1 :=
    low_digit_lift _ j 1 (Or.inl rfl) (by rw [Nat.one_mul]; exact hmod)
  have hmod0 : (3 ^ j + 3 ^ (j + 2) * t) % 3 ^ j = 0 := by
    have hp : 3 ^ j + 3 ^ (j + 2) * t = 3 ^ j * (1 + 3 * (3 * t)) := by
      rw [pow3_add_two]
      nring
    rw [hp]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)
  have hlow : ∀ q, q < j + 2 → d q (4 ^ (3 ^ j + 3 ^ (j + 2) * t)) ≠ 2 := by
    intro q hq
    by_cases hqj : q = j + 1
    · rw [hqj, h1]
      decide
    · rw [R4A.digits_below_mod' j _ q (by omega), hmod0, Nat.pow_zero]
      exact digit_pow4_zero_ne_two q
  have hge := R2A.three_pow_ge j hj
  show R4A.firstTwoFrom 0 (2 * (3 ^ j + 3 ^ (j + 2) * t)) (3 ^ j + 3 ^ (j + 2) * t) = some (j + 2)
  exact R4A.firstTwoFrom_eq_of_least 0 _ (j + 2) _ (Nat.zero_le _) (by omega) hd
    (fun q _ hq => hlow q hq)

/-- SURVIVING COLUMN j + 2.  A class whose lowest nonzero digit is a 1 in column j (j >= 1) and whose
power survives column j + 2 has a nonzero digit in column j + 1: by `second_digit` the digit of
4 ^ K in column j + 2 is (b + 2) % 3 for the next digit b of K, which is 2 when b = 0. -/
theorem second_digit_surv (j K : Nat) (hj : 1 ≤ j) (h : K % 3 ^ (j + 1) = 3 ^ j)
    (hne : d (j + 2) (4 ^ K) ≠ 2) : (K / 3 ^ (j + 1)) % 3 ≠ 0 := by
  intro h0
  have hM : K = 3 ^ j + 3 ^ (j + 1) * (K / 3 ^ (j + 1)) := by
    have hmd := Nat.mod_add_div K (3 ^ (j + 1))
    rw [h] at hmd
    exact hmd.symm
  obtain ⟨M, hMdef⟩ : ∃ M, K / 3 ^ (j + 1) = M := ⟨_, rfl⟩
  rw [hMdef] at hM h0
  have hdm : 3 * (M / 3) + M % 3 = M := Nat.div_add_mod M 3
  have hK : K = 3 ^ j + 3 ^ (j + 1) * (M % 3) + 3 ^ (j + 2) * (M / 3) := calc
    K = 3 ^ j + 3 ^ (j + 1) * M := hM
    _ = 3 ^ j + 3 ^ (j + 1) * (3 * (M / 3) + M % 3) := by rw [hdm]
    _ = 3 ^ j + 3 ^ (j + 1) * (M % 3) + 3 ^ (j + 2) * (M / 3) := by
        rw [Nat.pow_succ 3 j, pow3_add_two j]
        nring
  have hd := second_digit j (M % 3) (M / 3) hj
  rw [← hK, h0] at hd
  exact hne (hd.trans (by decide : (0 + 2) % 3 = 2))

/-! ### Audit: axioms of every theorem in this file -/

#print axioms mul_mod_three_ne_zero
#print axioms dvd_three_of_mul
#print axioms dvd_cancel_three
#print axioms dvd_three_pow_of_mul
#print axioms digits_all_one
#print axioms eq_of_digits_below
#print axioms pow3_mod_nine
#print axioms pow3_add_two
#print axioms three_pow_lt_succ
#print axioms two_pow_ge_sixteen
#print axioms surv_five
#print axioms small_deep_exist
#print axioms deep_count
#print axioms digit_pow4_zero_ne_two
#print axioms kill_ge_of_mod
#print axioms kill_ge_of_lowest_one
#print axioms kill_of_lowest_two
#print axioms mod_lift
#print axioms digits_shift
#print axioms kill_shift
#print axioms kill_shift_ge
#print axioms kill_shift_bound
#print axioms ones_zero
#print axioms ones_succ
#print axioms ones_two_mul
#print axioms ones_lt
#print axioms ones_digits
#print axioms pow4_sq_of_odd
#print axioms two_mul_add_one_lift
#print axioms ones_pow_dvd
#print axioms ones_pow_digits
#print axioms ones_pow_digits'
#print axioms ones_pow_digit
#print axioms pow4_ones_mod
#print axioms ones_mod_of_pow4
#print axioms onesB_length
#print axioms onesB_getD
#print axioms onesB_eq_replicate
#print axioms digitsOf_ones
#print axioms phi_ones
#print axioms ones_surv
#print axioms small_deep_ones
#print axioms e_mod_nine
#print axioms second_digit
#print axioms kill_of_second_digit
#print axioms second_digit_surv

end R5C
