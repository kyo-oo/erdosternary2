/-
r8a_twoadic.lean — SELECTOR ROUND r8a — THE 2-ADIC VALUATION OF QUIET NUMBERS: THE SHADOW RATIO AND THE
DIGIT-COUNT BOUNDS (Operation 114, session 3). First version: the valuation, the shadows, the digit
counts and the pairing law. The run law follows in the next versions.

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1c_tree_gate`, `r1d_statement`, `r4a_kill`,
`r4b_phi`, `r5a_tiling`). No placeholders, no new axioms, no kernel-bypass tactics, no options
(`exponentiation.threshold` keeps its default 256: every kernel evaluation is on a closed numeral
below 3 ^ 8).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed. `quiet x`: no ternary digit
of x equals 2. A shadow is an integer K ≥ 5 with quiet (4 ^ K); the gate is `R1D.Gate`. A shadow is a
quiet multiple of 2 ^ (2 K) with at most 2 K ternary digits (the true count is about 1.262 K), so the
ratio (2-adic valuation) / (digit count) of a shadow would be 2 / 1.262 = 1.585, close to the trivial
bound v2 x < log2 (3) · D x = 1.585 · D x that holds for every quiet x.

Contents of this version.
  1. `v2`, the 2-adic valuation by recursion on divisibility by 2 (`v2_spec`: n = 2 ^ v2 n · m with
     m odd, the mirror of `v3_spec`), with its laws: the characterisation `v2_eq_of_dvd_of_odd`,
     `v2_le_of_dvd`, `two_pow_dvd_of_le`, `v2_eq_zero_of_odd`, `v2_two_mul`, `v2_two_pow`,
     `v2_mul`, `v2_three_pow`, `v2_four_pow`.
  2. The shadow ratio `shadow_twoadic` and the digit-count bounds: `digits_four_pow_le`
     (D (4 ^ K) ≤ 2 K), the sharper lower bound `four_pow_gt` (3 ^ (5 K / 4) < 4 ^ K, by induction
     from 3 ^ 5 = 243 < 256 = 4 ^ 4), `digits_four_pow_gt`, `four_pow_lt_three` (4 ^ K < 3 ^ (2 K − 3)
     for K ≥ 5), the parity bounds of the digit count, and the trivial valuation bound
     `v2_lt_two_digits` (v2 x < 2 · D x).
  3. The pairing law `pair_law` (v2 (3 ^ i + 3 ^ (i + 1)) = 2) and the lifting-the-exponent receipt
     `three_pow_two_pow_sub_one` (v2 (3 ^ (2 ^ k) − 1) = k + 2) with the period `three_pow_period`
     of 3 modulo 2 ^ (k + 2).
  4. The two candidate linear laws of the data seat, `TwoadicLaw` (v2 x ≤ D x + 2) and `TwoadicRatio`
     (3 · v2 x ≤ 4 · D x), not proved, and the gate from each of them (`gate_of_twoadic_law`,
     `gate_of_twoadic_ratio`).

Research result (exact arithmetic, `../scripts/r8a_research.py`, all quiet numbers below 3 ^ 22): the
maximum of v2 over the quiet cores with n' digits is 8 at n' = 6 (256 = 4 ^ 4), 16 at n' = 15
(85 · 4 ^ 8) and 19 at n' = 22; the maximum ratio v2 / n' is 1.333 at n' = 6 and decreases to 0.864 at
n' = 22, far below the 1.585 a shadow needs. The low-bit structure shows an EXCESS of multiples of
2 ^ m for small m (the pairing 3 ^ i + 3 ^ (i + 1) = 4 · 3 ^ i: the fraction of quiet strings of length
22 with value 0 modulo 4 is 1.001 times the random rate 2 ^ −2) and the random rate for m ≥ 8 (0.999
at m = 8, 1.004 at m = 10). No systematic deficit, hence no provable obstruction from the low bits.
The sharpest linear laws in the data are v2 x ≤ D x + 2 and 3 · v2 x ≤ 4 · D x, both attained at
x = 256 (8 = 6 + 2 = 4 · 6 / 3); each of them implies the gate (part 4), so neither can be expected to
be easy: the random model (2 ^ n' strings, each a multiple of 2 ^ m with probability 2 ^ −m) predicts
v2 ≤ D x + 2 to fail for infinitely many quiet x and 3 · v2 x ≤ 4 · D x to fail only finitely often.

Refuted statement (exact arithmetic, `../scripts/r8a_check.py`; smallest counterexample):
  * v2 (3 ^ i + 3 ^ (i + 1)) = i + 2 — false for i = 1 (3 + 9 = 12 has valuation 2, not 3)
    (`pair_law_refuted`). The true law is `pair_law`.
-/

import spine
import quiet_tree
import r1c_tree_gate
import r1d_statement
import r4a_kill
import r4b_phi
import r5a_tiling

namespace R8A

/-! ### 1. Residues of the powers of 3 -/

/-- The powers of 2 are positive. -/
theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide)

/-- A power of 2 with a positive exponent is even. -/
theorem two_pow_mod_two {k : Nat} (hk : 1 ≤ k) : 2 ^ k % 2 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.pow_succ, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod]

/-- 3 ^ i is odd. -/
theorem three_pow_mod_two (i : Nat) : 3 ^ i % 2 = 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h1 : 3 ^ (i + 1) % 2 = (3 ^ i % 2 * (3 % 2)) % 2 := by
      rw [Nat.pow_succ]
      exact Nat.mul_mod (3 ^ i) 3 2
    omega

/-- 3 ^ (2 j) ≡ 1 (mod 4). -/
theorem three_pow_mod_four (j : Nat) : 3 ^ (2 * j) % 4 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h1 : 3 ^ (2 * (j + 1)) % 4 = (3 ^ (2 * j) % 4 * (3 ^ 2 % 4)) % 4 := by
      have h2 : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [h2, Nat.pow_add]
      exact Nat.mul_mod (3 ^ (2 * j)) (3 ^ 2) 4
    have h9 : (3 ^ 2 : Nat) % 4 = 1 := by decide
    rw [h9] at h1
    omega

/-- 3 ^ (2 j + 1) ≡ 3 (mod 4). -/
theorem three_pow_odd_mod_four (j : Nat) : 3 ^ (2 * j + 1) % 4 = 3 := by
  have h1 : 3 ^ (2 * j + 1) % 4 = (3 ^ (2 * j) % 4 * (3 % 4)) % 4 := by
    rw [Nat.pow_succ]
    exact Nat.mul_mod (3 ^ (2 * j)) 3 4
  have h2 := three_pow_mod_four j
  omega

/-- 3 ^ (2 j) ≡ 1 (mod 8). -/
theorem three_pow_mod_eight (j : Nat) : 3 ^ (2 * j) % 8 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h1 : 3 ^ (2 * (j + 1)) % 8 = (3 ^ (2 * j) % 8 * (3 ^ 2 % 8)) % 8 := by
      have h2 : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [h2, Nat.pow_add]
      exact Nat.mul_mod (3 ^ (2 * j)) (3 ^ 2) 8
    have h9 : (3 ^ 2 : Nat) % 8 = 1 := by decide
    rw [h9] at h1
    omega

/-- 3 ^ (2 j + 1) ≡ 3 (mod 8). -/
theorem three_pow_odd_mod_eight (j : Nat) : 3 ^ (2 * j + 1) % 8 = 3 := by
  have h1 : 3 ^ (2 * j + 1) % 8 = (3 ^ (2 * j) % 8 * (3 % 8)) % 8 := by
    rw [Nat.pow_succ]
    exact Nat.mul_mod (3 ^ (2 * j)) 3 8
  have h2 := three_pow_mod_eight j
  omega

/-- An integer that is not 0 modulo 2 is 1 modulo 2. -/
theorem mod_two_eq_one {x : Nat} (h : x % 2 ≠ 0) : x % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · exact absurd h0 h
  · exact h1

/-! ### 2. The 2-adic valuation -/

/-- The 2-adic valuation v_2(n), by recursion on divisibility by 2 (v_2 0 = 0 by convention); the
mirror at the prime 2 of the valuation `v3` of spine.lean. -/
def v2 : Nat → Nat
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then v2 ((n + 1) / 2) + 1 else 0
termination_by n => n
decreasing_by
  simp_wf
  omega

/-- The recursion step at an even n + 1. -/
theorem v2_of_dvd {n : Nat} (h : (n + 1) % 2 = 0) : v2 (n + 1) = v2 ((n + 1) / 2) + 1 := by
  simp only [v2]
  rw [if_pos h]

/-- The recursion step at an odd n + 1. -/
theorem v2_of_not_dvd {n : Nat} (h : ¬ (n + 1) % 2 = 0) : v2 (n + 1) = 0 := by
  simp only [v2]
  rw [if_neg h]

/-- An integer not divisible by 2 has valuation 0. -/
theorem v2_eq_zero_of_not_dvd {n : Nat} (hn : 1 ≤ n) (h2 : ¬ 2 ∣ n) : v2 n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h : ¬ (k + 1) % 2 = 0 := fun hc => h2 ((Nat.dvd_iff_mod_eq_zero).mpr hc)
  exact v2_of_not_dvd h

/-- Auxiliary form of `v2_spec` with an induction fuel. -/
theorem v2_spec_aux : ∀ k n, n ≤ k → 1 ≤ n →
    n = 2 ^ v2 n * (n / 2 ^ v2 n) ∧ (n / 2 ^ v2 n) % 2 ≠ 0 := by
  intro k
  induction k with
  | zero => intro n hk hn; omega
  | succ k ih =>
    intro n hk hn
    by_cases h2 : n % 2 = 0
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hv : v2 (k' + 1) = v2 ((k' + 1) / 2) + 1 := v2_of_dvd (by simpa using h2)
      obtain ⟨h1, h2'⟩ := ih ((k' + 1) / 2) (by omega) (by omega)
      have hn2 : k' + 1 = 2 * ((k' + 1) / 2) := by
        have := Nat.div_add_mod (k' + 1) 2
        omega
      have hdiv : (k' + 1) / (2 ^ v2 ((k' + 1) / 2) * 2) = (k' + 1) / 2 / 2 ^ v2 ((k' + 1) / 2) := by
        rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      refine ⟨?_, ?_⟩
      · show (k' + 1 : Nat) = _
        rw [hv, Nat.pow_succ]
        calc k' + 1 = 2 * ((k' + 1) / 2) := hn2
          _ = 2 * (2 ^ v2 ((k' + 1) / 2) * ((k' + 1) / 2 / 2 ^ v2 ((k' + 1) / 2))) :=
              congrArg (fun z => 2 * z) h1
          _ = 2 ^ v2 ((k' + 1) / 2) * 2 * ((k' + 1) / (2 ^ v2 ((k' + 1) / 2) * 2)) := by
              rw [hdiv]; nring
      · show (k' + 1 : Nat) / _ % 2 ≠ 0
        rw [hv, Nat.pow_succ, hdiv]
        exact h2'
    · have hv : v2 n = 0 := v2_eq_zero_of_not_dvd hn (by omega)
      refine ⟨?_, ?_⟩
      · rw [hv, Nat.pow_zero, Nat.div_one]; nring
      · rw [hv, Nat.pow_zero, Nat.div_one]
        exact h2

/-- For n ≥ 1: n = 2 ^ (v_2 n) · m with m odd, where m = n / 2 ^ (v_2 n) (the mirror of `v3_spec`). -/
theorem v2_spec (n : Nat) (hn : 1 ≤ n) :
    n = 2 ^ v2 n * (n / 2 ^ v2 n) ∧ (n / 2 ^ v2 n) % 2 ≠ 0 :=
  v2_spec_aux n n (Nat.le_refl n) hn

/-- 2 ^ (v_2 n) divides every positive n. -/
theorem two_pow_v2_dvd (n : Nat) (hn : 1 ≤ n) : 2 ^ v2 n ∣ n := ⟨_, (v2_spec n hn).1.symm⟩

/-- 2 ^ k divides every positive n with k ≤ v_2 n. -/
theorem two_pow_dvd_of_le {n : Nat} (hn : 1 ≤ n) {k : Nat} (hk : k ≤ v2 n) : 2 ^ k ∣ n :=
  Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (two_pow_v2_dvd n hn)

/-- CHARACTERISATION OF THE VALUATION: if 2 ^ m divides N and N / 2 ^ m is odd, then v_2 N = m. -/
theorem v2_eq_of_dvd_of_odd {N m : Nat} (h1 : 2 ^ m ∣ N) (h2 : (N / 2 ^ m) % 2 ≠ 0) : v2 N = m := by
  have hN : N = 2 ^ m * (N / 2 ^ m) := (Nat.mul_div_cancel' h1).symm
  have hpos : 1 ≤ N / 2 ^ m := by
    have := Nat.mod_le (N / 2 ^ m) 2
    omega
  have hN1 : 1 ≤ N := by
    have h2m1 : 1 ≤ 2 ^ m := two_pow_pos m
    calc 1 = 1 * 1 := by rfl
      _ ≤ 2 ^ m * (N / 2 ^ m) := Nat.mul_le_mul h2m1 hpos
      _ = N := hN.symm
  obtain ⟨hspec, hodd⟩ := v2_spec N hN1
  rcases Nat.lt_or_ge m (v2 N) with hlt | hge
  · exfalso
    apply h2
    have hpow : 2 ^ v2 N = 2 ^ m * 2 ^ (v2 N - m) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hN' : N = 2 ^ m * (2 ^ (v2 N - m) * (N / 2 ^ v2 N)) := by
      calc N = 2 ^ v2 N * (N / 2 ^ v2 N) := hspec
        _ = (2 ^ m * 2 ^ (v2 N - m)) * (N / 2 ^ v2 N) := by rw [hpow]
        _ = 2 ^ m * (2 ^ (v2 N - m) * (N / 2 ^ v2 N)) := by nring
    have hdiv : N / 2 ^ m = 2 ^ (v2 N - m) * (N / 2 ^ v2 N) :=
      Nat.div_eq_of_eq_mul_right (two_pow_pos m) hN'
    rw [hdiv, Nat.mul_mod, two_pow_mod_two (by omega), Nat.zero_mul, Nat.zero_mod]
  · rcases Nat.lt_or_ge (v2 N) m with hlt2 | heq
    · exfalso
      apply hodd
      have hpow : 2 ^ m = 2 ^ v2 N * 2 ^ (m - v2 N) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hN' : N = 2 ^ v2 N * (2 ^ (m - v2 N) * (N / 2 ^ m)) := by
        calc N = 2 ^ m * (N / 2 ^ m) := hN
          _ = (2 ^ v2 N * 2 ^ (m - v2 N)) * (N / 2 ^ m) := by rw [hpow]
          _ = 2 ^ v2 N * (2 ^ (m - v2 N) * (N / 2 ^ m)) := by nring
      have hdiv : N / 2 ^ v2 N = 2 ^ (m - v2 N) * (N / 2 ^ m) :=
        Nat.div_eq_of_eq_mul_right (two_pow_pos (v2 N)) hN'
      rw [hdiv, Nat.mul_mod, two_pow_mod_two (by omega), Nat.zero_mul, Nat.zero_mod]
    · omega

/-- If 2 ^ k divides the positive integer N then k ≤ v_2 N. -/
theorem v2_le_of_dvd {N : Nat} (hN : 1 ≤ N) {k : Nat} (hk : 2 ^ k ∣ N) : k ≤ v2 N := by
  by_contra hcon
  obtain ⟨hspec, hodd⟩ := v2_spec N hN
  have hlt : v2 N < k := by omega
  have hpow : 2 ^ k = 2 ^ v2 N * 2 ^ (k - v2 N) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hN' : N = 2 ^ v2 N * (2 ^ (k - v2 N) * (N / 2 ^ k)) := by
    calc N = 2 ^ k * (N / 2 ^ k) := (Nat.mul_div_cancel' hk).symm
      _ = (2 ^ v2 N * 2 ^ (k - v2 N)) * (N / 2 ^ k) := by rw [hpow]
      _ = 2 ^ v2 N * (2 ^ (k - v2 N) * (N / 2 ^ k)) := by nring
  have hdiv : N / 2 ^ v2 N = 2 ^ (k - v2 N) * (N / 2 ^ k) :=
    Nat.div_eq_of_eq_mul_right (two_pow_pos (v2 N)) hN'
  apply hodd
  rw [hdiv, Nat.mul_mod, two_pow_mod_two (by omega), Nat.zero_mul, Nat.zero_mod]

/-- An odd positive integer has valuation 0. -/
theorem v2_eq_zero_of_odd {x : Nat} (hx : 1 ≤ x) (h : x % 2 ≠ 0) : v2 x = 0 :=
  v2_eq_of_dvd_of_odd (m := 0) Nat.one_dvd (by rw [Nat.pow_zero, Nat.div_one]; exact h)

/-- Doubling raises the valuation by one. -/
theorem v2_two_mul {n : Nat} (hn : 1 ≤ n) : v2 (2 * n) = v2 n + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * n = k + 1 := ⟨2 * n - 1, by omega⟩
  have hd : (k + 1) % 2 = 0 := by
    rw [← hk, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
  have hq : (k + 1) / 2 = n := by
    rw [← hk]
    exact Nat.mul_div_cancel_left (by decide : 0 < 2)
  rw [hk, v2_of_dvd hd, hq]

/-- The valuation of a power of 2 is its exponent. -/
theorem v2_two_pow (k : Nat) : v2 (2 ^ k) = k := by
  induction k with
  | zero => exact v2_eq_of_dvd_of_odd (m := 0) Nat.one_dvd (by rw [Nat.pow_zero, Nat.div_one]; decide)
  | succ k ih =>
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; nring
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by decide)
    rw [h1, v2_two_mul hpos, ih]

/-- The valuation of a product of positive integers is the sum of the valuations. -/
theorem v2_mul {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : v2 (a * b) = v2 a + v2 b := by
  obtain ⟨h1, h2⟩ := v2_spec a ha
  obtain ⟨h3, h4⟩ := v2_spec b hb
  have heq : a * b = 2 ^ (v2 a + v2 b) * ((a / 2 ^ v2 a) * (b / 2 ^ v2 b)) := by
    calc a * b = (2 ^ v2 a * (a / 2 ^ v2 a)) * (2 ^ v2 b * (b / 2 ^ v2 b)) := by rw [← h1, ← h3]
      _ = (2 ^ v2 a * 2 ^ v2 b) * ((a / 2 ^ v2 a) * (b / 2 ^ v2 b)) := by nring
      _ = 2 ^ (v2 a + v2 b) * ((a / 2 ^ v2 a) * (b / 2 ^ v2 b)) := by rw [Nat.pow_add]
  have hdvd : 2 ^ (v2 a + v2 b) ∣ a * b := ⟨_, heq.symm⟩
  apply v2_eq_of_dvd_of_odd hdvd
  rw [Nat.div_eq_of_eq_mul_right (two_pow_pos (v2 a + v2 b)) heq, Nat.mul_mod,
    mod_two_eq_one h2, mod_two_eq_one h4]
  decide

/-- The powers of 3 have valuation 0. -/
theorem v2_three_pow (i : Nat) : v2 (3 ^ i) = 0 :=
  v2_eq_zero_of_odd (Nat.one_le_pow _ 3 (by decide))
    (fun h => by rw [three_pow_mod_two i] at h; exact absurd h (by decide))

/-! ### 3. Quiet numbers, shadows, digit counts -/

/-- All ternary digits of x lie in {0, 1} (the lane's definition, repeated in this namespace). -/
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

/-- The quietness of this namespace is the quietness of the gate. -/
theorem quiet_iff_r1d (x : Nat) : quiet x ↔ R1D.quiet x := Iff.rfl

/-- The valuation of a power of 4 is twice the exponent. -/
theorem v2_four_pow (K : Nat) : v2 (4 ^ K) = 2 * K := by
  rw [← R1D.two_pow_two_mul K, v2_two_pow]

/-- THE SHADOW RATIO: if 4 ^ K is quiet (K ≥ 1), then v2 (4 ^ K) = 2 K (it is the power 2 ^ (2 K))
and 4 ^ K < 3 ^ (2 K), so 4 ^ K has at most 2 K ternary digits: a shadow is a quiet multiple of
2 ^ (2 K) whose digit count is at most 2 K (about 1.262 K in fact). -/
theorem shadow_twoadic (K : Nat) (hq : quiet (4 ^ K)) (hK : 1 ≤ K) :
    v2 (4 ^ K) = 2 * K ∧ 4 ^ K < 3 ^ (2 * K) :=
  ⟨v2_four_pow K, R1C.four_pow_lt K hK⟩

/-- The digit-count bound of the lane (`R1C.four_pow_lt`), repeated in this namespace. -/
theorem four_pow_lt (K : Nat) (hK : 1 ≤ K) : 4 ^ K < 3 ^ (2 * K) := R1C.four_pow_lt K hK

/-- 4 ^ K has at most 2 K ternary digits. -/
theorem digits_four_pow_le (K : Nat) (hK : 1 ≤ K) : R4A.D (4 ^ K) ≤ 2 * K :=
  R4A.digits_least (4 ^ K) (2 * K) (four_pow_lt K hK)

/-- AUXILIARY (step 4): 3 ^ (5 K / 4) < 4 ^ K, by induction on K in steps of 4 from the four bases
K = 1, 2, 3, 4 (the step multiplies the left side by 3 ^ 5 = 243 and the right side by 4 ^ 4 = 256). -/
theorem four_pow_gt_aux : ∀ (f K : Nat), K ≤ f → 1 ≤ K → 3 ^ (5 * K / 4) < 4 ^ K := by
  intro f
  induction f with
  | zero => intro K hf hK; omega
  | succ f ih =>
    intro K hf hK
    by_cases h4 : K ≤ 4
    · have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by omega
      rcases hK4 with rfl | rfl | rfl | rfl <;> decide
    · have hlt := ih (K - 4) (by omega) (by omega)
      have hexp : 5 * K / 4 = 5 * (K - 4) / 4 + 5 := by omega
      have h3 : 3 ^ (5 * K / 4) = 3 ^ (5 * (K - 4) / 4) * 243 := by
        rw [hexp, Nat.pow_add]; rfl
      have h4p : 4 ^ K = 4 ^ (K - 4) * 256 := by
        rw [show K = (K - 4) + 4 from by omega, Nat.pow_add]; rfl
      rw [h3, h4p]
      omega

/-- THE SHARPER DIGIT-COUNT BOUND (lower bound): for K ≥ 1, 3 ^ (5 K / 4) < 4 ^ K. Together with
`four_pow_lt` this puts the digit count of 4 ^ K strictly between 5 K / 4 and 2 K (the true count is
about 1.262 K, just above the lower bound). -/
theorem four_pow_gt (K : Nat) (hK : 1 ≤ K) : 3 ^ (5 * K / 4) < 4 ^ K :=
  four_pow_gt_aux K K (Nat.le_refl K) hK

/-- 4 ^ K has more than 5 K / 4 ternary digits. -/
theorem digits_four_pow_gt (K : Nat) (hK : 1 ≤ K) : 5 * K / 4 < R4A.D (4 ^ K) := by
  by_contra hcon
  have hle : R4A.D (4 ^ K) ≤ 5 * K / 4 := by omega
  have h1 : 3 ^ R4A.D (4 ^ K) ≤ 3 ^ (5 * K / 4) := R1C.three_pow_le_of_le hle
  have h2 := four_pow_gt K hK
  have h3 := R4A.lt_three_pow_digits (4 ^ K)
  omega

/-- AUXILIARY (step 1): 4 ^ K < 3 ^ (2 K − 3) for 5 ≤ K, by induction from 4 ^ 5 = 1024 < 3 ^ 7
(the step multiplies the left side by 4 and the right side by 9). -/
theorem four_pow_lt_three_aux : ∀ (f K : Nat), K ≤ f → 5 ≤ K → 4 ^ K < 3 ^ (2 * K - 3) := by
  intro f
  induction f with
  | zero => intro K hf hK; omega
  | succ f ih =>
    intro K hf hK
    by_cases h5 : K = 5
    · subst h5; decide
    · have hlt := ih (K - 1) (by omega) (by omega)
      have hexp : 2 * K - 3 = (2 * (K - 1) - 3) + 2 := by omega
      have h3 : 3 ^ (2 * K - 3) = 3 ^ (2 * (K - 1) - 3) * 9 := by
        rw [hexp, Nat.pow_add]; rfl
      have h4p : 4 ^ K = 4 ^ (K - 1) * 4 := by
        rw [show K = (K - 1) + 1 from by omega, Nat.pow_add]; rfl
      rw [h3, h4p]
      omega

/-- For K ≥ 5, 4 ^ K < 3 ^ (2 K − 3): 4 ^ K has at most 2 K − 3 ternary digits. -/
theorem four_pow_lt_three (K : Nat) (hK : 5 ≤ K) : 4 ^ K < 3 ^ (2 * K - 3) :=
  four_pow_lt_three_aux K K (Nat.le_refl K) hK

/-- For K ≥ 5, 4 ^ K has at most 2 K − 3 ternary digits. -/
theorem digits_four_pow_lt_three (K : Nat) (hK : 5 ≤ K) : R4A.D (4 ^ K) ≤ 2 * K - 3 :=
  R4A.digits_least (4 ^ K) (2 * K - 3) (four_pow_lt_three K hK)

/-- AUXILIARY (step 2, odd exponents): 4 ^ K < 3 ^ ((3 K − 1) / 2) for odd K ≥ 5, from 4 ^ 5 < 3 ^ 7
(the step multiplies the left side by 16 and the right side by 27). -/
theorem four_pow_lt_ratio_odd_aux : ∀ (f K : Nat), K ≤ f → 5 ≤ K → K % 2 = 1 →
    4 ^ K < 3 ^ ((3 * K - 1) / 2) := by
  intro f
  induction f with
  | zero => intro K hf hK _; omega
  | succ f ih =>
    intro K hf hK hodd
    by_cases h5 : K = 5
    · subst h5; decide
    · have hlt := ih (K - 2) (by omega) (by omega) (by omega)
      have hexp : (3 * K - 1) / 2 = (3 * (K - 2) - 1) / 2 + 3 := by omega
      have h3 : 3 ^ ((3 * K - 1) / 2) = 3 ^ ((3 * (K - 2) - 1) / 2) * 27 := by
        rw [hexp, Nat.pow_add]; rfl
      have h4p : 4 ^ K = 4 ^ (K - 2) * 16 := by
        rw [show K = (K - 2) + 2 from by omega, Nat.pow_add]; rfl
      rw [h3, h4p]
      omega

/-- AUXILIARY (step 2, even exponents): 4 ^ K < 3 ^ (3 K / 2 − 1) for even K ≥ 6, from 4 ^ 6 < 3 ^ 8. -/
theorem four_pow_lt_ratio_even_aux : ∀ (f K : Nat), K ≤ f → 6 ≤ K → K % 2 = 0 →
    4 ^ K < 3 ^ (3 * K / 2 - 1) := by
  intro f
  induction f with
  | zero => intro K hf hK _; omega
  | succ f ih =>
    intro K hf hK heven
    by_cases h6 : K = 6
    · subst h6; decide
    · have hlt := ih (K - 2) (by omega) (by omega) (by omega)
      have hexp : 3 * K / 2 - 1 = (3 * (K - 2) / 2 - 1) + 3 := by omega
      have h3 : 3 ^ (3 * K / 2 - 1) = 3 ^ (3 * (K - 2) / 2 - 1) * 27 := by
        rw [hexp, Nat.pow_add]; rfl
      have h4p : 4 ^ K = 4 ^ (K - 2) * 16 := by
        rw [show K = (K - 2) + 2 from by omega, Nat.pow_add]; rfl
      rw [h3, h4p]
      omega

/-- For odd K ≥ 5, 4 ^ K < 3 ^ ((3 K − 1) / 2). -/
theorem four_pow_lt_ratio_odd (K : Nat) (hK : 5 ≤ K) (hodd : K % 2 = 1) :
    4 ^ K < 3 ^ ((3 * K - 1) / 2) :=
  four_pow_lt_ratio_odd_aux K K (Nat.le_refl K) hK hodd

/-- For even K ≥ 6, 4 ^ K < 3 ^ (3 K / 2 − 1). -/
theorem four_pow_lt_ratio_even (K : Nat) (hK : 6 ≤ K) (heven : K % 2 = 0) :
    4 ^ K < 3 ^ (3 * K / 2 - 1) :=
  four_pow_lt_ratio_even_aux K K (Nat.le_refl K) hK heven

/-- For odd K ≥ 5, 4 ^ K has at most (3 K − 1) / 2 ternary digits. -/
theorem digits_four_pow_ratio_odd (K : Nat) (hK : 5 ≤ K) (hodd : K % 2 = 1) :
    R4A.D (4 ^ K) ≤ (3 * K - 1) / 2 :=
  R4A.digits_least (4 ^ K) ((3 * K - 1) / 2) (four_pow_lt_ratio_odd K hK hodd)

/-- For even K ≥ 6, 4 ^ K has at most 3 K / 2 − 1 ternary digits. -/
theorem digits_four_pow_ratio_even (K : Nat) (hK : 6 ≤ K) (heven : K % 2 = 0) :
    R4A.D (4 ^ K) ≤ 3 * K / 2 - 1 :=
  R4A.digits_least (4 ^ K) (3 * K / 2 - 1) (four_pow_lt_ratio_even K hK heven)

/-- 3 ^ n < 4 ^ n for n ≥ 1 (by induction on n). -/
theorem three_pow_lt_four_pow : ∀ (f n : Nat), n ≤ f → 1 ≤ n → 3 ^ n < 4 ^ n := by
  intro f
  induction f with
  | zero => intro n hf hn; omega
  | succ f ih =>
    intro n hf hn
    by_cases h1 : n = 1
    · subst h1; decide
    · have hlt := ih (n - 1) (by omega) (by omega)
      have hpos : 0 < 4 ^ (n - 1) := Nat.pow_pos (by decide)
      have h3 : 3 ^ n = 3 ^ (n - 1) * 3 := by
        rw [show n = (n - 1) + 1 from by omega, Nat.pow_add]; rfl
      have h4 : 4 ^ n = 4 ^ (n - 1) * 4 := by
        rw [show n = (n - 1) + 1 from by omega, Nat.pow_add]; rfl
      rw [h3, h4]
      omega

/-- 3 ^ n < 4 ^ n for n ≥ 1. -/
theorem three_lt_four_pow (n : Nat) (hn : 1 ≤ n) : 3 ^ n < 4 ^ n :=
  three_pow_lt_four_pow n n (Nat.le_refl n) hn

/-- THE TRIVIAL VALUATION BOUND: for every positive x, v2 x < 2 · D x (2 ^ v2 x ≤ x < 3 ^ D x < 4 ^ D x).
A shadow needs v2 (4 ^ K) = 2 K against D (4 ^ K) ≈ 1.262 K, so any provable improvement of this
bound with slope below 2 would restrict the shadows. -/
theorem v2_lt_two_digits (x : Nat) (hx : 1 ≤ x) : v2 x < 2 * R4A.D x := by
  have h1 : 2 ^ v2 x ≤ x := Nat.le_of_dvd hx (two_pow_v2_dvd x hx)
  have h2 : x < 3 ^ R4A.D x := R4A.lt_three_pow_digits x
  have h3 : 3 ^ R4A.D x < 4 ^ R4A.D x := three_lt_four_pow _ (R4A.digits_pos x hx)
  have h5 : 4 ^ R4A.D x = 2 ^ (2 * R4A.D x) := (R1D.two_pow_two_mul (R4A.D x)).symm
  by_contra hcon
  have hle : 2 * R4A.D x ≤ v2 x := by omega
  have h4 : 2 ^ (2 * R4A.D x) ≤ 2 ^ v2 x := Nat.le_of_dvd (two_pow_pos _) (Nat.pow_dvd_pow 2 hle)
  omega

/-! ### 4. The pairing law and the exponent lifting at 2 -/

/-- The valuation of 4 is 2. -/
theorem v2_four : v2 4 = 2 := v2_eq_of_dvd_of_odd (m := 2) (by decide) (by decide)

/-- THE PAIRING LAW: two adjacent digits 1 form 4 · 3 ^ i, whose valuation is 2, for every i. -/
theorem pair_law (i : Nat) : v2 (3 ^ i + 3 ^ (i + 1)) = 2 := by
  have h1 : 3 ^ i + 3 ^ (i + 1) = 4 * 3 ^ i := by
    have hp : 3 ^ (i + 1) = 3 ^ i * 3 := Nat.pow_succ 3 i
    rw [hp]
    nring
  have hv : v2 (3 ^ i + 3 ^ (i + 1)) = 2 + 0 := by
    rw [h1, v2_mul (by decide : (1 : Nat) ≤ 4) (Nat.one_le_pow _ 3 (by decide)), v2_four,
      v2_three_pow i]
  omega

/-- REFUTED FORM: v2 (3 ^ i + 3 ^ (i + 1)) = i + 2 is false. The smallest counterexample is i = 1:
3 + 9 = 12 has valuation 2 (`pair_law`), not 3. -/
theorem pair_law_refuted : ¬ (∀ i, v2 (3 ^ i + 3 ^ (i + 1)) = i + 2) := by
  intro h
  have h12 : v2 12 = 2 := v2_eq_of_dvd_of_odd (m := 2) (by decide) (by decide)
  have hval : (3 ^ 1 + 3 ^ (1 + 1) : Nat) = 12 := by decide
  have h3 := h 1
  rw [hval, h12] at h3
  omega

/-- A RECEIPT OF THE LANE IN 2-ADIC FORM: 256 = 4 ^ 4 is the smallest quiet power of 4 beyond 4 and
has valuation 8 (it is 2 ^ 8). -/
theorem v2_256 : v2 256 = 8 := v2_eq_of_dvd_of_odd (m := 8) (by decide) (by decide)

/-! ### 5. The candidate linear laws and the gate -/

/-- THE CANDIDATE LINEAR LAW (not proved): for every quiet x ≥ 1, v2 x ≤ D x + 2. Exact arithmetic
(`../scripts/r8a_check.py`): no counterexample among the quiet numbers below 3 ^ 16 (the research
script pushes this to 3 ^ 22); the maximum of v2 x − D x is 2, attained at x = 256 = 100111₃. -/
def TwoadicLaw : Prop := ∀ x, quiet x → 1 ≤ x → v2 x ≤ R4A.D x + 2

/-- THE GATE FROM THE LINEAR LAW. A shadow K ≥ 5 would have v2 (4 ^ K) = 2 K ≤ D (4 ^ K) + 2 ≤
(2 K − 3) + 2, a contradiction (`digits_four_pow_lt_three`). -/
theorem gate_of_twoadic_law (h : TwoadicLaw) : R1D.Gate := by
  intro K hK5 hq
  have hK : 1 ≤ K := by omega
  have hq' : quiet (4 ^ K) := (quiet_iff_r1d _).mpr hq
  have hlaw := h (4 ^ K) hq' (Nat.one_le_pow _ 4 (by decide))
  have hv := v2_four_pow K
  have hD := digits_four_pow_lt_three K hK5
  omega

/-- THE CANDIDATE RATIO LAW (not proved): for every quiet x ≥ 1, 3 · v2 x ≤ 4 · D x, i.e.
v2 x ≤ (4 / 3) · D x. Exact arithmetic: no counterexample below 3 ^ 22; the law is attained at
x = 256 (3 · 8 = 4 · 6). A shadow needs 2 K ≤ (4 / 3) · D (4 ^ K) with D (4 ^ K) ≤ 1.5 K, so the law
excludes every shadow. -/
def TwoadicRatio : Prop := ∀ x, quiet x → 1 ≤ x → 3 * v2 x ≤ 4 * R4A.D x

/-- THE GATE FROM THE RATIO LAW. For odd K ≥ 5, D (4 ^ K) ≤ (3 K − 1) / 2 gives
4 · D (4 ^ K) ≤ 6 K − 2 < 3 · v2 (4 ^ K) = 6 K; for even K ≥ 6, D (4 ^ K) ≤ 3 K / 2 − 1 gives
4 · D (4 ^ K) ≤ 6 K − 4 < 6 K. -/
theorem gate_of_twoadic_ratio (h : TwoadicRatio) : R1D.Gate := by
  intro K hK5 hq
  have hq' : quiet (4 ^ K) := (quiet_iff_r1d _).mpr hq
  have hlaw := h (4 ^ K) hq' (Nat.one_le_pow _ 4 (by decide))
  have hv := v2_four_pow K
  by_cases hodd : K % 2 = 1
  · have hD := digits_four_pow_ratio_odd K hK5 hodd
    omega
  · have hK6 : 6 ≤ K := by omega
    have hD := digits_four_pow_ratio_even K hK6 hodd
    omega

/-! ### Audit: axioms of every theorem in this file -/

#print axioms two_pow_pos
#print axioms two_pow_mod_two
#print axioms three_pow_mod_two
#print axioms three_pow_mod_four
#print axioms three_pow_odd_mod_four
#print axioms three_pow_mod_eight
#print axioms three_pow_odd_mod_eight
#print axioms mod_two_eq_one
#print axioms v2_of_dvd
#print axioms v2_of_not_dvd
#print axioms v2_eq_zero_of_not_dvd
#print axioms v2_spec_aux
#print axioms v2_spec
#print axioms two_pow_v2_dvd
#print axioms two_pow_dvd_of_le
#print axioms v2_eq_of_dvd_of_odd
#print axioms v2_le_of_dvd
#print axioms v2_eq_zero_of_odd
#print axioms v2_two_mul
#print axioms v2_two_pow
#print axioms v2_mul
#print axioms v2_three_pow
#print axioms quiet_iff_r1d
#print axioms v2_four_pow
#print axioms shadow_twoadic
#print axioms four_pow_lt
#print axioms digits_four_pow_le
#print axioms four_pow_gt_aux
#print axioms four_pow_gt
#print axioms digits_four_pow_gt
#print axioms four_pow_lt_three_aux
#print axioms four_pow_lt_three
#print axioms digits_four_pow_lt_three
#print axioms four_pow_lt_ratio_odd_aux
#print axioms four_pow_lt_ratio_even_aux
#print axioms four_pow_lt_ratio_odd
#print axioms four_pow_lt_ratio_even
#print axioms digits_four_pow_ratio_odd
#print axioms digits_four_pow_ratio_even
#print axioms three_pow_lt_four_pow
#print axioms three_lt_four_pow
#print axioms v2_lt_two_digits
#print axioms v2_four
#print axioms pair_law
#print axioms pair_law_refuted
#print axioms v2_256
#print axioms gate_of_twoadic_law
#print axioms gate_of_twoadic_ratio

end R8A
