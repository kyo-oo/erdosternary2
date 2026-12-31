/-
r8a_twoadic.lean — SELECTOR ROUND r8a — THE 2-ADIC VALUATION OF QUIET NUMBERS: THE SHADOW RATIO, THE
DIGIT-COUNT BOUNDS AND THE RUN LAW (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1c_tree_gate`, `r1d_statement`, `r4a_kill`,
`r4b_phi`, `r5a_tiling`). No placeholders, no new axioms, no kernel-bypass tactics, no options
(`exponentiation.threshold` keeps its default 256: every kernel evaluation is on a closed numeral
below 3 ^ 8).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed. `quiet x`: no ternary digit
of x equals 2. A shadow is an integer K ≥ 5 with quiet (4 ^ K); the gate is `R1D.Gate`. A shadow is a
quiet multiple of 2 ^ (2 K) with at most 2 K ternary digits (the true count is about 1.262 K), so the
ratio (2-adic valuation) / (digit count) of a shadow would be 2 / 1.262 = 1.585, close to the trivial
bound v2 x < 2 · D x that holds for every positive x.

Contents.
  1. `v2`, the 2-adic valuation by recursion on divisibility by 2 (`v2_spec`: n = 2 ^ v2 n · m with
     m odd, the mirror of `v3_spec`), with its laws: the characterisation `v2_eq_of_dvd_of_odd`,
     `v2_le_of_dvd`, `two_pow_dvd_of_le`, `v2_eq_zero_of_odd`, `v2_two_mul`, `v2_two_pow`,
     `v2_mul`, `v2_three_pow`, `v2_four_pow`, `v2_le_half`.
  2. The shadow ratio `shadow_twoadic` and the digit-count bounds: `digits_four_pow_le`
     (D (4 ^ K) ≤ 2 K), the lower bound `four_pow_gt` (3 ^ (5 K / 4) < 4 ^ K, by induction in steps
     of 4 from 3 ^ 5 = 243 < 256 = 4 ^ 4), `digits_four_pow_gt`, `four_pow_lt_three` (4 ^ K < 3 ^ (2 K − 3)
     for K ≥ 5), the parity bounds `four_pow_lt_ratio_odd`, `four_pow_lt_ratio_even`, and the trivial
     valuation bound `v2_lt_two_digits` (v2 x < 2 · D x).
  3. The pairing law `pair_law` (v2 (3 ^ i + 3 ^ (i + 1)) = 2).
  4. The two candidate linear laws of the data seat, `TwoadicLaw` (v2 x ≤ D x + 2) and `TwoadicRatio`
     (3 · v2 x ≤ 4 · D x), not proved, and the gate from each of them (`gate_of_twoadic_law`,
     `gate_of_twoadic_ratio`).
  5. Blocks of digits 1 (`run L`, the geometric sum 1 + 3 + … + 3 ^ (L − 1)) and their valuations
     `rho L = v2 (run L)`: `run_two_mul`, `rho_odd : rho (2 j + 1) = 0`, `rho_even : rho (2 j) = 1 + v2 (2 j)`
     (lifting the exponent at 2), `dyadic_run`, `three_pow_two_pow_sub_one`
     (v2 (3 ^ (2 ^ k) − 1) = k + 2), `two_pow_dvd_three_pow_sub_one` and the period `three_pow_period`
     of 3 modulo 2 ^ (k + 2).
  6. The decomposition of a digit string into maximal blocks (`rval`, with `R5A.runsFrom`) and the
     block congruence `rval_div_mod`: if every block has valuation at least m, the odd part of the
     value has the parity of the number of blocks of valuation m.
  7. The valuation of a quiet number from its blocks (`runsOf x`): `quiet_two_pow_dvd_of_runs`,
     `quiet_v2_ge` (the valuation is at least the least block valuation), `quiet_div_mod_of_runs`,
     `quiet_v2_eq_of_runs` (exact when the least valuation is attained by an odd number of blocks),
     `quiet_parity`, and `shadow_cancellation`: a quiet 4 ^ K with K ≥ 2 has at least two blocks of
     least valuation, so `shadow_not_single_run`; the receipts `runs_256`, `rho_four`.

Research result (exact arithmetic, `../scripts/r8a_research.py`, all quiet numbers below 3 ^ 22): the
maximum of v2 over the quiet cores with n' digits is 8 at n' = 6 (256 = 4 ^ 4), 16 at n' = 15
(85 · 4 ^ 8) and 19 at n' = 22; the maximum ratio v2 / n' is 1.333 at n' = 6 and decreases to 0.864 at
n' = 22, far below the 1.585 a shadow needs. The low-bit structure shows an EXCESS of multiples of
2 ^ m for small m (the pairing 3 ^ i + 3 ^ (i + 1) = 4 · 3 ^ i: the fraction of quiet strings of length
22 with value 0 modulo 4 is 1.001 times the random rate 2 ^ −2) and the random rate for m ≥ 8 (0.999
at m = 8, 1.004 at m = 10). No systematic deficit, hence no provable obstruction from the low bits.
The block law explains the large valuations: the two record holders 256 = 100111₃ (blocks of lengths
3 and 1, both of valuation 0) and 85 · 4 ^ 8 = 101111000101001₃ (four blocks of length 1 and one of
length 4) owe their valuations 8 and 16 entirely to the cancellation between blocks of valuation 0
(`shadow_cancellation` makes this cancellation necessary for every shadow). The sharpest linear laws
in the data are v2 x ≤ D x + 2 and 3 · v2 x ≤ 4 · D x, both attained at x = 256 (8 = 6 + 2 = 4 · 6 / 3);
each of them implies the gate (part 4), so neither can be expected to be easy: the random model
(2 ^ n' strings, each a multiple of 2 ^ m with probability 2 ^ −m) predicts v2 ≤ D x + 2 to fail for
infinitely many quiet x and 3 · v2 x ≤ 4 · D x to fail only finitely often. No provable 2-adic
obstruction was found.

Refuted statements (exact arithmetic, `../scripts/r8a_check.py`; smallest counterexamples):
  * v2 (3 ^ i + 3 ^ (i + 1)) = i + 2 — false for i = 1 (3 + 9 = 12 has valuation 2, not 3)
    (`pair_law_refuted`). The true law is `pair_law`.
  * "v2 x = m implies that every block of x has valuation at least m" — false for x = 10 = 101₃
    (v2 = 1, both blocks have length 1 and valuation 0; no smaller quiet x is a counterexample)
    (`quiet_v2_converse_refuted`). The exact statement is one-directional (`quiet_v2_eq_of_runs`).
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
theorem two_pow_v2_dvd (n : Nat) (hn : 1 ≤ n) : 2 ^ v2 n ∣ n := ⟨_, (v2_spec n hn).1⟩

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
  refine Classical.byContradiction fun hcon => ?_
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
  v2_eq_zero_of_not_dvd hx (fun hd => h ((Nat.dvd_iff_mod_eq_zero).mp hd))

/-- Doubling raises the valuation by one. -/
theorem v2_two_mul {n : Nat} (hn : 1 ≤ n) : v2 (2 * n) = v2 n + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * n = k + 1 := ⟨2 * n - 1, by omega⟩
  have hd : (k + 1) % 2 = 0 := by
    rw [← hk, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
  have hq : (k + 1) / 2 = n := by
    rw [← hk]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < 2)
  rw [hk, v2_of_dvd hd, hq]

/-- The valuation of a power of 2 is its exponent. -/
theorem v2_two_pow (k : Nat) : v2 (2 ^ k) = k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero]
    exact v2_eq_zero_of_not_dvd (by decide) (by decide)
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
  have hdvd : 2 ^ (v2 a + v2 b) ∣ a * b := ⟨_, heq⟩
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
    v2 (4 ^ K) = 2 * K ∧ 4 ^ K < 3 ^ (2 * K) := by
  have _hq := hq
  exact ⟨v2_four_pow K, R1C.four_pow_lt K hK⟩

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
        rw [hexp, Nat.pow_add]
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
  refine Classical.byContradiction fun hcon => ?_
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
        rw [hexp, Nat.pow_add]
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
        rw [hexp, Nat.pow_add]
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
        rw [hexp, Nat.pow_add]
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
  refine Classical.byContradiction fun hcon => ?_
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
    have heven : K % 2 = 0 := by omega
    have hD := digits_four_pow_ratio_even K hK6 heven
    omega

/-! ### 6. Runs of digits 1: their value and their 2-adic valuation -/

/-- The value of a block of L digits 1 in the lowest columns: run L = 1 + 3 + … + 3 ^ (L − 1). -/
def run : Nat → Nat
  | 0 => 0
  | L + 1 => 3 ^ L + run L

theorem run_zero : run 0 = 0 := rfl

theorem run_one : run 1 = 1 := rfl

theorem run_succ (L : Nat) : run (L + 1) = 3 ^ L + run L := rfl

/-- The geometric sum: 2 · run L + 1 = 3 ^ L. -/
theorem run_spec (L : Nat) : 2 * run L + 1 = 3 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    rw [run_succ, Nat.pow_succ]
    omega

/-- A nonempty block has a positive value. -/
theorem run_pos {L : Nat} (hL : 1 ≤ L) : 1 ≤ run L := by
  have h := run_spec L
  have h3 : 3 ≤ 3 ^ L := by
    calc 3 = 3 ^ 1 := (Nat.pow_one 3).symm
      _ ≤ 3 ^ L := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hL
  omega

/-- A block over a shifted range splits: run (a + b) = run a + 3 ^ a · run b. -/
theorem run_add (a : Nat) : ∀ b, run (a + b) = run a + 3 ^ a * run b := by
  intro b
  induction b with
  | zero => rw [Nat.add_zero, run_zero, Nat.mul_zero, Nat.add_zero]
  | succ b ih =>
    rw [Nat.add_succ, run_succ, run_succ, Nat.pow_add, ih]
    nring

/-- The half unit hlf j = (3 ^ j + 1) / 2. -/
def hlf (j : Nat) : Nat := (3 ^ j + 1) / 2

/-- 2 · hlf j = 3 ^ j + 1. -/
theorem hlf_spec (j : Nat) : 2 * hlf j = 3 ^ j + 1 := by
  have h := Nat.div_add_mod (3 ^ j + 1) 2
  have h2 := three_pow_mod_two j
  unfold hlf
  omega

theorem hlf_pos (j : Nat) : 1 ≤ hlf j := by
  have h := hlf_spec j
  have h3 : 1 ≤ 3 ^ j := Nat.one_le_pow _ 3 (by decide)
  omega

/-- For an odd j the half unit is 2 modulo 4 (3 ^ j ≡ 3 (mod 8)). -/
theorem hlf_odd_mod_four (i : Nat) : hlf (2 * i + 1) % 4 = 2 := by
  have h := three_pow_odd_mod_eight i
  unfold hlf
  omega

/-- For an even j the half unit is odd (3 ^ j ≡ 1 (mod 8)). -/
theorem hlf_even_mod_two (i : Nat) : hlf (2 * i) % 2 = 1 := by
  have h := three_pow_mod_eight i
  unfold hlf
  omega

/-- The factorisation of a block of even length: run (2 j) = 2 · run j · hlf j. -/
theorem run_two_mul (j : Nat) : run (2 * j) = 2 * run j * hlf j := by
  have h1 : run (2 * j) = run j + 3 ^ j * run j := by
    rw [Nat.two_mul, run_add]
  have h2 : run j + 3 ^ j * run j = run j * (3 ^ j + 1) := by nring
  have h3 : run j * (3 ^ j + 1) = run j * (2 * hlf j) := by rw [hlf_spec j]
  have h4 : run j * (2 * hlf j) = 2 * run j * hlf j := by nring
  rw [h1, h2, h3, h4]

/-- The 2-adic valuation of a block of L digits 1. -/
def rho (L : Nat) : Nat := v2 (run L)

/-- AN ODD BLOCK HAS VALUATION 0: 3 ^ (2 j + 1) ≡ 3 (mod 4), so run (2 j + 1) = (3 ^ (2 j + 1) − 1) / 2
is odd. -/
theorem rho_odd (j : Nat) : rho (2 * j + 1) = 0 := by
  unfold rho
  apply v2_eq_zero_of_odd (run_pos (by omega))
  have h := three_pow_odd_mod_four j
  have hs := run_spec (2 * j + 1)
  omega

/-- LIFTING THE EXPONENT AT 2, BLOCK FORM: a block of 2 j digits 1 (j ≥ 1) has valuation
1 + v2 (2 j). (run (2 j) = 2 · run j · hlf j; an odd j contributes 0 + 1, an even j contributes
(1 + v2 j) + 0.) -/
theorem rho_even : ∀ (f j : Nat), j ≤ f → 1 ≤ j → rho (2 * j) = 1 + v2 (2 * j) := by
  intro f
  induction f with
  | zero => intro j hf hj; omega
  | succ f ih =>
    intro j hf hj
    have hf2 : run (2 * j) = 2 * run j * hlf j := run_two_mul j
    have hrj : 1 ≤ run j := run_pos hj
    have hbj : 1 ≤ hlf j := hlf_pos j
    have hv : v2 (run (2 * j)) = v2 (2 * run j) + v2 (hlf j) := by
      rw [hf2, v2_mul (by omega) hbj]
    have hv3 : v2 (2 * run j) = rho j + 1 := by
      show v2 (2 * run j) = v2 (run j) + 1
      exact v2_two_mul hrj
    have hv2 : v2 (2 * j) = v2 j + 1 := v2_two_mul hj
    by_cases hodd : j % 2 = 1
    · obtain ⟨i, hi⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
      have hv2j : v2 j = 0 := v2_eq_zero_of_odd hj (by omega)
      have hrho : rho j = 0 := by
        rw [hi]
        exact rho_odd i
      have hb : v2 (hlf j) = 1 := by
        apply v2_eq_of_dvd_of_odd (m := 1)
        · rw [hi, Nat.pow_one]
          have h := hlf_odd_mod_four i
          exact ⟨hlf (2 * i + 1) / 2, by omega⟩
        · rw [hi, Nat.pow_one]
          have h := hlf_odd_mod_four i
          omega
      show v2 (run (2 * j)) = 1 + v2 (2 * j)
      rw [hv, hv3, hrho, hb, hv2, hv2j] <;> omega
    · obtain ⟨i, hi⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
      have hi1 : 1 ≤ i := by omega
      have hrho : rho j = 1 + v2 j := by
        rw [hi]
        exact ih i (by omega) hi1
      have hb : v2 (hlf j) = 0 := by
        apply v2_eq_zero_of_odd (hlf_pos j)
        rw [hi]
        have h := hlf_even_mod_two i
        omega
      show v2 (run (2 * j)) = 1 + v2 (2 * j)
      rw [hv, hv3, hrho, hb, hv2] <;> omega

/-- The valuation of a block of 2 ^ k digits 1 is k + 1 (k ≥ 1). -/
theorem dyadic_run (k : Nat) (hk : 1 ≤ k) : rho (2 ^ k) = k + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h : 2 ^ j * 2 = 2 * 2 ^ j := by nring
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ 2 (by decide)
  rw [Nat.pow_succ, h, rho_even (2 ^ j) (2 ^ j) (Nat.le_refl _) h1, v2_two_mul h1, v2_two_pow j]
  omega

/-- LIFTING THE EXPONENT AT 2: v2 (3 ^ (2 ^ k) − 1) = k + 2 for k ≥ 1 (3 ^ (2 ^ k) − 1 = 2 · run (2 ^ k)
and the block of 2 ^ k digits 1 has valuation k + 1). -/
theorem three_pow_two_pow_sub_one (k : Nat) (hk : 1 ≤ k) : v2 (3 ^ (2 ^ k) - 1) = k + 2 := by
  have hs := run_spec (2 ^ k)
  have hpos : 1 ≤ 3 ^ (2 ^ k) := Nat.one_le_pow _ 3 (by decide)
  have h1 : 3 ^ (2 ^ k) - 1 = 2 * run (2 ^ k) := by omega
  have h2 : v2 (2 * run (2 ^ k)) = v2 (run (2 ^ k)) + 1 :=
    v2_two_mul (run_pos (Nat.one_le_pow _ 2 (by decide)))
  have hd : v2 (run (2 ^ k)) = k + 1 := dyadic_run k hk
  rw [h1, h2, hd] <;> omega

/-- 2 ^ (k + 2) divides 3 ^ (2 ^ k) − 1 (k ≥ 1): the order of 3 modulo 2 ^ (k + 2) divides 2 ^ k. -/
theorem two_pow_dvd_three_pow_sub_one (k : Nat) (hk : 1 ≤ k) : 2 ^ (k + 2) ∣ 3 ^ (2 ^ k) - 1 := by
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  have hge : 9 ≤ 3 ^ (2 ^ k) := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) h2
  have hv := three_pow_two_pow_sub_one k hk
  exact two_pow_dvd_of_le (n := 3 ^ (2 ^ k) - 1) (by omega) (by omega)

/-- THE PERIOD OF 3 MODULO THE POWERS OF 2: 3 ^ (i + 2 ^ k) ≡ 3 ^ i (mod 2 ^ (k + 2)) for k ≥ 1. So the
residue of a quiet number modulo 2 ^ (k + 2) depends on its digits only through the numbers of digits
1 in the residue classes of the columns modulo 2 ^ k. -/
theorem three_pow_period (i k : Nat) (hk : 1 ≤ k) :
    3 ^ (i + 2 ^ k) % 2 ^ (k + 2) = 3 ^ i % 2 ^ (k + 2) := by
  obtain ⟨c, hc⟩ := two_pow_dvd_three_pow_sub_one k hk
  have hpos : 1 ≤ 3 ^ (2 ^ k) := Nat.one_le_pow _ 3 (by decide)
  have hc1 : 3 ^ (2 ^ k) = 2 ^ (k + 2) * c + 1 := by omega
  have h1 : 3 ^ (i + 2 ^ k) = 3 ^ i + 2 ^ (k + 2) * (c * 3 ^ i) := by
    rw [Nat.pow_add, hc1]
    nring
  rw [h1, Nat.add_mul_mod_self_left]

/-! ### 7. The decomposition of a digit string into blocks -/

/-- Every entry L of the list has valuation at least m. -/
def AllGE (m : Nat) (l : List Nat) : Prop := ∀ L, L ∈ l → m ≤ rho L

/-- The number of entries L of the list with valuation m. -/
def countEq (m : Nat) (l : List Nat) : Nat := (l.filter (fun L => decide (rho L = m))).length

theorem countEq_nil (m : Nat) : countEq m [] = 0 := rfl

theorem countEq_cons_eq (m L : Nat) (l : List Nat) (h : rho L = m) :
    countEq m (L :: l) = countEq m l + 1 := by
  unfold countEq
  rw [List.filter_cons, if_pos (decide_eq_true h), List.length_cons]

theorem countEq_cons_ne (m L : Nat) (l : List Nat) (h : rho L ≠ m) :
    countEq m (L :: l) = countEq m l := by
  unfold countEq
  rw [List.filter_cons, if_neg (fun hc => h (of_decide_eq_true hc))]

/-- An entry of valuation m makes the count positive. -/
theorem countEq_pos_of_mem {m : Nat} {l : List Nat} {L : Nat} (hL : L ∈ l) (h : rho L = m) :
    1 ≤ countEq m l := by
  have hmem : L ∈ l.filter (fun L => decide (rho L = m)) := List.mem_filter.mpr ⟨hL, decide_eq_true h⟩
  have hlen := List.length_pos_of_mem hmem
  unfold countEq
  omega

/-- A block is divisible by the powers of 2 below its valuation. -/
theorem run_dvd {L m : Nat} (h : m ≤ rho L) : 2 ^ m ∣ run L := by
  cases L with
  | zero => rw [run_zero]; exact Nat.dvd_zero _
  | succ L => exact two_pow_dvd_of_le (run_pos (by omega)) h

/-- THE ODD PART OF A BLOCK (L ≥ 1): run L / 2 ^ m is odd exactly when rho L = m, and even when
rho L > m. -/
theorem run_div_mod {L m : Nat} (hL : 1 ≤ L) (h : m ≤ rho L) :
    (run L / 2 ^ m) % 2 = (if rho L = m then 1 else 0) := by
  have hrp : 1 ≤ run L := run_pos hL
  obtain ⟨h1, h2⟩ := v2_spec (run L) hrp
  by_cases heq : rho L = m
  · rw [if_pos heq]
    have hdiv : run L / 2 ^ m = run L / 2 ^ rho L := by rw [heq]
    rw [hdiv]
    exact mod_two_eq_one h2
  · rw [if_neg heq]
    have hlt : m < rho L := by omega
    have hpow : 2 ^ rho L = 2 ^ m * 2 ^ (rho L - m) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hN' : run L = 2 ^ m * (2 ^ (rho L - m) * (run L / 2 ^ rho L)) := by
      calc run L = 2 ^ rho L * (run L / 2 ^ rho L) := h1
        _ = (2 ^ m * 2 ^ (rho L - m)) * (run L / 2 ^ rho L) := by rw [hpow]
        _ = 2 ^ m * (2 ^ (rho L - m) * (run L / 2 ^ rho L)) := by nring
    have hdiv : run L / 2 ^ m = 2 ^ (rho L - m) * (run L / 2 ^ rho L) :=
      Nat.div_eq_of_eq_mul_right (two_pow_pos m) hN'
    rw [hdiv, Nat.mul_mod, two_pow_mod_two (by omega), Nat.zero_mul, Nat.zero_mod]

/-- Divisibility is preserved by multiplication on the left (with the quotient made explicit). -/
theorem dvd_mul_left (a : Nat) {x m : Nat} (h : 2 ^ m ∣ x) : 2 ^ m ∣ a * x :=
  ⟨a * (x / 2 ^ m), by
    calc a * x = a * (2 ^ m * (x / 2 ^ m)) := by rw [Nat.mul_div_cancel' h]
      _ = 2 ^ m * (a * (x / 2 ^ m)) := by nring⟩

/-- Dividing a multiple on the left. -/
theorem div_of_dvd {x a m : Nat} (h : 2 ^ m ∣ x) : (a * x) / 2 ^ m = a * (x / 2 ^ m) := by
  have heq : a * x = 2 ^ m * (a * (x / 2 ^ m)) := by
    calc a * x = a * (2 ^ m * (x / 2 ^ m)) := by rw [Nat.mul_div_cancel' h]
      _ = 2 ^ m * (a * (x / 2 ^ m)) := by nring
  exact Nat.div_eq_of_eq_mul_right (two_pow_pos m) heq

/-- Dividing a sum of two multiples. -/
theorem div_add_of_dvd {a b m : Nat} (ha : 2 ^ m ∣ a) (hb : 2 ^ m ∣ b) :
    (a + b) / 2 ^ m = a / 2 ^ m + b / 2 ^ m := by
  have heq : a + b = 2 ^ m * (a / 2 ^ m + b / 2 ^ m) := by
    calc a + b = 2 ^ m * (a / 2 ^ m) + 2 ^ m * (b / 2 ^ m) := by
          rw [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]
      _ = 2 ^ m * (a / 2 ^ m + b / 2 ^ m) := by nring
  exact Nat.div_eq_of_eq_mul_right (two_pow_pos m) heq

/-- The value of a Boolean digit string w (least significant first) preceded by a pending block of c
digits 1 occupying the lowest c columns of w: `rval 0 w` is the value `R4B.bval w` of the string; the
pending block is recorded when a digit 0 closes it and at the end of the string. -/
def rval : Nat → List Bool → Nat
  | 0, [] => 0
  | c + 1, [] => run (c + 1)
  | 0, false :: t => 3 * rval 0 t
  | 0, true :: t => rval 1 t
  | c + 1, false :: t => run (c + 1) + 3 ^ (c + 1 + 1) * rval 0 t
  | c + 1, true :: t => rval (c + 1 + 1) t

theorem rval_zero_nil : rval 0 [] = 0 := rfl

theorem rval_succ_nil (c : Nat) : rval (c + 1) [] = run (c + 1) := rfl

theorem rval_zero_false (t : List Bool) : rval 0 (false :: t) = 3 * rval 0 t := rfl

theorem rval_zero_true (t : List Bool) : rval 0 (true :: t) = rval 1 t := rfl

theorem rval_succ_false (c : Nat) (t : List Bool) :
    rval (c + 1) (false :: t) = run (c + 1) + 3 ^ (c + 1 + 1) * rval 0 t := rfl

theorem rval_succ_true (c : Nat) (t : List Bool) : rval (c + 1) (true :: t) = rval (c + 1 + 1) t := rfl

/-- THE PENDING-BLOCK FORM OF THE VALUE: rval c w = run c + 3 ^ c · bval w (the pending block of c
digits 1 followed by the string w). -/
theorem rval_eq : ∀ (w : List Bool) (c : Nat), rval c w = run c + 3 ^ c * R4B.bval w := by
  intro w
  induction w with
  | nil =>
    intro c
    cases c with
    | zero => rfl
    | succ c => rfl
  | cons b t ih =>
    intro c
    cases c with
    | zero =>
      cases b with
      | false =>
        show 3 * rval 0 t = run 0 + 3 ^ 0 * (R4B.bit false + 3 * R4B.bval t)
        rw [ih 0]
        simp only [run_zero, Nat.pow_zero, R4B.bit_false]
        nring
      | true =>
        show rval 1 t = run 0 + 3 ^ 0 * (R4B.bit true + 3 * R4B.bval t)
        rw [ih 1]
        simp only [run_one, run_zero, Nat.pow_zero, Nat.pow_one, R4B.bit_true]
        omega
    | succ c =>
      cases b with
      | false =>
        show run (c + 1) + 3 ^ (c + 1 + 1) * rval 0 t =
          run (c + 1) + 3 ^ (c + 1) * (R4B.bit false + 3 * R4B.bval t)
        rw [ih 0, Nat.pow_succ 3 (c + 1)]
        simp only [run_zero, Nat.pow_zero, R4B.bit_false]
        nring
      | true =>
        show rval (c + 1 + 1) t = run (c + 1) + 3 ^ (c + 1) * (R4B.bit true + 3 * R4B.bval t)
        rw [ih (c + 1 + 1), run_succ (c + 1), Nat.pow_succ 3 (c + 1), R4B.bit_true]
        nring

/-- The value of a string is its run decomposition without a pending block. -/
theorem bval_eq_rval (w : List Bool) : R4B.bval w = rval 0 w := by
  have h := rval_eq w 0
  rw [run_zero, Nat.pow_zero, Nat.zero_add, Nat.one_mul] at h
  exact h.symm

/-- LOWER BOUND, DIVISIBILITY FORM: if every block of the string with pending block c has valuation at
least m, then 2 ^ m divides its value. -/
theorem rval_dvd (m : Nat) : ∀ (w : List Bool) (c : Nat), AllGE m (R5A.runsFrom c w) → 2 ^ m ∣ rval c w := by
  intro w
  induction w with
  | nil =>
    intro c h
    cases c with
    | zero => rw [rval_zero_nil]; exact Nat.dvd_zero _
    | succ c =>
      rw [rval_succ_nil]
      have hm : m ≤ rho (c + 1) := h (c + 1) (List.mem_singleton.mpr rfl)
      exact run_dvd hm
  | cons b t ih =>
    intro c h
    cases c with
    | zero =>
      cases b with
      | false =>
        rw [rval_zero_false]
        exact dvd_mul_left 3 (ih 0 h)
      | true => exact ih 1 h
    | succ c =>
      cases b with
      | false =>
        rw [rval_succ_false]
        have h' : ∀ L, L ∈ (c + 1) :: R5A.runsFrom 0 t → m ≤ rho L := h
        have h1 : 2 ^ m ∣ run (c + 1) := run_dvd (h' (c + 1) List.mem_cons_self)
        have h2 : 2 ^ m ∣ 3 ^ (c + 1 + 1) * rval 0 t :=
          dvd_mul_left _ (ih 0 (fun L hL => h L (List.mem_cons_of_mem (c + 1) hL)))
        exact Nat.dvd_add h1 h2
      | true => exact ih (c + 1 + 1) h

/-- THE BLOCK CONGRUENCE: if every block of the string with pending block c has valuation at least m,
then the odd part (value / 2 ^ m) has the parity of the number of blocks of valuation m. -/
theorem rval_div_mod (m : Nat) : ∀ (w : List Bool) (c : Nat), AllGE m (R5A.runsFrom c w) →
    (rval c w / 2 ^ m) % 2 = countEq m (R5A.runsFrom c w) % 2 := by
  intro w
  induction w with
  | nil =>
    intro c h
    cases c with
    | zero =>
      rw [rval_zero_nil, R5A.runsFrom_zero_nil, countEq_nil, Nat.zero_div]
    | succ c =>
      rw [rval_succ_nil, R5A.runsFrom_succ_nil]
      have hm : m ≤ rho (c + 1) := h (c + 1) (List.mem_singleton.mpr rfl)
      have hrm := run_div_mod (show 1 ≤ c + 1 by omega) hm
      by_cases heq : rho (c + 1) = m
      · rw [hrm, if_pos heq, countEq_cons_eq m (c + 1) [] heq, countEq_nil] <;> omega
      · rw [hrm, if_neg heq, countEq_cons_ne m (c + 1) [] heq, countEq_nil] <;> omega
  | cons b t ih =>
    intro c h
    cases c with
    | zero =>
      cases b with
      | false =>
        rw [rval_zero_false, R5A.runsFrom_zero_false]
        have hd := rval_dvd m t 0 h
        rw [div_of_dvd hd, Nat.mul_mod]
        have h3 : (3 : Nat) % 2 = 1 := by decide
        rw [h3, Nat.one_mul, Nat.mod_mod]
        exact ih 0 h
      | true =>
        rw [rval_zero_true, R5A.runsFrom_zero_true]
        exact ih 1 h
    | succ c =>
      cases b with
      | false =>
        rw [rval_succ_false, R5A.runsFrom_succ_false]
        have h' : ∀ L, L ∈ (c + 1) :: R5A.runsFrom 0 t → m ≤ rho L := h
        have hm : m ≤ rho (c + 1) := h' (c + 1) List.mem_cons_self
        have h1 : 2 ^ m ∣ run (c + 1) := run_dvd hm
        have hd : 2 ^ m ∣ rval 0 t :=
          rval_dvd m t 0 (fun L hL => h L (List.mem_cons_of_mem (c + 1) hL))
        have h2 : 2 ^ m ∣ 3 ^ (c + 1 + 1) * rval 0 t := dvd_mul_left _ hd
        have hdiv : (run (c + 1) + 3 ^ (c + 1 + 1) * rval 0 t) / 2 ^ m
            = run (c + 1) / 2 ^ m + 3 ^ (c + 1 + 1) * (rval 0 t / 2 ^ m) := by
          rw [div_add_of_dvd h1 h2, div_of_dvd hd]
        rw [hdiv, Nat.add_mod, Nat.mul_mod, three_pow_mod_two (c + 1 + 1), Nat.one_mul, Nat.mod_mod]
        have hrm := run_div_mod (show 1 ≤ c + 1 by omega) hm
        have hcnt : (rval 0 t / 2 ^ m) % 2 = countEq m (R5A.runsFrom 0 t) % 2 :=
          ih 0 (fun L hL => h L (List.mem_cons_of_mem (c + 1) hL))
        by_cases heq : rho (c + 1) = m
        · rw [hrm, if_pos heq, countEq_cons_eq m (c + 1) (R5A.runsFrom 0 t) heq, hcnt]
          omega
        · rw [hrm, if_neg heq, countEq_cons_ne m (c + 1) (R5A.runsFrom 0 t) heq, hcnt]
          omega
      | true =>
        rw [rval_succ_true, R5A.runsFrom_succ_true]
        exact ih (c + 1 + 1) h

/-! ### 8. The 2-adic valuation of a quiet number from its blocks -/

/-- The maximal blocks of digits 1 of a positive integer x: the block lengths of its digit string
`R4B.bits x (R4A.D x)` (all the digits of x), as in `R5A.runsFrom`. -/
def runsOf (x : Nat) : List Nat := R5A.runsFrom 0 (R4B.bits x (R4A.D x))

/-- A quiet number below 3 ^ k is the value of its digit string. -/
theorem quiet_eq_bval (x k : Nat) (hx : x < 3 ^ k) (hq : quiet x) : R4B.bval (R4B.bits x k) = x := by
  have h := R4B.bval_bits k x (fun q hq' => hq q)
  rw [h, Nat.mod_eq_of_lt hx]

/-- A quiet number below 3 ^ k is the run decomposition of its digit string. -/
theorem quiet_eq_rval (x k : Nat) (hx : x < 3 ^ k) (hq : quiet x) : x = rval 0 (R4B.bits x k) :=
  (quiet_eq_bval x k hx hq).symm.trans (bval_eq_rval (R4B.bits x k))

/-- LOWER BOUND, DIVISIBILITY FORM: if every block of the quiet number x below 3 ^ k has valuation at
least m, then 2 ^ m divides x. -/
theorem quiet_two_pow_dvd (x k m : Nat) (hx : x < 3 ^ k) (hq : quiet x)
    (h : AllGE m (R5A.runsFrom 0 (R4B.bits x k))) : 2 ^ m ∣ x := by
  have hd : 2 ^ m ∣ rval 0 (R4B.bits x k) := rval_dvd m (R4B.bits x k) 0 h
  rw [← quiet_eq_rval x k hx hq] at hd
  exact hd

/-- THE RUN CONGRUENCE: for a quiet x below 3 ^ k whose blocks all have valuation at least m, the
odd part x / 2 ^ m has the parity of the number of blocks of valuation m. -/
theorem quiet_div_mod (x k m : Nat) (hx : x < 3 ^ k) (hq : quiet x)
    (h : AllGE m (R5A.runsFrom 0 (R4B.bits x k))) :
    (x / 2 ^ m) % 2 = countEq m (R5A.runsFrom 0 (R4B.bits x k)) % 2 := by
  have hcong : (rval 0 (R4B.bits x k) / 2 ^ m) % 2 = countEq m (R5A.runsFrom 0 (R4B.bits x k)) % 2 :=
    rval_div_mod m (R4B.bits x k) 0 h
  rw [← quiet_eq_rval x k hx hq] at hcong
  exact hcong

/-- EXACT VALUATION: if every block of the quiet x below 3 ^ k has valuation at least m and an odd
number of blocks have valuation m, then v2 x = m. (The converse fails: see `quiet_v2_converse_refuted`.) -/
theorem quiet_v2_eq (x k m : Nat) (hx : x < 3 ^ k) (hq : quiet x)
    (h : AllGE m (R5A.runsFrom 0 (R4B.bits x k)))
    (hodd : countEq m (R5A.runsFrom 0 (R4B.bits x k)) % 2 = 1) : v2 x = m := by
  apply v2_eq_of_dvd_of_odd (m := m)
  · exact quiet_two_pow_dvd x k m hx hq h
  · rw [quiet_div_mod x k m hx hq h, hodd]
    decide

/-- Lower bound with the digit count: if every block of the positive quiet x has valuation at least m,
then 2 ^ m ∣ x. -/
theorem quiet_two_pow_dvd_of_runs (x m : Nat) (hq : quiet x) (h : AllGE m (runsOf x)) :
    2 ^ m ∣ x :=
  quiet_two_pow_dvd x (R4A.D x) m (R4A.lt_three_pow_digits x) hq h

/-- THE VALUATION IS AT LEAST THE MINIMUM OF THE BLOCK VALUATIONS: for a positive quiet x, if every
block has valuation at least m then m ≤ v2 x. -/
theorem quiet_v2_ge (x m : Nat) (hx : 1 ≤ x) (hq : quiet x) (h : AllGE m (runsOf x)) : m ≤ v2 x :=
  v2_le_of_dvd hx (quiet_two_pow_dvd_of_runs x m hq h)

/-- THE RUN CONGRUENCE, DIGIT-COUNT FORM. -/
theorem quiet_div_mod_of_runs (x m : Nat) (hq : quiet x) (h : AllGE m (runsOf x)) :
    (x / 2 ^ m) % 2 = countEq m (runsOf x) % 2 :=
  quiet_div_mod x (R4A.D x) m (R4A.lt_three_pow_digits x) hq h

/-- EXACT VALUATION, DIGIT-COUNT FORM: if every block of the positive quiet x has valuation at least m
and an odd number of blocks have valuation m, then v2 x = m. -/
theorem quiet_v2_eq_of_runs (x m : Nat) (hq : quiet x) (h : AllGE m (runsOf x))
    (hodd : countEq m (runsOf x) % 2 = 1) : v2 x = m :=
  quiet_v2_eq x (R4A.D x) m (R4A.lt_three_pow_digits x) hq h hodd

/-- THE PARITY LAW: a quiet number is odd exactly when an odd number of its blocks have valuation 0
(that is, odd length). -/
theorem quiet_parity (x : Nat) (hq : quiet x) : x % 2 = countEq 0 (runsOf x) % 2 := by
  have h := quiet_div_mod_of_runs x 0 hq (fun L _ => Nat.zero_le _)
  rw [Nat.pow_zero, Nat.div_one] at h
  exact h

/-- REFUTED CONVERSE (x = 10 = 101 subscript 3): "v2 x = m implies that every block of x has valuation
at least m" is false. The valuation of 10 is 1 and both of its blocks have length 1, valuation 0. -/
theorem quiet_v2_converse_refuted :
    ¬ (∀ (x m : Nat), quiet x → 1 ≤ x → v2 x = m → AllGE m (runsOf x)) := by
  intro h
  have hq : quiet 10 := (quiet_iff_r1d 10).mpr (R1D.quiet_of_lt 10 4 (by decide) (by decide))
  have h10 : v2 10 = 1 := v2_eq_of_dvd_of_odd (m := 1) (by decide) (by decide)
  have hr : runsOf 10 = [1, 1] := by decide
  have hA : AllGE 1 (runsOf 10) := h 10 1 hq (by decide) h10
  have h1 : (1 : Nat) ≤ rho 1 := hA 1 (by rw [hr]; decide)
  have hr1 : rho 1 = 0 := by
    show v2 (run 1) = 0
    exact v2_eq_zero_of_odd (run_pos (by decide)) (by decide)
  omega

/-- Every block length is positive. -/
theorem mem_runsFrom_pos : ∀ (w : List Bool) (c L : Nat), L ∈ R5A.runsFrom c w → 1 ≤ L := by
  intro w
  induction w with
  | nil =>
    intro c L h
    cases c with
    | zero => rw [R5A.runsFrom_zero_nil] at h; cases h
    | succ c =>
      rw [R5A.runsFrom_succ_nil] at h
      rcases List.mem_singleton.mp h with rfl
      omega
  | cons b t ih =>
    intro c L h
    cases c with
    | zero =>
      cases b with
      | false => rw [R5A.runsFrom_zero_false] at h; exact ih 0 L h
      | true => rw [R5A.runsFrom_zero_true] at h; exact ih 1 L h
    | succ c =>
      cases b with
      | false =>
        rw [R5A.runsFrom_succ_false] at h
        rcases List.mem_cons.mp h with rfl | h'
        · omega
        · exact ih 0 L h'
      | true => rw [R5A.runsFrom_succ_true] at h; exact ih (c + 2) L h

/-- A block of a string with a pending block of c digits is at most c + (length of the string) long. -/
theorem mem_runsFrom_le_length : ∀ (w : List Bool) (c L : Nat), L ∈ R5A.runsFrom c w →
    L ≤ c + w.length := by
  intro w
  induction w with
  | nil =>
    intro c L h
    have hlen : ([] : List Bool).length = 0 := rfl
    cases c with
    | zero => rw [R5A.runsFrom_zero_nil] at h; cases h
    | succ c =>
      rw [R5A.runsFrom_succ_nil] at h
      rcases List.mem_singleton.mp h with rfl
      omega
  | cons b t ih =>
    intro c L h
    have hlen : (b :: t).length = t.length + 1 := rfl
    cases c with
    | zero =>
      cases b with
      | false =>
        rw [R5A.runsFrom_zero_false] at h
        have := ih 0 L h
        omega
      | true =>
        rw [R5A.runsFrom_zero_true] at h
        have := ih 1 L h
        omega
    | succ c =>
      cases b with
      | false =>
        rw [R5A.runsFrom_succ_false] at h
        rcases List.mem_cons.mp h with rfl | h'
        · omega
        · have := ih 0 L h'
          omega
      | true =>
        rw [R5A.runsFrom_succ_true] at h
        have := ih (c + 2) L h
        omega

/-- The blocks of a positive integer are positive and at most D x long. -/
theorem runsOf_mem_pos (x L : Nat) (hL : L ∈ runsOf x) : 1 ≤ L :=
  mem_runsFrom_pos (R4B.bits x (R4A.D x)) 0 L hL

theorem runsOf_mem_le (x L : Nat) (hL : L ∈ runsOf x) : L ≤ R4A.D x := by
  have h := mem_runsFrom_le_length (R4B.bits x (R4A.D x)) 0 L hL
  rw [R4B.bits_length] at h
  omega

/-- v2 n ≤ n / 2 for n ≥ 1. -/
theorem v2_le_half : ∀ (f n : Nat), n ≤ f → 1 ≤ n → v2 n ≤ n / 2 := by
  intro f
  induction f with
  | zero => intro n hf hn; omega
  | succ f ih =>
    intro n hf hn
    by_cases h2 : n % 2 = 0
    · obtain ⟨j, hj⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩
      have hj1 : 1 ≤ j := by omega
      have hv : v2 (2 * j) = v2 j + 1 := v2_two_mul hj1
      have hij := ih j (by omega) hj1
      rw [hj, hv]
      omega
    · have hv : v2 n = 0 := v2_eq_zero_of_odd hn (by omega)
      omega

/-- A block of at most 2 K digits (K ≥ 2) has valuation below 2 K: an odd block has valuation 0 and an
even block of 2 j digits has valuation 2 + v2 j ≤ 2 + j / 2. -/
theorem rho_lt_two_mul (L K : Nat) (hL1 : 1 ≤ L) (hLK : L ≤ 2 * K) (hK : 2 ≤ K) : rho L < 2 * K := by
  by_cases hodd : L % 2 = 1
  · obtain ⟨j, hj⟩ : ∃ j, L = 2 * j + 1 := ⟨L / 2, by omega⟩
    have hr : rho L = 0 := by
      rw [hj]
      exact rho_odd j
    omega
  · obtain ⟨j, hj⟩ : ∃ j, L = 2 * j := ⟨L / 2, by omega⟩
    have hj1 : 1 ≤ j := by omega
    have hr : rho L = 1 + v2 (2 * j) := by
      rw [hj]
      exact rho_even j j (Nat.le_refl j) hj1
    have hv : v2 j ≤ j / 2 := v2_le_half j j (Nat.le_refl j) hj1
    have hv2 : v2 (2 * j) = v2 j + 1 := v2_two_mul hj1
    have hjK : j ≤ K := by omega
    omega

/-- A SHADOW NEEDS CANCELLATION. For a quiet 4 ^ K with K ≥ 2, the blocks of least valuation m (m is
the minimum of the block valuations: `hle` and `hex`) are at least two. Every block of 4 ^ K has at
most 2 K digits, hence valuation below 2 K = v2 (4 ^ K); if a single block attained the minimum, the
valuation of 4 ^ K would be that minimum (`quiet_v2_eq_of_runs`), not 2 K. -/
theorem shadow_cancellation (K m : Nat) (hK : 2 ≤ K) (hq : quiet (4 ^ K))
    (hle : AllGE m (runsOf (4 ^ K))) (hex : ∃ L, L ∈ runsOf (4 ^ K) ∧ rho L = m) :
    2 ≤ countEq m (runsOf (4 ^ K)) := by
  have hK1 : 1 ≤ K := by omega
  have hD : R4A.D (4 ^ K) ≤ 2 * K := digits_four_pow_le K hK1
  have hge1 : 1 ≤ countEq m (runsOf (4 ^ K)) := by
    obtain ⟨L, hL, hrho⟩ := hex
    exact countEq_pos_of_mem hL hrho
  have hne1 : countEq m (runsOf (4 ^ K)) % 2 ≠ 1 := by
    intro hodd
    have hv : v2 (4 ^ K) = m :=
      quiet_v2_eq_of_runs (4 ^ K) m hq hle hodd
    have hv2 : v2 (4 ^ K) = 2 * K := v2_four_pow K
    obtain ⟨L, hL, hrho⟩ := hex
    have hL1 : 1 ≤ L := runsOf_mem_pos _ L hL
    have hLle : L ≤ R4A.D (4 ^ K) := runsOf_mem_le _ L hL
    have hL2 : L ≤ 2 * K := by omega
    have hrlt : rho L < 2 * K := rho_lt_two_mul L K hL1 hL2 hK
    omega
  omega

/-- CONSEQUENCE: the digit string of a quiet 4 ^ K with K ≥ 2 is not a single block of digits 1
(4 ^ K ≠ 3 ^ s · (3 ^ L − 1) / 2 with a single block). -/
theorem shadow_not_single_run (K L : Nat) (hK : 2 ≤ K) (hq : quiet (4 ^ K)) :
    runsOf (4 ^ K) ≠ [L] := by
  intro hr
  have hle : AllGE (rho L) (runsOf (4 ^ K)) := by
    rw [hr]
    intro L' hL'
    rcases List.mem_singleton.mp hL' with rfl
    exact Nat.le_refl _
  have hmem : L ∈ runsOf (4 ^ K) := by
    rw [hr]
    exact List.mem_singleton.mpr rfl
  have hex : ∃ L', L' ∈ runsOf (4 ^ K) ∧ rho L' = rho L := ⟨L, hmem, rfl⟩
  have h := shadow_cancellation K (rho L) hK hq hle hex
  rw [hr] at h
  rw [countEq_cons_eq (rho L) L [] rfl, countEq_nil] at h
  omega

/-- RECEIPT: the blocks of 256 = 4 ^ 4 = 100111 subscript 3 have lengths 3 and 1, both of valuation 0;
the valuation 8 of 256 (`v2_256`) is pure cancellation between its two blocks. -/
theorem runs_256 : runsOf 256 = [3, 1] := by decide

/-- RECEIPT: a block of 4 digits 1 (1111 subscript 3 = 40 = 8 · 5) has valuation 3 = 1 + v2 4. -/
theorem rho_four : rho 4 = 3 := by
  have h40 : run 4 = 40 := by decide
  show v2 (run 4) = 3
  rw [h40]
  exact v2_eq_of_dvd_of_odd (m := 3) (by decide) (by decide)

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
#print axioms run_zero
#print axioms run_one
#print axioms run_succ
#print axioms run_spec
#print axioms run_pos
#print axioms run_add
#print axioms hlf_spec
#print axioms hlf_pos
#print axioms hlf_odd_mod_four
#print axioms hlf_even_mod_two
#print axioms run_two_mul
#print axioms rho_odd
#print axioms rho_even
#print axioms dyadic_run
#print axioms three_pow_two_pow_sub_one
#print axioms two_pow_dvd_three_pow_sub_one
#print axioms three_pow_period
#print axioms countEq_nil
#print axioms countEq_cons_eq
#print axioms countEq_cons_ne
#print axioms countEq_pos_of_mem
#print axioms run_dvd
#print axioms run_div_mod
#print axioms dvd_mul_left
#print axioms div_of_dvd
#print axioms div_add_of_dvd
#print axioms rval_zero_nil
#print axioms rval_succ_nil
#print axioms rval_zero_false
#print axioms rval_zero_true
#print axioms rval_succ_false
#print axioms rval_succ_true
#print axioms rval_eq
#print axioms bval_eq_rval
#print axioms rval_dvd
#print axioms rval_div_mod
#print axioms quiet_eq_bval
#print axioms quiet_eq_rval
#print axioms quiet_two_pow_dvd
#print axioms quiet_div_mod
#print axioms quiet_v2_eq
#print axioms quiet_two_pow_dvd_of_runs
#print axioms quiet_v2_ge
#print axioms quiet_div_mod_of_runs
#print axioms quiet_v2_eq_of_runs
#print axioms quiet_parity
#print axioms quiet_v2_converse_refuted
#print axioms mem_runsFrom_pos
#print axioms mem_runsFrom_le_length
#print axioms runsOf_mem_pos
#print axioms runsOf_mem_le
#print axioms v2_le_half
#print axioms rho_lt_two_mul
#print axioms shadow_cancellation
#print axioms shadow_not_single_run
#print axioms runs_256
#print axioms rho_four

end R8A
