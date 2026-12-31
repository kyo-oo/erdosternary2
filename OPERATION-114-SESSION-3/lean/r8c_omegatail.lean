/-
r8c_omegatail.lean — SELECTOR ROUND r8c — THE MONOLITH'S RESIDUAL INPUT (THE Ω-SHADOW TAIL) IN CORE
LEAN, IDENTIFIED WITH THE GATE (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1b_runs`, `r1d_statement`, `r2b_least`,
`r3a_descent`, `r4a_kill`, `r4d_element`, `r5b_order`, `r7b_modpow`). No placeholders, no new axioms,
no kernel-bypass tactics, no `exponentiation.threshold` option.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed (the monolith's `digit3 x p`).

The monolith (GSTGraphV2OmegaWaveLaw.lean, lines 2998–3016) ends its Ω-route with a residual input,
`four_power_omega_shadow_wave_tailF`: every exponent K > 500 that satisfies the "shadow tail"
`omegaShadowTailF K` owns a ternary digit 2. The tail is a conjunction of six clauses on the
decomposition K = 3 ^ s * core (3 ∤ core): the sheet class of the core, a no-two window on the cut
word `omegaCutWord s core`, two second-sheet conditions on the sheet word `lteCoeff s * core`, a
sheet-zero row condition on `omegaCutWord 0 core`, and the tower condition on the mean rotation
`omegaCutWord s 1 * core`.

This file defines every notion of that statement in core Lean and proves, unconditionally:

  Part 0 — the dictionary. `digit3`, `lteCoeff` are the monolith's definitions; `digit3 x p = d p x`
     and `lteCoeff s = e s` (the stabilised unit of spine.lean — there is NO index shift: both are
     the exact quotient (4 ^ (3 ^ s) − 1) / 3 ^ (s + 1)).
  Part 1 — the cut word. `omegaGeoSum`, `omegaCutWord` as in the monolith; the Ω-cut factorization
     `4 ^ (3 ^ s * core) = 1 + 3 ^ (s + 1) * omegaCutWord s core`; the digits of the power from
     column s + 1 upward are the digits of the cut word; the decomposition (binomial expansion)
     `omegaCutWord s core = e s * core + 3 ^ (s + 1) * (q core * e s * e s + 3 ^ (s + 1) * t)`.
  Part 2 — the windows. A window whose top digit is not 2 lies below two thirds of its modulus, and
     conversely (the form the monolith's clauses are written in).
  Part 3 — the clauses. From the digits of 4 ^ (3 ^ s * core) in the columns below 2 s + 4 and
     3 ∤ core, each clause of the tail follows (`tail_window`): the sheet class from the lowest
     nonzero ternary digit of the core (`R3A.low_digit_lift`, `R4A.digits_below_mod'`, the cut word
     modulo 9), the cut-word window and the tower condition from the digits of the cut word, the two
     second-sheet conditions from the exact decomposition of the cut word modulo 3 ^ (s + 3)
     (`q core ≡ 6, 3 (mod 9)` for core ≡ 4, 7 (mod 9); `e s ≡ 7 (mod 9)` for s ≥ 1).
  Part 4 — the identification with the gate.
       `shadow_imp_tail : ∀ K, 500 < K → R4D.Shadow K → OmegaTail K`
       `tailF_iff_gate : TailF ↔ R1D.Gate`,  `erdos_ternary_2_of_tailF : TailF → R1D.ErdosTernary2`
     and the base receipt `base_500 : ∀ K, 5 ≤ K → K ≤ 500 → ¬ R4D.Shadow K`.

Exact-arithmetic cross-check: `../scripts/r8c_check.py`.
-/

import spine
import quiet_tree
import r1b_runs
import r1d_statement
import r2b_least
import r3a_descent
import r4a_kill
import r4d_element
import r5b_order
import r7b_modpow

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace R8C

/-! ### Part 0 — the dictionary: the monolith's notions in core Lean -/

/-- The monolith's ternary digit (`GSTFourPowerDirectResidue.digit3`,
`GSTCanonicalSevenAxisBridge.digit3`): `digit3 x p = x / 3 ^ p % 3`. -/
def digit3 (x p : Nat) : Nat := x / 3 ^ p % 3

/-- DICTIONARY (digit). The monolith's `digit3 x p` is the lane's `d p x`. -/
theorem digit3_eq (x p : Nat) : digit3 x p = d p x := rfl

/-- The monolith's LTE quotient (`GSTFourPowerDirectResidue.lteCoeff`): `lteCoeff 0 = 1` and
`lteCoeff (s + 1) = c + 3 ^ (s + 1) * c ^ 2 + 3 ^ (2 * s + 1) * c ^ 3` for `c = lteCoeff s`. -/
def lteCoeff : Nat → Nat
  | 0 => 1
  | s + 1 => lteCoeff s + 3 ^ (s + 1) * lteCoeff s ^ 2 + 3 ^ (2 * s + 1) * lteCoeff s ^ 3

/-- Squares as products (for the normaliser). -/
theorem pow_two (x : Nat) : x ^ 2 = x * x := by
  rw [Nat.pow_succ, Nat.pow_one]

/-- DICTIONARY (LTE quotient). The monolith's `lteCoeff s` is the stabilised unit `e s` of spine.lean.
There is no index shift: both are the exact quotient (4 ^ (3 ^ s) − 1) / 3 ^ (s + 1), and the
recursion of `lteCoeff` is the recursion `e_succ` of spine.lean. -/
theorem lteCoeff_eq (s : Nat) : lteCoeff s = e s := by
  induction s with
  | zero => rfl
  | succ s ih =>
      have h := e_succ s
      rw [← ih] at h
      show lteCoeff s + 3 ^ (s + 1) * lteCoeff s ^ 2 + 3 ^ (2 * s + 1) * lteCoeff s ^ 3 = e (s + 1)
      rw [h, pow_two, pow_three]
      nring

/-- The monolith's `pow4_three_power_lte_exact` in core terms: for every s,
`4 ^ (3 ^ s) = 1 + 3 ^ (s + 1) * lteCoeff s`. -/
theorem pow4_three_power_lte_exact (s : Nat) : 4 ^ (3 ^ s) = 1 + 3 ^ (s + 1) * lteCoeff s := by
  rw [lteCoeff_eq]
  exact pow4_3s_eq s

/-- The monolith's `lteCoeff_mod3_one`: the LTE quotient is one modulo three. -/
theorem lteCoeff_mod3_one (s : Nat) : lteCoeff s % 3 = 1 := by
  rw [lteCoeff_eq]
  exact e_mod_three s

/-! ### Part 1 — the cut word -/

/-- The monolith's geometric mean `omegaGeoSum`: the sum of the first `core` powers of 4 ^ (3 ^ s). -/
def omegaGeoSum (s : Nat) : Nat → Nat
  | 0 => 0
  | core + 1 => omegaGeoSum s core + (4 ^ (3 ^ s)) ^ core

/-- The monolith's cut word `omegaCutWord`: the LTE mean times the geometric mean. -/
def omegaCutWord (s core : Nat) : Nat := lteCoeff s * omegaGeoSum s core

/-- The cut word in terms of the stabilised unit (the dictionary applied). -/
theorem cut_word_e (s core : Nat) : omegaCutWord s core = e s * omegaGeoSum s core := by
  unfold omegaCutWord
  rw [lteCoeff_eq]

/-- The step of the geometric mean: the next term is the power 4 ^ (3 ^ s * core). -/
theorem geo_succ (s core : Nat) :
    omegaGeoSum s (core + 1) = omegaGeoSum s core + 4 ^ (3 ^ s * core) := by
  show omegaGeoSum s core + (4 ^ (3 ^ s)) ^ core = omegaGeoSum s core + 4 ^ (3 ^ s * core)
  rw [Nat.pow_mul]

/-- The step of the cut word:
`omegaCutWord s (core + 1) = omegaCutWord s core + e s * 4 ^ (3 ^ s * core)`. -/
theorem cut_word_succ (s core : Nat) :
    omegaCutWord s (core + 1) = omegaCutWord s core + e s * 4 ^ (3 ^ s * core) := by
  unfold omegaCutWord
  rw [geo_succ, Nat.mul_add, lteCoeff_eq]

/-- THE Ω-CUT FACTORIZATION (the monolith's `omega_cut_factor`). For every sheet level s and every
core, `4 ^ (3 ^ s * core) = 1 + 3 ^ (s + 1) * omegaCutWord s core`. -/
theorem omega_cut_factor (s : Nat) : ∀ core : Nat,
    4 ^ (3 ^ s * core) = 1 + 3 ^ (s + 1) * omegaCutWord s core := by
  intro core
  induction core with
  | zero => simp [omegaCutWord, omegaGeoSum]
  | succ core ih =>
      have hmul : 4 ^ (3 ^ s * (core + 1)) = 4 ^ (3 ^ s * core) * 4 ^ (3 ^ s) := by
        rw [Nat.mul_succ, Nat.pow_add]
      rw [hmul, cut_word_succ, ih, pow4_3s_eq]
      nring

/-- THE CUT-WORD DIGITS. From column s + 1 upward the digits of 4 ^ (3 ^ s * core) are the digits of
the cut word: `d (s + 1 + i) (4 ^ (3 ^ s * core)) = d i (omegaCutWord s core)`. -/
theorem cut_digits (s core i : Nat) :
    d (s + 1 + i) (4 ^ (3 ^ s * core)) = d i (omegaCutWord s core) := by
  rw [digit_shift, omega_cut_factor, Nat.add_mul_div_left _ _ (three_pow_pos (s + 1)),
    Nat.div_eq_of_lt (R5B.three_pow_succ_gt_one s), Nat.zero_add]

/-- THE CUT-WORD DECOMPOSITION (the monolith's `omega_cut_word_full` / `omega_cut_word_full3` as an
exact identity). For every s and core there is t with
`omegaCutWord s core = e s * core + 3 ^ (s + 1) * (q core * e s * e s + 3 ^ (s + 1) * t)`: the cut
word is the sheet word `e s * core` plus the binomial correction, itself a multiple of the cut
modulus. -/
theorem cut_word_decomp (s : Nat) : ∀ core : Nat,
    ∃ t, omegaCutWord s core = e s * core + 3 ^ (s + 1) * (q core * e s * e s + 3 ^ (s + 1) * t) := by
  intro core
  induction core with
  | zero => exact ⟨0, by simp [omegaCutWord, omegaGeoSum, lteCoeff_eq, q]⟩
  | succ core ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + e s * (q core * e s * e s + 3 ^ (s + 1) * t), ?_⟩
      rw [cut_word_succ, omega_cut_factor s core, ht, show q (core + 1) = q core + core from rfl]
      nring

/-- LINEARITY (the monolith's `omega_cut_word_linear`): the cut word is the sheet word plus a
multiple of the cut modulus. -/
theorem cut_word_linear (s core : Nat) :
    ∃ t, omegaCutWord s core = e s * core + 3 ^ (s + 1) * t := by
  obtain ⟨t, ht⟩ := cut_word_decomp s core
  exact ⟨q core * e s * e s + 3 ^ (s + 1) * t, ht⟩

/-- The cut word of a single sheet is the LTE mean; hence the mean rotation `omegaCutWord s 1 * core`
of the monolith is the sheet word `e s * core`. -/
theorem cut_word_one (s : Nat) : omegaCutWord s 1 = e s := by
  show lteCoeff s * (omegaGeoSum s 0 + (4 ^ (3 ^ s)) ^ 0) = e s
  rw [show omegaGeoSum s 0 = 0 from rfl, Nat.pow_zero, Nat.zero_add, Nat.mul_one, lteCoeff_eq]

/-! ### Part 2 — windows -/

/-- A WINDOW BELOW TWO THIRDS. If digit n of x is not 2, the window of n + 1 columns of x lies below
two thirds of its modulus: `x % 3 ^ (n + 1) < 2 * 3 ^ n`. -/
theorem window_lt_two (x n : Nat) (h : d n x ≠ 2) : x % 3 ^ (n + 1) < 2 * 3 ^ n := by
  have hs := R1B.mod_split x n
  have hl : d n x < 3 := digit_lt n x
  have hm : x % 3 ^ n < 3 ^ n := Nat.mod_lt _ (three_pow_pos n)
  have hmul : 3 ^ n * d n x ≤ 3 ^ n * 1 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_one] at hmul
  omega

/-- A WINDOW IN THE TOP THIRD HAS TOP DIGIT 2. If `2 * 3 ^ n ≤ x % 3 ^ (n + 1)` then digit n of x is
2. With `window_lt_two`: digit n of x is 2 exactly when the window reaches the top third. -/
theorem window_two (x n : Nat) (h : 2 * 3 ^ n ≤ x % 3 ^ (n + 1)) : d n x = 2 := by
  have hl : d n x < 3 := digit_lt n x
  rcases Nat.lt_or_ge (d n x) 2 with hlt | hge
  · exact absurd (window_lt_two x n (by omega)) (by omega)
  · omega

/-! ### Part 3 — the clauses of the tail -/

/-- Residues of a product with a common factor: `(m * a) % (m * b) = m * (a % b)` for m, b > 0. -/
theorem mul_mod_mul_left (m a b : Nat) (hm : 0 < m) (hb : 0 < b) : (m * a) % (m * b) = m * (a % b) := by
  have hsplit : m * a = m * b * (a / b) + m * (a % b) := by
    calc m * a = m * (b * (a / b) + a % b) := by rw [Nat.div_add_mod]
      _ = m * b * (a / b) + m * (a % b) := by nring
  rw [hsplit, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hb) hm)

/-- Residues: `(a + u * b) % (u * m) = (a % (u * m) + u * (b % m)) % (u * m)` for u, m > 0. -/
theorem mod_add_mul_mod (a u m b : Nat) (hu : 0 < u) (hm : 0 < m) :
    (a + u * b) % (u * m) = (a % (u * m) + u * (b % m)) % (u * m) := by
  rw [Nat.add_mod, mul_mod_mul_left u b m hu hm]

/-- The quadratic binomial coefficient modulo nine for core ≡ 4 (mod 9): `q core % 9 = 6`. -/
theorem q_mod_nine_four {c : Nat} (h : c % 9 = 4) : q c % 9 = 6 := by
  have hsub : (c - 1) % 9 = 3 := by omega
  have h1 : c * (c - 1) % 9 = 3 := by
    rw [Nat.mul_mod, h, hsub]
  have hm : (2 * q c) % 9 = (2 * (q c % 9)) % 9 := Nat.mul_mod 2 (q c) 9
  have h2 : (2 * (q c % 9)) % 9 = 3 := by
    rw [← hm, two_mul_q]
    exact h1
  have hlt : q c % 9 < 9 := Nat.mod_lt _ (by decide)
  omega

/-- The quadratic binomial coefficient modulo nine for core ≡ 7 (mod 9): `q core % 9 = 3`. -/
theorem q_mod_nine_seven {c : Nat} (h : c % 9 = 7) : q c % 9 = 3 := by
  have hsub : (c - 1) % 9 = 6 := by omega
  have h1 : c * (c - 1) % 9 = 6 := by
    rw [Nat.mul_mod, h, hsub]
  have hm : (2 * q c) % 9 = (2 * (q c % 9)) % 9 := Nat.mul_mod 2 (q c) 9
  have h2 : (2 * (q c % 9)) % 9 = 6 := by
    rw [← hm, two_mul_q]
    exact h1
  have hlt : q c % 9 < 9 := Nat.mod_lt _ (by decide)
  omega

/-- The base of the geometric mean is one modulo nine from sheet level one onward:
`4 ^ (3 ^ s) % 9 = 1` for s ≥ 1. -/
theorem four_pow_three_pow_mod9 (s : Nat) (hs : 1 ≤ s) : 4 ^ (3 ^ s) % 9 = 1 := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [show 3 ^ (s' + 1) = 3 ^ s' * 3 from Nat.pow_succ 3 s', Nat.mul_comm]
  exact R2B.four_pow_3q_mod9 (3 ^ s')

/-- The geometric mean is the core modulo nine from sheet level one onward. -/
theorem omegaGeoSum_mod9 (s : Nat) (hs : 1 ≤ s) : ∀ core : Nat, omegaGeoSum s core % 9 = core % 9 := by
  intro core
  induction core with
  | zero => rfl
  | succ core ih =>
      have hterm : ((4 ^ (3 ^ s)) ^ core) % 9 = 1 := by
        rw [Nat.pow_mod, four_pow_three_pow_mod9 s hs, Nat.one_pow]
      have hgeo : omegaGeoSum s (core + 1) = omegaGeoSum s core + (4 ^ (3 ^ s)) ^ core := rfl
      rw [hgeo, Nat.add_mod, ih, hterm]
      omega

/-- The cut word modulo nine from sheet level one onward: `omegaCutWord s core % 9 = 7 * core % 9`
(the monolith's `omega_cut_word_mod9`). -/
theorem cut_word_mod9 (s core : Nat) (hs : 1 ≤ s) : omegaCutWord s core % 9 = 7 * core % 9 := by
  rw [cut_word_e, Nat.mul_mod, R5B.e_mod_nine s hs, omegaGeoSum_mod9 s hs core]
  omega

/-- THE CUT WORD MODULO THE CUBED CUT MODULUS (the monolith's `omega_cut_word_full3`). For s ≥ 1,
`omegaCutWord s core % 3 ^ (s + 3) = (e s * core + 3 ^ (s + 1) * (q core * e s * e s)) % 3 ^ (s + 3)`:
the binomial correction beyond its first order is a multiple of 3 ^ (s + 3). -/
theorem cut_word_mod_cubed (s core : Nat) (hs : 1 ≤ s) :
    omegaCutWord s core % 3 ^ (s + 3) =
      (e s * core + 3 ^ (s + 1) * (q core * e s * e s)) % 3 ^ (s + 3) := by
  obtain ⟨t, ht⟩ := cut_word_decomp s core
  have hdvd : 3 ^ (s + 3) ∣ 3 ^ (2 * s + 2) * t :=
    Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (show s + 3 ≤ 2 * s + 2 by omega)) _
  obtain ⟨m, hm⟩ := hdvd
  have hsplit : 3 ^ (s + 1) * (q core * e s * e s + 3 ^ (s + 1) * t) =
      3 ^ (s + 1) * (q core * e s * e s) + 3 ^ (2 * s + 2) * t := by
    calc 3 ^ (s + 1) * (q core * e s * e s + 3 ^ (s + 1) * t)
        = 3 ^ (s + 1) * (q core * e s * e s) + 3 ^ (s + 1) * (3 ^ (s + 1) * t) :=
        Nat.mul_add _ _ _
      _ = 3 ^ (s + 1) * (q core * e s * e s) + (3 ^ (s + 1) * 3 ^ (s + 1)) * t := by
        rw [Nat.mul_assoc]
      _ = 3 ^ (s + 1) * (q core * e s * e s) + 3 ^ (2 * s + 2) * t := by rw [pow3_sq s]
  rw [ht, hsplit, ← hm, Nat.add_mul_mod_self_left]

/-- THE SECOND-SHEET GATE, FOUR-SHEET (the monolith's `omega_sheet2_gate_four`, contrapositive
form). If s ≥ 1, core ≡ 4 (mod 9) and the sheet word `e s * core` has digit 0 in column s + 2
(its window lies below 3 ^ (s + 2)), then the cut word has digit 2 in column s + 2, i.e. the power
4 ^ (3 ^ s * core) has digit 2 in column 2 s + 3. -/
theorem sheet2_four (s core : Nat) (hs : 1 ≤ s) (h4 : core % 9 = 4)
    (hx : (e s * core) % 3 ^ (s + 3) < 3 ^ (s + 2)) : d (s + 2) (omegaCutWord s core) = 2 := by
  have hM : 3 ^ (s + 3) = 3 ^ (s + 1) * 9 := by
    rw [show (9 : Nat) = 3 ^ 2 from by decide, ← Nat.pow_add]
    congr 1
    omega
  have hy : (q core * e s * e s) % 9 = 6 := by
    have hA : (q core * e s) % 9 = 6 := by
      rw [Nat.mul_mod, q_mod_nine_four h4, R5B.e_mod_nine s hs]
    rw [Nat.mul_mod, hA, R5B.e_mod_nine s hs]
  have hmod : omegaCutWord s core % 3 ^ (s + 3) =
      ((e s * core) % 3 ^ (s + 3) + 3 ^ (s + 1) * 6) % 3 ^ (s + 3) := by
    rw [cut_word_mod_cubed s core hs, hM, mod_add_mul_mod _ _ _ _ (three_pow_pos _) (by decide), hy]
  have h6 : 3 ^ (s + 1) * 6 = 2 * 3 ^ (s + 2) := by
    rw [show s + 2 = s + 1 + 1 from by omega, Nat.pow_succ 3 (s + 1)]
    nring
  have h3 : 3 ^ (s + 3) = 3 * 3 ^ (s + 2) := by
    rw [show s + 3 = s + 2 + 1 from by omega, Nat.pow_succ 3 (s + 2), Nat.mul_comm]
  have hwrap : ((e s * core) % 3 ^ (s + 3) + 2 * 3 ^ (s + 2)) % 3 ^ (s + 3) =
      (e s * core) % 3 ^ (s + 3) + 2 * 3 ^ (s + 2) := Nat.mod_eq_of_lt (by omega)
  apply window_two
  rw [show s + 2 + 1 = s + 3 from by omega, hmod, h6, hwrap]
  omega

/-- THE SECOND-SHEET GATE, SEVEN-SHEET (the monolith's `omega_sheet2_gate_seven`, contrapositive
form). If s ≥ 1, core ≡ 7 (mod 9) and the sheet word `e s * core` has digit 1 in column s + 2
(its window lies in the middle third), then the cut word has digit 2 in column s + 2, i.e. the
power 4 ^ (3 ^ s * core) has digit 2 in column 2 s + 3. -/
theorem sheet2_seven (s core : Nat) (hs : 1 ≤ s) (h7 : core % 9 = 7)
    (h1 : 3 ^ (s + 2) ≤ (e s * core) % 3 ^ (s + 3))
    (h2 : (e s * core) % 3 ^ (s + 3) < 2 * 3 ^ (s + 2)) : d (s + 2) (omegaCutWord s core) = 2 := by
  have hM : 3 ^ (s + 3) = 3 ^ (s + 1) * 9 := by
    rw [show (9 : Nat) = 3 ^ 2 from by decide, ← Nat.pow_add]
    congr 1
    omega
  have hy : (q core * e s * e s) % 9 = 3 := by
    have hA : (q core * e s) % 9 = 3 := by
      rw [Nat.mul_mod, q_mod_nine_seven h7, R5B.e_mod_nine s hs]
    rw [Nat.mul_mod, hA, R5B.e_mod_nine s hs]
  have hmod : omegaCutWord s core % 3 ^ (s + 3) =
      ((e s * core) % 3 ^ (s + 3) + 3 ^ (s + 1) * 3) % 3 ^ (s + 3) := by
    rw [cut_word_mod_cubed s core hs, hM, mod_add_mul_mod _ _ _ _ (three_pow_pos _) (by decide), hy]
  have hmul3 : 3 ^ (s + 1) * 3 = 3 ^ (s + 2) := by
    rw [show s + 2 = s + 1 + 1 from by omega, Nat.pow_succ 3 (s + 1)]
  have hM' : 3 ^ (s + 3) = 3 * 3 ^ (s + 2) := by
    rw [show s + 3 = s + 2 + 1 from by omega, Nat.pow_succ 3 (s + 2), Nat.mul_comm]
  have hwrap : ((e s * core) % 3 ^ (s + 3) + 3 ^ (s + 2)) % 3 ^ (s + 3) =
      (e s * core) % 3 ^ (s + 3) + 3 ^ (s + 2) := Nat.mod_eq_of_lt (by omega)
  apply window_two
  rw [show s + 2 + 1 = s + 3 from by omega, hmod, hmul3, hwrap]
  omega

/-- THE TAIL CLAUSES FROM A WINDOW OF DIGITS. Let 3 ∤ core. If the power 4 ^ (3 ^ s * core) has no
digit 2 in the columns 0..s + 2 and the cut word `omegaCutWord s core` has no digit 2 in the columns
0..s + 2 (for a quiet power both hold, and both hold for every survivor of the tree at depth
2 s + 4), then the first, second, third, fourth and sixth clause of the omega tail hold for (s, core):
the sheet class, the cut-word window, the two second-sheet conditions and the tower condition.
(The fifth clause is the sheet-zero row condition; it needs every column, see `tail_clauses_of_quiet`.) -/
theorem tail_window (s core : Nat) (hcore : ¬ 3 ∣ core)
    (hlow : ∀ p, p ≤ s + 2 → d p (4 ^ (3 ^ s * core)) ≠ 2)
    (hW : ∀ i, i ≤ s + 2 → d i (omegaCutWord s core) ≠ 2) :
    (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) ∧
    (omegaCutWord s core % 3 ^ (s + 2) < 2 * 3 ^ (s + 1)) ∧
    (1 ≤ s → core % 9 = 4 → 3 ^ (s + 2) ≤ (lteCoeff s * core) % 3 ^ (s + 3)) ∧
    (1 ≤ s → core % 9 = 7 →
      ((lteCoeff s * core) % 3 ^ (s + 3) < 3 ^ (s + 2)
        ∨ 2 * 3 ^ (s + 2) ≤ (lteCoeff s * core) % 3 ^ (s + 3))) ∧
    (∀ k : Nat, 3 ≤ k → k ≤ s + 1 → (omegaCutWord s 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1)) := by
  have h03 : core % 3 ≠ 0 := fun h0 => hcore (Nat.dvd_iff_mod_eq_zero.mpr h0)
  -- the sheet class
  have hsheet : core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7) := by
    rcases Nat.lt_or_ge (core % 3) 2 with hlt | hge
    · have hc1 : core % 3 = 1 := by omega
      have h9 : core % 9 = 1 ∨ core % 9 = 4 ∨ core % 9 = 7 := by omega
      rcases h9 with h | h | h
      · rcases Nat.eq_zero_or_pos s with hs0 | hs1
        · exact Or.inr (Or.inl ⟨hs0, h⟩)
        · exfalso
          have h9W : omegaCutWord s core % 9 = 7 := by
            rw [cut_word_mod9 s core hs1]
            omega
          exact hW 1 (by omega) (window_two _ 1 (by rw [h9W]; decide))
      · exact Or.inl h
      · rcases Nat.eq_zero_or_pos s with hs0 | hs1
        · exfalso
          subst hs0
          have hd2 : d 2 (4 ^ (3 ^ 0 * core)) ≠ 2 := hlow 2 (by omega)
          have h1 : d 2 (4 ^ (3 ^ 0 * core)) = d 2 (4 ^ ((3 ^ 0 * core) % 3 ^ 2)) :=
            R4A.digits_below_mod' 2 (3 ^ 0 * core) 2 (Nat.le_refl 2)
          rw [show (3 : Nat) ^ 2 = 9 from by decide, Nat.pow_zero, Nat.one_mul, h] at h1
          rw [h1] at hd2
          exact hd2 (by decide)
        · exact Or.inr (Or.inr ⟨hs1, h⟩)
    · have hc2 : core % 3 = 2 := by
        have hlt3 : core % 3 < 3 := Nat.mod_lt _ (by decide)
        omega
      exfalso
      have hmod : 3 ^ s * core % 3 ^ (s + 1) = 3 ^ s * 2 := by
        rw [Nat.pow_succ, mul_mod_mul_left _ _ _ (three_pow_pos _) (by decide), hc2]
      have hk := R3A.low_digit_lift (3 ^ s * core) s 2 (Or.inr rfl) (by rw [hmod]; nring)
      exact hlow (s + 1) (Nat.le_refl _) hk
  -- the cut-word window (clause 2)
  have hc2 : omegaCutWord s core % 3 ^ (s + 2) < 2 * 3 ^ (s + 1) := by
    have h := window_lt_two (omegaCutWord s core) (s + 1) (hW (s + 1) (by omega))
    rwa [show s + 1 + 1 = s + 2 from by omega] at h
  -- clause 3
  have hc3 : 1 ≤ s → core % 9 = 4 → 3 ^ (s + 2) ≤ (lteCoeff s * core) % 3 ^ (s + 3) := by
    intro hs h4
    apply Classical.byContradiction
    intro hcon
    have hlt : (e s * core) % 3 ^ (s + 3) < 3 ^ (s + 2) := by
      rw [← lteCoeff_eq]
      exact Nat.lt_of_not_ge hcon
    exact hW (s + 2) (by omega) (sheet2_four s core hs h4 hlt)
  -- clause 4
  have hc4 : 1 ≤ s → core % 9 = 7 →
      ((lteCoeff s * core) % 3 ^ (s + 3) < 3 ^ (s + 2)
        ∨ 2 * 3 ^ (s + 2) ≤ (lteCoeff s * core) % 3 ^ (s + 3)) := by
    intro hs h7
    apply Classical.byContradiction
    intro hcon
    have h1 : 3 ^ (s + 2) ≤ (e s * core) % 3 ^ (s + 3) := by
      rw [← lteCoeff_eq]
      exact Nat.le_of_not_lt (fun hlt => hcon (Or.inl hlt))
    have h2 : (e s * core) % 3 ^ (s + 3) < 2 * 3 ^ (s + 2) := by
      rw [← lteCoeff_eq]
      exact Nat.lt_of_not_ge (fun hge => hcon (Or.inr hge))
    exact hW (s + 2) (by omega) (sheet2_seven s core hs h7 h1 h2)
  -- clause 6
  have hc6 : ∀ k : Nat, 3 ≤ k → k ≤ s + 1 → (omegaCutWord s 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1) := by
    intro k hk3 hks
    rw [cut_word_one]
    obtain ⟨t, ht⟩ := cut_word_linear s core
    obtain ⟨m, hm⟩ := Nat.pow_dvd_pow 3 hks
    have hmod : (e s * core) % 3 ^ k = omegaCutWord s core % 3 ^ k := by
      rw [← ht, ← hm, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [hmod]
    have h := window_lt_two (omegaCutWord s core) (k - 1) (hW (k - 1) (by omega))
    rwa [show k - 1 + 1 = k from by omega] at h
  exact ⟨hsheet, hc2, hc3, hc4, hc6⟩

/-- EVERY QUIET POWER SATISFIES THE TAIL CLAUSES. If 3 ∤ core and 4 ^ (3 ^ s * core) has no ternary
digit 2, then all six clauses of the omega tail hold for (s, core): the five clauses of
`tail_window`, and the sheet-zero row condition (for s = 0 the digits of the cut word are the
digits of the power from column 1 upward, so none of them is 2). -/
theorem tail_clauses_of_quiet (s core : Nat) (hcore : ¬ 3 ∣ core)
    (hq : ∀ p, d p (4 ^ (3 ^ s * core)) ≠ 2) :
    (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) ∧
    (omegaCutWord s core % 3 ^ (s + 2) < 2 * 3 ^ (s + 1)) ∧
    (1 ≤ s → core % 9 = 4 → 3 ^ (s + 2) ≤ (lteCoeff s * core) % 3 ^ (s + 3)) ∧
    (1 ≤ s → core % 9 = 7 →
      ((lteCoeff s * core) % 3 ^ (s + 3) < 3 ^ (s + 2)
        ∨ 2 * 3 ^ (s + 2) ≤ (lteCoeff s * core) % 3 ^ (s + 3))) ∧
    (s = 0 → ∀ j : Nat, 2 ≤ j → (omegaCutWord 0 core) % 3 ^ (j + 1) < 2 * 3 ^ j) ∧
    (∀ k : Nat, 3 ≤ k → k ≤ s + 1 → (omegaCutWord s 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1)) := by
  have hW : ∀ i, d i (omegaCutWord s core) ≠ 2 := fun i hi => hq _ ((cut_digits s core i).symm.trans hi)
  obtain ⟨hsheet, hc2, hc3, hc4, hc6⟩ := tail_window s core hcore (fun p _ => hq p) (fun i _ => hW i)
  refine ⟨hsheet, hc2, hc3, hc4, ?_, hc6⟩
  intro hs0 j _
  subst hs0
  exact window_lt_two _ j (hW j)

/-- THE Ω-SHADOW TAIL (the monolith's `omegaShadowTailF`, verbatim in core terms): K = 3 ^ s * core
with 3 ∤ core, the sheet class of the core, the cut-word window, the two second-sheet conditions on
the sheet word `lteCoeff s * core`, the sheet-zero row condition, and the tower condition on the
mean rotation `omegaCutWord s 1 * core`. -/
def OmegaTail (K : Nat) : Prop :=
  ∃ s core : Nat, K = 3 ^ s * core ∧ ¬ 3 ∣ core ∧
    (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) ∧
    ((omegaCutWord s core) % 3 ^ (s + 2) < 2 * 3 ^ (s + 1)) ∧
    (1 ≤ s → (core % 9 = 4 →
      3 ^ (s + 2) ≤ (lteCoeff s * core) % 3 ^ (s + 3))) ∧
    (1 ≤ s → (core % 9 = 7 →
      ((lteCoeff s * core) % 3 ^ (s + 3) < 3 ^ (s + 2)
        ∨ 2 * 3 ^ (s + 2) ≤ (lteCoeff s * core) % 3 ^ (s + 3)))) ∧
    (s = 0 → ∀ j : Nat, 2 ≤ j →
      (omegaCutWord 0 core) % 3 ^ (j + 1) < 2 * 3 ^ j) ∧
    (∀ k : Nat, 3 ≤ k → k ≤ s + 1 →
      (omegaCutWord s 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1))

/-- THE Ω-SHADOW WAVE TAIL (the monolith's `four_power_omega_shadow_wave_tailF`, verbatim in core
terms): every exponent above 500 that satisfies the omega tail owns a ternary digit 2. -/
def TailF : Prop := ∀ K : Nat, 500 < K → OmegaTail K → ∃ p : Nat, d p (4 ^ K) = 2

/-- THE SHADOW-TO-TAIL DIRECTION. Every shadow K > 500 (4 ^ K has no ternary digit 2) satisfies the
omega tail, with the canonical decomposition s = v3 K, core = K / 3 ^ s. The hypothesis 500 < K is
not used by the implication; it belongs to the statement because the tail input of the monolith
ranges over the exponents above the kernel-checked base. -/
theorem shadow_imp_tail : ∀ K : Nat, 500 < K → R4D.Shadow K → OmegaTail K := by
  intro K hK h
  have hq : ∀ p, d p (4 ^ K) ≠ 2 := h
  obtain ⟨hm, hc3⟩ := v3_spec K (by omega)
  have hcore : ¬ 3 ∣ K / 3 ^ v3 K := fun hd => hc3 (Nat.dvd_iff_mod_eq_zero.mp hd)
  have hq' : ∀ p, d p (4 ^ (3 ^ v3 K * (K / 3 ^ v3 K))) ≠ 2 := by
    intro p
    rw [← hm]
    exact hq p
  exact ⟨v3 K, K / 3 ^ v3 K, hm, hcore, tail_clauses_of_quiet (v3 K) (K / 3 ^ v3 K) hcore hq'⟩

/-! ### Part 4 — the base and the identification with the gate -/

/-- THE BASE (the monolith's `modular_check_base`: every exponent 5 ≤ K ≤ 500 owns a ternary digit
2). For every 5 ≤ K ≤ 500 the power 4 ^ K carries the digit 2 in some column at most
3 * D K + 3 (the kernel receipt `R4A.kill_bound_501` of the lane); hence no such K is a shadow. -/
theorem base_500 : ∀ K : Nat, 5 ≤ K → K ≤ 500 → ¬ R4D.Shadow K := by
  intro K hK h500 hs
  obtain ⟨p, _, hp⟩ := R4A.kill_bound_501 K (by omega) (by omega) (by omega) (by omega)
  exact hs p hp

/-- THE BASE BY MODULAR ARITHMETIC (kernel receipt, 501 exponents). For every K < 501 either K < 5
or the modular test `R7B.quietMod 16` finds a digit 2 of 4 ^ K in the columns 0..15 (the largest
kill column below 501 is 15, at K = 166). -/
theorem base_500_kernel : ∀ K : Nat, K < 501 → K < 5 ∨ R7B.quietMod 16 K = false := by
  decide

/-- The base receipt derived from the modular test: no exponent 5 ≤ K ≤ 500 is a shadow. -/
theorem base_500_mod : ∀ K : Nat, 5 ≤ K → K ≤ 500 → ¬ R4D.Shadow K := by
  intro K hK h500 hs
  have hf : R7B.quietMod 16 K = false := by
    rcases base_500_kernel K (by omega) with h | h
    · omega
    · exact h
  have hne : R7B.quietMod 16 K ≠ true := by
    rw [hf]
    decide
  have hqn : ¬ quietN 16 K := fun hq' => hne ((R7B.quietMod_iff 16 K).mpr hq')
  obtain ⟨p, _, hd⟩ : ∃ p, p < 16 ∧ d p (4 ^ K) = 2 :=
    Classical.byContradiction fun hcon => hqn fun p hp hd => hcon ⟨p, hp, hd⟩
  exact hs p hd

/-- From the tail input to the gate: above the base, a quiet power would satisfy the tail and own
a digit 2. -/
theorem gate_of_tailF (hTail : TailF) : R1D.Gate := by
  intro K hK
  by_cases h500 : K ≤ 500
  · exact base_500 K hK h500
  · intro hq
    obtain ⟨p, hp⟩ := hTail K (by omega) (shadow_imp_tail K (by omega) hq)
    exact hq p hp

/-- From the gate to the tail input: the gate kills every exponent K ≥ 5, so it kills in particular
every exponent above 500 that satisfies the tail (the tail hypothesis is not needed). -/
theorem tailF_of_gate (hgate : R1D.Gate) : TailF := by
  intro K hK _
  exact R1D.exists_digit_of_not_quiet (4 ^ K) (hgate K (by omega))

/-- THE IDENTIFICATION OF THE MONOLITH'S RESIDUAL INPUT WITH THE GATE. The omega-shadow wave tail of
the monolith holds exactly when the gate holds. -/
theorem tailF_iff_gate : TailF ↔ R1D.Gate :=
  ⟨gate_of_tailF, tailF_of_gate⟩

/-- THE MONOLITH'S FINAL THEOREM FROM ITS RESIDUAL INPUT (the monolith's
`erdos_ternary_2_universal_of_tailF` in core terms): from the omega-shadow wave tail follows the
monolith's statement `ErdosTernary2`. -/
theorem erdos_ternary_2_of_tailF (hTail : TailF) : R1D.ErdosTernary2 :=
  R1D.erdos_ternary_2_of_gate (tailF_iff_gate.mp hTail)

/-- The residual input of the monolith is equivalent to the monolith's statement. -/
theorem tailF_iff_erdos_ternary_2 : TailF ↔ R1D.ErdosTernary2 :=
  tailF_iff_gate.trans (R2B.tree_gate_iff_gate.symm.trans R2B.erdos_ternary_2_iff_tree_gate.symm)

/-! ### Audit: axioms of the main theorems -/

#print axioms digit3_eq
#print axioms lteCoeff_eq
#print axioms pow4_three_power_lte_exact
#print axioms lteCoeff_mod3_one
#print axioms cut_word_e
#print axioms cut_word_succ
#print axioms omega_cut_factor
#print axioms cut_digits
#print axioms cut_word_decomp
#print axioms cut_word_linear
#print axioms cut_word_one
#print axioms window_lt_two
#print axioms window_two
#print axioms mul_mod_mul_left
#print axioms mod_add_mul_mod
#print axioms q_mod_nine_four
#print axioms q_mod_nine_seven
#print axioms four_pow_three_pow_mod9
#print axioms omegaGeoSum_mod9
#print axioms cut_word_mod9
#print axioms cut_word_mod_cubed
#print axioms sheet2_four
#print axioms sheet2_seven
#print axioms tail_window
#print axioms tail_clauses_of_quiet
#print axioms shadow_imp_tail
#print axioms base_500
#print axioms base_500_kernel
#print axioms base_500_mod
#print axioms gate_of_tailF
#print axioms tailF_of_gate
#print axioms tailF_iff_gate
#print axioms erdos_ternary_2_of_tailF
#print axioms tailF_iff_erdos_ternary_2

end R8C
