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
  Part 5 — kernel receipts for the clauses on the survivor classes of level 13 (the exponents above
     the base about which the survivor tree speaks): `tail_clauses_survivors` (every r ∈ surv 13 with
     500 < r and 1 ≤ v3 r ≤ 4 satisfies the tail, 1918 classes checked by modular arithmetic),
     `tail_window_zero` (the sheet-zero classes, 2044 of them, satisfy the sheet class, the cut-word
     window and the row condition up to column 12), the modular survivor tree `survMod 12 = level13`.

Refuted forms (exact arithmetic, `../scripts/r8c_check.py`):
  * "every survivor class r of level 13 with 500 < r satisfies OmegaTail r" — false. Smallest
    counterexample K = 1228 (v3 = 0): its fifth clause fails (4 ^ 1228 carries the digit 2 in column
    13). The sheet class fails only at K = 177147 = 3 ^ 11; the second and fourth clauses first fail
    at K = 5103 = 3 ^ 6 * 7 and the third and sixth at K = 16038 = 3 ^ 6 * 22 (columns 14 and 15,
    beyond the 13 columns that level 13 sees). The true forms are `tail_clauses_survivors`
    (1 ≤ v3 r ≤ 4: 1918 classes) and `tail_window_zero` (v3 r = 0: 2044 classes).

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

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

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
  have hsplit : m * a = m * (a % b) + (m * b) * (a / b) := by
    calc m * a = m * (b * (a / b) + a % b) := by rw [Nat.div_add_mod]
      _ = m * (a % b) + (m * b) * (a / b) := by nring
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
  have h1 : 3 ^ (s + 1) * (q core * e s * e s + 3 ^ (s + 1) * t)
      = 3 ^ (s + 1) * (q core * e s * e s) + 3 ^ (s + 1) * (3 ^ (s + 1) * t) :=
    Nat.mul_add _ _ _
  have h2 : 3 ^ (s + 1) * (3 ^ (s + 1) * t) = (3 ^ (s + 1) * 3 ^ (s + 1)) * t :=
    (Nat.mul_assoc (3 ^ (s + 1)) (3 ^ (s + 1)) t).symm
  have hsplit : 3 ^ (s + 1) * (q core * e s * e s + 3 ^ (s + 1) * t) =
      3 ^ (s + 1) * (q core * e s * e s) + 3 ^ (2 * s + 2) * t := by
    rw [h1, h2, pow3_sq s]
  rw [ht, hsplit, hm, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

/-- THE SECOND-SHEET GATE, FOUR-SHEET (the monolith's `omega_sheet2_gate_four`, contrapositive
form). If s ≥ 1, core ≡ 4 (mod 9) and the sheet word `e s * core` has digit 0 in column s + 2
(its window lies below 3 ^ (s + 2)), then the cut word has digit 2 in column s + 2, i.e. the power
4 ^ (3 ^ s * core) has digit 2 in column 2 s + 3. -/
theorem sheet2_four (s core : Nat) (hs : 1 ≤ s) (h4 : core % 9 = 4)
    (hx : (e s * core) % 3 ^ (s + 3) < 3 ^ (s + 2)) : d (s + 2) (omegaCutWord s core) = 2 := by
  have hM : 3 ^ (s + 3) = 3 ^ (s + 1) * 9 := by
    rw [show (9 : Nat) = 3 ^ 2 from by decide, ← Nat.pow_add]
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
          have h1 : d 2 (4 ^ ((3 ^ 0 * core) % 3 ^ 2)) = d 2 (4 ^ 7) := by
            rw [show (3 : Nat) ^ 2 = 9 from by decide, Nat.pow_zero, Nat.one_mul, h]
          have h2 : d 2 (4 ^ (3 ^ 0 * core)) = d 2 (4 ^ ((3 ^ 0 * core) % 3 ^ 2)) :=
            R4A.digits_below_mod' 2 (3 ^ 0 * core) 2 (Nat.le_refl 2)
          rw [h1] at h2
          rw [h2] at hd2
          exact hd2 (by decide)
        · exact Or.inr (Or.inr ⟨hs1, h⟩)
    · have hc2 : core % 3 = 2 := by
        have hlt3 : core % 3 < 3 := Nat.mod_lt _ (by decide)
        omega
      exfalso
      have hmod : 3 ^ s * core % 3 ^ (s + 1) = 3 ^ s * 2 := by
        rw [Nat.pow_succ, mul_mod_mul_left _ _ _ (three_pow_pos _) (by decide), hc2]
      have hk := low_digit_lift (3 ^ s * core) s 2 (Or.inr rfl) (by rw [hmod]; nring)
      exact hlow (s + 1) (by omega) hk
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
      rw [ht, hm, Nat.mul_assoc, Nat.add_mul_mod_self_left]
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
  have hW : ∀ i, d i (omegaCutWord s core) ≠ 2 := fun i hi => hq _ ((cut_digits s core i).trans hi)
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

/-! ### Part 5 — kernel receipts: the clauses on the survivor classes of level 13 -/

/-- The residue of the cut word modulo 3 ^ m read by modular arithmetic: for K = 3 ^ s * core,
`cutModB K s m = omegaCutWord s core % 3 ^ m` (`cut_mod_modPow`). -/
def cutModB (K s m : Nat) : Nat := (R7B.modPow 4 K (3 ^ (m + s + 1)) - 1) / 3 ^ (s + 1) % 3 ^ m

/-- The residue of the sheet word modulo 3 ^ (s + 3) read by modular arithmetic:
`sheetWordB s core = (e s * core) % 3 ^ (s + 3)` (`sheet_mod_modPow`). -/
def sheetWordB (s core : Nat) : Nat := cutModB (3 ^ s) s (s + 3) * core % 3 ^ (s + 3)

/-- THE CUT-WORD RESIDUE BY MODULAR ARITHMETIC. If `4 ^ E = 1 + 3 ^ (s + 1) * W` and m ≥ 1, then
`W % 3 ^ m = (modPow 4 E (3 ^ (m + s + 1)) - 1) / 3 ^ (s + 1) % 3 ^ m`: the residue of the power
modulo 3 ^ (m + s + 1) is `1 + 3 ^ (s + 1) * (W % 3 ^ m)`, so the kernel never forms 4 ^ E. -/
theorem cut_residue_modPow (E s m W : Nat) (hX : 4 ^ E = 1 + 3 ^ (s + 1) * W) (hm : 1 ≤ m) :
    W % 3 ^ m = (R7B.modPow 4 E (3 ^ (m + s + 1)) - 1) / 3 ^ (s + 1) % 3 ^ m := by
  rw [R7B.modPow_eval]
  have hpow : 3 ^ (m + s + 1) = 3 ^ (s + 1) * 3 ^ m := by rw [← Nat.pow_add]; congr 1; omega
  have hlt : W % 3 ^ m < 3 ^ m := Nat.mod_lt _ (three_pow_pos m)
  have h1 : 1 < 3 ^ (s + 1) := R5B.three_pow_succ_gt_one s
  have hmul : 3 ^ (s + 1) * (W % 3 ^ m) + 3 ^ (s + 1) ≤ 3 ^ (s + 1) * 3 ^ m := by
    have hle : 3 ^ (s + 1) * (W % 3 ^ m + 1) ≤ 3 ^ (s + 1) * 3 ^ m :=
      Nat.mul_le_mul_left _ (by omega)
    have heq : 3 ^ (s + 1) * (W % 3 ^ m + 1) = 3 ^ (s + 1) * (W % 3 ^ m) + 3 ^ (s + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [← heq]
    exact hle
  have h1M : 1 % (3 ^ (s + 1) * 3 ^ m) = 1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (three_pow_pos m)))
  have hA : 3 ^ (s + 1) * W % (3 ^ (s + 1) * 3 ^ m) = 3 ^ (s + 1) * (W % 3 ^ m) :=
    mul_mod_mul_left _ _ _ (three_pow_pos _) (three_pow_pos _)
  have hmod : (4 ^ E) % 3 ^ (m + s + 1) = 1 + 3 ^ (s + 1) * (W % 3 ^ m) := by
    rw [hpow, hX, Nat.add_mod, h1M, hA]
    apply Nat.mod_eq_of_lt
    omega
  rw [hmod, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (three_pow_pos _), Nat.mod_eq_of_lt hlt]

/-- The residue of e s modulo 3 ^ m by modular arithmetic (m ≥ 1). -/
theorem e_mod_modPow (s m : Nat) (hm : 1 ≤ m) : e s % 3 ^ m = cutModB (3 ^ s) s m :=
  cut_residue_modPow (3 ^ s) s m (e s) (pow4_3s_eq s) hm

/-- The residue of the cut word modulo 3 ^ m by modular arithmetic (m ≥ 1). -/
theorem cut_mod_modPow (s core m : Nat) (hm : 1 ≤ m) :
    omegaCutWord s core % 3 ^ m = cutModB (3 ^ s * core) s m :=
  cut_residue_modPow (3 ^ s * core) s m (omegaCutWord s core) (omega_cut_factor s core) hm

/-- The residue of the cut word at sheet zero. -/
theorem cut_mod_zero (r m : Nat) (hm : 1 ≤ m) : omegaCutWord 0 r % 3 ^ m = cutModB r 0 m := by
  have h := cut_mod_modPow 0 r m hm
  rwa [Nat.pow_zero, Nat.one_mul] at h

/-- The residue of the sheet word by modular arithmetic:
`(lteCoeff s * core) % 3 ^ (s + 3) = sheetWordB s core`. -/
theorem sheet_mod_modPow (s core : Nat) : (lteCoeff s * core) % 3 ^ (s + 3) = sheetWordB s core := by
  unfold sheetWordB
  rw [← e_mod_modPow s (s + 3) (by omega), ← lteCoeff_eq, Nat.mul_mod, R7B.mul_mod_right_cancel]

/-- LINEARITY OF THE SHEET WORD BELOW THE CUT MODULUS. For k ≤ s + 1 the sheet word and the cut word
have the same residue modulo 3 ^ k (the cut word is the sheet word plus a multiple of 3 ^ (s + 1)). -/
theorem sheet_word_mod (s core k : Nat) (hks : k ≤ s + 1) :
    (e s * core) % 3 ^ k = omegaCutWord s core % 3 ^ k := by
  obtain ⟨t, ht⟩ := cut_word_linear s core
  obtain ⟨m, hm⟩ := Nat.pow_dvd_pow 3 hks
  rw [ht, hm, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- The 3-adic valuation on fuel f: at most f divisions by 3. -/
def v3f : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, r => if r = 0 then 0 else if r % 3 = 0 then v3f f (r / 3) + 1 else 0

/-- THE FUELLED VALUATION IS THE VALUATION below 3 ^ f: `v3f f r = v3 r` for r < 3 ^ f. -/
theorem v3f_eq (f : Nat) : ∀ r : Nat, r < 3 ^ f → v3f f r = v3 r := by
  induction f with
  | zero =>
      intro r hr
      rw [Nat.pow_zero, Nat.lt_one_iff] at hr
      subst hr
      simp only [v3f, v3]
  | succ f ih =>
      intro r hr
      by_cases hr0 : r = 0
      · subst hr0
        show (if (0 : Nat) = 0 then 0 else if (0 : Nat) % 3 = 0 then v3f f (0 / 3) + 1 else 0) = v3 0
        rw [if_pos rfl]
        simp only [v3]
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        show (if n + 1 = 0 then 0 else if (n + 1) % 3 = 0 then v3f f ((n + 1) / 3) + 1 else 0) = v3 (n + 1)
        rw [if_neg (Nat.succ_ne_zero n)]
        by_cases hd : (n + 1) % 3 = 0
        · have hpow : 3 ^ (f + 1) = 3 ^ f * 3 := Nat.pow_succ 3 f
          have hdiv : (n + 1) / 3 * 3 = n + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)
          rw [hpow] at hr
          have hr' : (n + 1) / 3 * 3 < 3 ^ f * 3 := by rw [hdiv]; exact hr
          rw [if_pos hd, ih ((n + 1) / 3) (Nat.lt_of_mul_lt_mul_right hr'), v3_of_dvd hd]
        · rw [if_neg hd, v3_of_not_dvd hd]

/-- Filters with pointwise equal predicates are equal. -/
theorem filter_congr {α : Type} {p q : α → Bool} : ∀ (l : List α), (∀ x ∈ l, p x = q x) →
    l.filter p = l.filter q := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
      intro h
      rw [List.filter_cons, List.filter_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- The lifts of r that stay quiet at column n + 1, read by modular arithmetic (`R7B.digitMod`). -/
def liftsMod (n r : Nat) : List Nat :=
  (List.range 3).filter (fun t => R7B.digitMod (lift n r t) (n + 1) != 2)

/-- The modular lifts, as class points. -/
def liftResMod (n r : Nat) : List Nat := (liftsMod n r).map (lift n r)

/-- THE SURVIVOR TREE BY MODULAR ARITHMETIC: `survMod n = surv (n + 1)` (`survMod_eq`). -/
def survMod : Nat → List Nat
  | 0 => [0]
  | n + 1 => (survMod n).flatMap (liftResMod n)

/-- The modular lifts are the lifts of quiet_tree.lean. -/
theorem liftsMod_eq (n r : Nat) : liftsMod n r = lifts n r := by
  unfold liftsMod lifts
  apply filter_congr
  intro t _
  simp only [R7B.digitMod_eq]

/-- The modular lift points are the lift points of quiet_tree.lean. -/
theorem liftResMod_eq (n r : Nat) : liftResMod n r = liftRes n r := by
  unfold liftResMod liftRes
  rw [liftsMod_eq n r]

/-- The survivor tree by modular arithmetic is the survivor tree: `survMod n = surv (n + 1)`. -/
theorem survMod_eq : ∀ n : Nat, survMod n = surv (n + 1)
  | 0 => rfl
  | n + 1 => by
      rw [show survMod (n + 1) = (survMod n).flatMap (liftResMod n) from rfl, surv_succ, ← survMod_eq n,
        show liftResMod n = liftRes n from funext fun r => liftResMod_eq n r]

/-- The 4096 survivor classes of level 13 (the members of `surv 13`), in the tree order of `surv`. -/
def level13 : List Nat :=
  [0, 177147, 236196, 413343, 78732, 433026, 137781, 314928, 203391, 380538, 144342, 498636, 45927, 400221, 104976, 282123,
   244944, 422091, 126846, 481140, 48114, 225261, 343359, 520506, 15309, 192456, 310554, 487701, 212139, 389286, 94041, 448335,
   81648, 258795, 317844, 494991, 219429, 396576, 160380, 514674, 16038, 193185, 252234, 429381, 114453, 291600, 350649, 527796,
   5103, 359397, 64152, 241299, 103518, 457812, 162567, 339714, 70713, 425007, 129762, 306909, 31347, 208494, 326592, 503739,
   204363, 381510, 86265, 440559, 105948, 283095, 342144, 519291, 73143, 250290, 309339, 486486, 53460, 407754, 171558, 348705,
   5346, 359640, 64395, 241542, 261225, 438372, 143127, 497421, 38151, 392445, 97200, 274347, 294030, 471177, 175932, 530226,
   178848, 355995, 119799, 474093, 21384, 375678, 80433, 257580, 211653, 388800, 152604, 506898, 54189, 408483, 113238, 290385,
   23571, 200718, 318816, 495963, 220401, 397548, 102303, 456597, 187596, 364743, 69498, 423792, 286011, 463158, 167913, 522207,
   28755, 205902, 324000, 501147, 225585, 402732, 107487, 461781, 192780, 369927, 74682, 428976, 291195, 468342, 173097, 527391,
   4698, 181845, 240894, 418041, 103113, 280260, 339309, 516456, 17820, 372114, 135918, 313065, 37503, 214650, 273699, 450846,
   198612, 375759, 80514, 434808, 100197, 277344, 336393, 513540, 67392, 244539, 303588, 480735, 47709, 402003, 165807, 342954,
   32400, 386694, 91449, 268596, 288279, 465426, 170181, 524475, 255474, 432621, 137376, 491670, 58644, 235791, 353889, 531036,
   567, 354861, 59616, 236763, 256446, 433593, 138348, 492642, 26811, 203958, 322056, 499203, 223641, 400788, 105543, 459837,
   11502, 188649, 247698, 424845, 90234, 444528, 149283, 326430, 214893, 392040, 155844, 510138, 57429, 411723, 116478, 293625,
   185004, 362151, 125955, 480249, 27540, 381834, 86589, 263736, 93150, 447444, 152199, 329346, 53784, 230931, 349029, 526176,
   259362, 436509, 141264, 495558, 42849, 397143, 160947, 338094, 193752, 370899, 75654, 429948, 292167, 469314, 174069, 528363,
   7398, 184545, 302643, 479790, 204228, 381375, 86130, 440424, 269838, 446985, 151740, 506034, 53325, 407619, 171423, 348570,
   5211, 182358, 241407, 418554, 103626, 280773, 339822, 516969, 18333, 372627, 136431, 313578, 38016, 215163, 274212, 451359,
   60615, 414909, 119664, 296811, 218079, 395226, 159030, 513324, 14688, 191835, 250884, 428031, 93420, 447714, 152469, 329616,
   180900, 358047, 62802, 417096, 82485, 259632, 318681, 495828, 29997, 384291, 148095, 325242, 49680, 226827, 285876, 463023,
   22464, 199611, 258660, 435807, 101196, 455490, 160245, 337392, 193050, 370197, 134001, 488295, 55269, 232416, 291465, 468612,
   4968, 359262, 123066, 300213, 221481, 398628, 103383, 457677, 188676, 365823, 70578, 424872, 90261, 267408, 326457, 503604,
   244809, 421956, 126711, 481005, 47979, 225126, 343224, 520371, 15174, 192321, 310419, 487566, 212004, 389151, 93906, 448200,
   26109, 380403, 144207, 321354, 45792, 222939, 281988, 459135, 78597, 255744, 314793, 491940, 58914, 413208, 177012, 354159,
   2376, 179523, 297621, 474768, 199206, 376353, 81108, 435402, 264816, 441963, 146718, 501012, 48303, 402597, 166401, 343548,
   11124, 365418, 70173, 247320, 109539, 463833, 168588, 345735, 76734, 431028, 135783, 312930, 37368, 214515, 332613, 509760,
   198477, 375624, 80379, 434673, 100062, 277209, 336258, 513405, 14769, 369063, 132867, 310014, 231282, 408429, 113184, 467478,
   65070, 242217, 301266, 478413, 202851, 379998, 143802, 498096, 32265, 209412, 268461, 445608, 110997, 465291, 170046, 347193,
   432, 354726, 59481, 236628, 98847, 453141, 157896, 335043, 190701, 367848, 131652, 485946, 33237, 387531, 92286, 269433,
   24489, 201636, 319734, 496881, 221319, 398466, 103221, 457515, 188514, 365661, 70416, 424710, 286929, 464076, 168831, 523125,
   20844, 197991, 257040, 434187, 99576, 453870, 158625, 335772, 66771, 421065, 125820, 302967, 224235, 401382, 165186, 519480,
   187056, 364203, 68958, 423252, 88641, 265788, 324837, 501984, 36153, 390447, 154251, 331398, 55836, 232983, 292032, 469179,
   236232, 413379, 118134, 472428, 39402, 216549, 334647, 511794, 6597, 360891, 124695, 301842, 26280, 203427, 262476, 439623,
   87516, 441810, 146565, 323712, 48150, 225297, 343395, 520542, 15345, 369639, 133443, 310590, 231858, 409005, 113760, 468054,
   3681, 180828, 298926, 476073, 200511, 377658, 82413, 436707, 88974, 266121, 325170, 502317, 226755, 403902, 167706, 522000,
   12429, 189576, 307674, 484821, 51795, 406089, 110844, 287991, 196137, 373284, 78039, 432333, 97722, 274869, 333918, 511065,
   177669, 354816, 118620, 472914, 39888, 217035, 276084, 453231, 7083, 361377, 66132, 243279, 262962, 440109, 144864, 499158,
   11457, 365751, 70506, 247653, 109872, 464166, 168921, 346068, 254214, 431361, 136116, 490410, 37701, 391995, 155799, 332946,
   204642, 381789, 145593, 499887, 47178, 401472, 106227, 283374, 191520, 368667, 73422, 427716, 289935, 467082, 171837, 526131,
   3438, 180585, 298683, 475830, 42804, 397098, 101853, 279000, 75609, 252756, 311805, 488952, 213390, 390537, 154341, 508635,
   184635, 361782, 66537, 420831, 86220, 263367, 322416, 499563, 210879, 388026, 151830, 506124, 53415, 407709, 112464, 289611,
   81846, 258993, 318042, 495189, 219627, 396774, 160578, 514872, 193383, 370530, 75285, 429579, 291798, 468945, 173700, 527994,
   3843, 180990, 299088, 476235, 43209, 397503, 102258, 279405, 187551, 364698, 69453, 423747, 89136, 266283, 325332, 502479,
   209421, 386568, 150372, 504666, 51957, 406251, 111006, 288153, 196299, 373446, 78201, 432495, 294714, 471861, 176616, 530910,
   258507, 435654, 140409, 494703, 41994, 396288, 160092, 337239, 15750, 370044, 74799, 251946, 114165, 468459, 173214, 350361,
   181962, 359109, 122913, 477207, 44181, 221328, 280377, 457524, 11376, 365670, 70425, 247572, 267255, 444402, 149157, 503451,
   8460, 362754, 67509, 244656, 264339, 441486, 146241, 500535, 34704, 388998, 152802, 329949, 54387, 231534, 290583, 467730,
   183420, 360567, 124371, 478665, 45639, 222786, 281835, 458982, 255591, 432738, 137493, 491787, 39078, 393372, 157176, 334323,
   19746, 196893, 314991, 492138, 216576, 393723, 98478, 452772, 6624, 183771, 242820, 419967, 105039, 282186, 341235, 518382,
   30681, 384975, 89730, 266877, 286560, 463707, 168462, 522756, 76608, 253755, 312804, 489951, 56925, 411219, 175023, 352170,
   7353, 361647, 66402, 243549, 263232, 440379, 145134, 499428, 33597, 387891, 151695, 328842, 53280, 230427, 289476, 466623,
   81711, 258858, 317907, 495054, 219492, 396639, 160443, 514737, 193248, 370395, 75150, 429444, 291663, 468810, 173565, 527859,
   22905, 200052, 259101, 436248, 101637, 455931, 160686, 337833, 245979, 423126, 127881, 482175, 49149, 226296, 344394, 521541,
   189117, 366264, 130068, 484362, 31653, 385947, 90702, 267849, 274410, 451557, 156312, 510606, 57897, 412191, 175995, 353142,
   8325, 362619, 67374, 244521, 106740, 461034, 165789, 342936, 251082, 428229, 132984, 487278, 34569, 388863, 152667, 329814,
   25821, 202968, 321066, 498213, 222651, 399798, 104553, 458847, 78309, 432603, 137358, 314505, 235773, 412920, 176724, 531018,
   177534, 354681, 118485, 472779, 39753, 216900, 275949, 453096, 249705, 426852, 131607, 485901, 33192, 387486, 151290, 328437,
   24444, 201591, 319689, 496836, 221274, 398421, 103176, 457470, 11322, 188469, 247518, 424665, 109737, 286884, 345933, 523080,
   67455, 421749, 126504, 303651, 224919, 402066, 165870, 520164, 14967, 192114, 310212, 487359, 211797, 388944, 93699, 447993,
   240228, 417375, 122130, 476424, 23715, 378009, 141813, 318960, 95886, 450180, 154935, 332082, 56520, 233667, 351765, 528912,
   630, 354924, 59679, 236826, 99045, 453339, 158094, 335241, 243387, 420534, 125289, 479583, 26874, 381168, 144972, 322119,
   29061, 383355, 88110, 265257, 284940, 462087, 166842, 521136, 74988, 252135, 311184, 488331, 55305, 409599, 173403, 350550,
   180693, 357840, 121644, 475938, 42912, 220059, 279108, 456255, 252864, 430011, 134766, 489060, 36351, 390645, 154449, 331596,
   182880, 360027, 64782, 419076, 84465, 261612, 320661, 497808, 209124, 386271, 150075, 504369, 51660, 405954, 110709, 287856,
   19695, 373989, 137793, 314940, 39378, 393672, 98427, 275574, 6573, 360867, 124671, 301818, 45939, 400233, 104988, 282135,
   10947, 188094, 306192, 483339, 50313, 227460, 286509, 463656, 17508, 194655, 312753, 489900, 37191, 214338, 273387, 450534,
   79473, 433767, 138522, 315669, 40107, 394401, 158205, 335352, 66351, 420645, 125400, 302547, 46668, 400962, 164766, 341913,
   245685, 422832, 127587, 481881, 226002, 403149, 166953, 521247, 252246, 429393, 134148, 488442, 212880, 390027, 153831, 508125,
   1227, 178374, 237423, 414570, 276789, 453936, 158691, 512985, 7788, 184935, 243984, 421131, 263667, 440814, 145569, 499863,
   9975, 364269, 69024, 246171, 88707, 265854, 324903, 502050, 95268, 272415, 331464, 508611, 55902, 233049, 351147, 528294,
   10704, 364998, 128802, 305949, 30387, 384681, 89436, 266583, 36948, 391242, 95997, 273144, 115680, 292827, 351876, 529023,
   183477, 360624, 124428, 478722, 203160, 380307, 85062, 439356, 216282, 393429, 98184, 452478, 117867, 472161, 176916, 354063,
   93, 177240, 236289, 413436, 275655, 452802, 157557, 511851, 13215, 190362, 249411, 426558, 269094, 446241, 150996, 505290,
   181614, 358761, 63516, 417810, 102882, 457176, 161931, 339078, 188175, 365322, 70077, 424371, 89760, 444054, 148809, 325956,
   822, 355116, 118920, 296067, 40188, 394482, 99237, 276384, 13944, 368238, 132042, 309189, 33627, 387921, 92676, 269823,
   180156, 357303, 121107, 475401, 219522, 396669, 101424, 455718, 186717, 363864, 127668, 481962, 206400, 383547, 88302, 442596,
   256944, 434091, 138846, 493140, 217578, 394725, 158529, 512823, 250383, 427530, 132285, 486579, 230700, 407847, 171651, 525945,
   81984, 259131, 318180, 495327, 42618, 219765, 337863, 515010, 68862, 246009, 305058, 482205, 49179, 226326, 344424, 521571,
   200811, 377958, 82713, 437007, 102396, 456690, 161445, 338592, 187689, 364836, 69591, 423885, 108957, 463251, 168006, 345153,
   12729, 189876, 248925, 426072, 288291, 465438, 170193, 524487, 19290, 196437, 255486, 432633, 275169, 452316, 157071, 511365,
   19803, 374097, 137901, 315048, 39486, 393780, 98535, 275682, 6681, 360975, 124779, 301926, 46047, 400341, 105096, 282243,
   188202, 365349, 129153, 483447, 227568, 404715, 109470, 463764, 194763, 371910, 135714, 490008, 214446, 391593, 96348, 450642,
   20532, 374826, 79581, 256728, 99264, 276411, 335460, 512607, 7410, 361704, 66459, 243606, 105825, 282972, 342021, 519168,
   9597, 186744, 245793, 422940, 285159, 462306, 167061, 521355, 16158, 193305, 252354, 429501, 272037, 449184, 153939, 508233,
   178239, 355386, 60141, 414435, 99507, 453801, 158556, 335703, 184800, 361947, 66702, 420996, 86385, 440679, 145434, 322581,
   9840, 364134, 68889, 246036, 88572, 265719, 324768, 501915, 95133, 272280, 331329, 508476, 55767, 232914, 351012, 528159,
   69618, 246765, 305814, 482961, 30252, 207399, 325497, 502644, 36813, 213960, 332058, 509205, 56496, 233643, 292692, 469839,
   242391, 419538, 124293, 478587, 203025, 380172, 143976, 498270, 216147, 393294, 157098, 511392, 235830, 412977, 117732, 472026,
   27417, 381711, 86466, 263613, 106149, 283296, 342345, 519492, 14295, 368589, 73344, 250491, 112710, 289857, 348906, 526053,
   23043, 200190, 259239, 436386, 278922, 456069, 160824, 515118, 16482, 193629, 252678, 429825, 292044, 469191, 173946, 528240,
   82821, 259968, 319017, 496164, 43455, 220602, 338700, 515847, 76260, 253407, 312456, 489603, 56577, 233724, 351822, 528969,
   262155, 439302, 144057, 498351, 222789, 399936, 163740, 518034, 249033, 426180, 130935, 485229, 229350, 406497, 170301, 524595,
   66297, 243444, 302493, 479640, 46614, 223761, 341859, 519006, 72858, 250005, 309054, 486201, 33492, 210639, 328737, 505884,
   239070, 416217, 120972, 475266, 219387, 396534, 160338, 514632, 252192, 429339, 134094, 488388, 212826, 389973, 153777, 508071,
   4332, 358626, 63381, 240528, 102747, 279894, 338943, 516090, 17454, 371748, 76503, 253650, 96186, 273333, 332382, 509529,
   6519, 183666, 242715, 419862, 282081, 459228, 163983, 518277, 13080, 190227, 249276, 426423, 268959, 446106, 150861, 505155,
   20784, 375078, 138882, 316029, 40467, 394761, 99516, 276663, 14223, 191370, 309468, 486615, 53589, 230736, 289785, 466932,
   82020, 436314, 141069, 318216, 42654, 396948, 160752, 337899, 246045, 423192, 127947, 482241, 226362, 403509, 167313, 521607,
   4017, 358311, 63066, 240213, 82749, 259896, 318945, 496092, 89310, 443604, 148359, 325506, 49944, 404238, 168042, 345189,
   209595, 386742, 91497, 445791, 111180, 465474, 170229, 347376, 19326, 196473, 255522, 432669, 294888, 472035, 176790, 531084,
   7176, 184323, 243372, 420519, 282738, 459885, 164640, 518934, 13737, 368031, 72786, 249933, 92469, 269616, 328665, 505812,
   179949, 357096, 120900, 475194, 219315, 396462, 101217, 455511, 15924, 370218, 134022, 311169, 35607, 389901, 94656, 271803,
   63309, 240456, 299505, 476652, 23943, 201090, 319188, 496335, 214212, 391359, 155163, 509457, 233895, 411042, 115797, 470091,
   6447, 360741, 65496, 242643, 85179, 262326, 321375, 498522, 91740, 446034, 150789, 327936, 52374, 406668, 170472, 347619,
   939, 178086, 237135, 414282, 256818, 433965, 138720, 493014, 86232, 263379, 322428, 499575, 46866, 224013, 342111, 519258,
   31557, 385851, 149655, 326802, 51240, 405534, 110289, 287436, 195582, 372729, 136533, 490827, 234948, 412095, 116850, 471144,
   1668, 178815, 237864, 415011, 277230, 454377, 159132, 513426, 8229, 362523, 67278, 244425, 86961, 264108, 323157, 500304,
   10416, 364710, 128514, 305661, 30099, 384393, 89148, 266295, 213807, 390954, 95709, 450003, 115392, 469686, 174441, 351588,
   85989, 440283, 145038, 322185, 46623, 400917, 164721, 341868, 250014, 427161, 131916, 486210, 230331, 407478, 171282, 525576,
   24753, 379047, 142851, 319998, 44436, 398730, 103485, 280632, 18192, 195339, 313437, 490584, 57558, 234705, 293754, 470901,
   185862, 363009, 67764, 422058, 107130, 461424, 166179, 343326, 15276, 192423, 251472, 428619, 271155, 448302, 153057, 507351,
   4341, 358635, 122439, 299586, 43707, 398001, 102756, 279903, 17463, 194610, 312708, 489855, 37146, 214293, 273342, 450489,
   245262, 422409, 127164, 481458, 225579, 402726, 166530, 520824, 74676, 251823, 310872, 488019, 35310, 212457, 330555, 507702,
   4692, 181839, 240888, 418035, 280254, 457401, 162156, 516450, 194961, 372108, 76863, 431157, 96546, 450840, 155595, 332742,
   86340, 263487, 322536, 499683, 46974, 224121, 342219, 519366, 73218, 427512, 132267, 309414, 53535, 407829, 171633, 348780,
   202251, 379398, 143202, 497496, 221934, 399081, 103836, 458130, 18543, 372837, 136641, 313788, 57909, 412203, 116958, 294105,
   60339, 237486, 296535, 473682, 40656, 217803, 335901, 513048, 66900, 421194, 125949, 303096, 27534, 381828, 145632, 322779,
   12225, 366519, 130323, 307470, 31908, 386202, 90957, 268104, 215616, 392763, 97518, 451812, 117201, 471495, 176250, 353397,
   21702, 198849, 257898, 435045, 277581, 454728, 159483, 513777, 8580, 362874, 67629, 244776, 106995, 284142, 343191, 520338,
   187914, 365061, 128865, 483159, 227280, 404427, 109182, 463476, 17328, 194475, 312573, 489720, 37011, 214158, 273207, 450354,
   177384, 354531, 59286, 413580, 98652, 452946, 157701, 334848, 13359, 367653, 72408, 249555, 92091, 269238, 328287, 505434,
   63660, 417954, 122709, 299856, 43977, 398271, 162075, 339222, 247368, 424515, 129270, 483564, 208002, 385149, 148953, 503247,
   20649, 197796, 315894, 493041, 40332, 217479, 276528, 453675, 191235, 368382, 132186, 486480, 230601, 407748, 112503, 466797,
   81885, 436179, 140934, 318081, 42519, 396813, 160617, 337764, 245910, 423057, 127812, 482106, 226227, 403374, 167178, 521472,
   21135, 198282, 316380, 493527, 40818, 217965, 277014, 454161, 8013, 362307, 126111, 303258, 47379, 401673, 106428, 283575,
   246396, 423543, 128298, 482592, 226713, 403860, 167664, 521958, 75810, 252957, 312006, 489153, 36444, 213591, 331689, 508836,
   30612, 384906, 89661, 266808, 109344, 286491, 345540, 522687, 194637, 371784, 76539, 430833, 115905, 470199, 174954, 352101,
   26238, 380532, 144336, 321483, 45921, 400215, 104970, 282117, 19677, 196824, 314922, 492069, 59043, 236190, 295239, 472386,
   1, 177148, 59050, 236197, 19684, 373978, 78733, 433027, 183709, 360856, 124660, 301807, 26245, 203392, 144343, 498637,
   61237, 238384, 120286, 297433, 218701, 395848, 277750, 454897, 185896, 363043, 244945, 422092, 48115, 402409, 343360, 520507,
   20413, 197560, 79462, 256609, 40096, 394390, 99145, 453439, 72901, 427195, 131950, 486244, 269731, 446878, 328780, 505927,
   239113, 416260, 298162, 475309, 81649, 258796, 140698, 317845, 16039, 193186, 134137, 488431, 114454, 291601, 173503, 350650,
   183952, 361099, 243001, 420148, 26488, 203635, 85537, 262684, 13366, 367660, 308611, 485758, 210196, 387343, 151147, 328294,
   24301, 201448, 142399, 496693, 43984, 398278, 339229, 516376, 89911, 267058, 148960, 326107, 109594, 463888, 168643, 522937,
   79705, 256852, 138754, 315901, 99388, 453682, 158437, 512731, 204364, 381511, 263413, 440560, 46900, 224047, 105949, 283096,
   5347, 359641, 64396, 418690, 44713, 221860, 162811, 517105, 38152, 392446, 97201, 451495, 234982, 412129, 294031, 471178,
   21952, 199099, 81001, 258148, 41635, 395929, 100684, 454978, 205660, 382807, 146611, 323758, 48196, 225343, 166294, 520588,
   240652, 417799, 299701, 476848, 83188, 260335, 142237, 319384, 11017, 365311, 70066, 424360, 207847, 384994, 266896, 444043,
   8101, 362395, 303346, 480493, 204931, 382078, 145882, 323029, 73711, 428005, 132760, 487054, 270541, 447688, 329590, 506737,
   10288, 364582, 69337, 423631, 49654, 226801, 167752, 522046, 16849, 193996, 134947, 489241, 115264, 292411, 174313, 351460,
   6886, 184033, 124984, 479278, 105301, 282448, 164350, 341497, 72496, 249643, 131545, 308692, 229960, 407107, 289009, 466156,
   28756, 383050, 324001, 501148, 225586, 402733, 166537, 343684, 94366, 448660, 153415, 507709, 291196, 468343, 350245, 527392,
   198613, 375760, 257662, 434809, 41149, 218296, 100198, 277345, 73954, 251101, 133003, 310150, 93637, 447931, 152686, 506980,
   32401, 386695, 91450, 445744, 229231, 406378, 288280, 465427, 38962, 216109, 157060, 511354, 58645, 412939, 353890, 531037,
   61993, 416287, 121042, 475336, 42310, 219457, 101359, 278506, 9505, 186652, 68554, 245701, 226018, 403165, 166969, 344116,
   83863, 261010, 142912, 320059, 103546, 457840, 162595, 516889, 208522, 385669, 267571, 444718, 51058, 228205, 110107, 287254,
   180820, 357967, 239869, 417016, 23356, 200503, 82405, 259552, 75844, 430138, 134893, 489187, 56161, 233308, 115210, 292357,
   64909, 242056, 123958, 301105, 222373, 399520, 281422, 458569, 97714, 274861, 156763, 333910, 117397, 471691, 176446, 530740,
   79246, 256393, 138295, 315442, 98929, 453223, 157978, 512272, 203905, 381052, 262954, 440101, 46441, 223588, 105490, 282637,
   4888, 182035, 63937, 241084, 221401, 398548, 162352, 339499, 37693, 214840, 96742, 273889, 57376, 411670, 116425, 470719,
   60292, 237439, 119341, 296488, 217756, 394903, 276805, 453952, 93097, 270244, 152146, 329293, 112780, 467074, 171829, 526123,
   71227, 425521, 130276, 484570, 51544, 228691, 110593, 287740, 18739, 195886, 77788, 254935, 235252, 412399, 176203, 353350,
   183817, 360964, 242866, 420013, 46036, 400330, 341281, 518428, 13231, 367525, 308476, 485623, 111646, 465940, 170695, 524989,
   4483, 358777, 299728, 476875, 201313, 378460, 142264, 319411, 70093, 424387, 129142, 483436, 266923, 444070, 325972, 503119,
   177985, 355132, 237034, 414181, 20521, 197668, 79570, 256717, 7399, 361693, 302644, 479791, 204229, 381376, 145180, 322327,
   261091, 438238, 320140, 497287, 103627, 280774, 162676, 339823, 195481, 372628, 136432, 313579, 38017, 215164, 156115, 510409,
   197425, 374572, 138376, 315523, 39961, 217108, 158059, 512353, 13717, 190864, 72766, 249913, 33400, 387694, 92449, 446743,
   179929, 357076, 238978, 416125, 22465, 199612, 81514, 258661, 74953, 429247, 134002, 488296, 55270, 232417, 114319, 291466,
   61102, 238249, 120151, 297298, 218566, 395713, 277615, 454762, 185761, 362908, 244810, 421957, 47980, 402274, 343225, 520372,
   6427, 360721, 301672, 478819, 203257, 380404, 144208, 321355, 19549, 196696, 78598, 255745, 236062, 413209, 177013, 354160,
   59788, 414082, 118837, 473131, 256618, 433765, 315667, 492814, 7300, 361594, 66349, 420643, 204130, 381277, 263179, 440326,
   24796, 201943, 83845, 260992, 44479, 398773, 103528, 457822, 77284, 254431, 136333, 313480, 96967, 451261, 156016, 510310,
   178615, 355762, 119566, 296713, 21151, 198298, 139249, 493543, 14590, 191737, 73639, 250786, 231103, 408250, 172054, 349201,
   12403, 366697, 71452, 425746, 209233, 386380, 268282, 445429, 18964, 373258, 314209, 491356, 215794, 392941, 156745, 333892,
   496, 354790, 59545, 413839, 39862, 217009, 157960, 512254, 7057, 361351, 302302, 479449, 105472, 459766, 164521, 518815,
   22366, 376660, 317611, 494758, 219196, 396343, 160147, 337294, 265123, 442270, 324172, 501319, 107659, 284806, 166708, 343855,
   60274, 237421, 119323, 296470, 217738, 394885, 276787, 453934, 270226, 447373, 329275, 506422, 112762, 289909, 171811, 348958,
   23095, 200242, 82144, 259291, 42778, 397072, 101827, 456121, 75583, 252730, 134632, 311779, 95266, 449560, 154315, 508609,
   27388, 204535, 86437, 263584, 47071, 401365, 106120, 460414, 33949, 211096, 152047, 506341, 53632, 407926, 348877, 526024,
   9892, 364186, 68941, 423235, 206722, 383869, 265771, 442918, 16453, 370747, 311698, 488845, 213283, 390430, 154234, 331381,
   21556, 198703, 139654, 493948, 41239, 395533, 336484, 513631, 87166, 441460, 146215, 500509, 283996, 461143, 343045, 520192,
   4060, 358354, 299305, 476452, 200890, 378037, 141841, 318988, 246817, 423964, 305866, 483013, 89353, 266500, 148402, 325549,
   185095, 362242, 244144, 421291, 47314, 401608, 342559, 519706, 191656, 368803, 132607, 309754, 290071, 467218, 349120, 526267,
   5761, 182908, 64810, 241957, 25444, 379738, 84493, 438787, 12322, 189469, 130420, 484714, 32005, 386299, 327250, 504397,
   179263, 356410, 120214, 297361, 277678, 454825, 336727, 513874, 67726, 244873, 126775, 303922, 225190, 402337, 284239, 461386,
   65539, 419833, 124588, 478882, 262369, 439516, 321418, 498565, 19612, 373906, 314857, 492004, 118027, 472321, 177076, 531370,
   177427, 354574, 118378, 295525, 275842, 452989, 334891, 512038, 33085, 387379, 328330, 505477, 229915, 407062, 170866, 348013,
   81199, 435493, 140248, 494542, 278029, 455176, 337078, 514225, 15589, 192736, 133687, 487981, 35272, 389566, 330517, 507664,
   204400, 381547, 263449, 440596, 46936, 224083, 105985, 283132, 210961, 388108, 151912, 329059, 53497, 230644, 171595, 525889,
   9757, 364051, 68806, 423100, 206587, 383734, 265636, 442783, 16318, 370612, 311563, 488710, 213148, 390295, 154099, 331246,
   59572, 413866, 118621, 472915, 39889, 217036, 98938, 276085, 92377, 269524, 151426, 328573, 112060, 466354, 171109, 525403,
   11458, 365752, 306703, 483850, 109873, 464167, 168922, 523216, 254215, 431362, 313264, 490411, 57385, 411679, 116434, 470728,
   27496, 204643, 145594, 499888, 47179, 401473, 342424, 519571, 93106, 447400, 152155, 506449, 289936, 467083, 348985, 526132,
   182773, 359920, 241822, 418969, 44992, 399286, 340237, 517384, 189334, 366481, 130285, 307432, 287749, 464896, 346798, 523945,
   184636, 361783, 243685, 420832, 27172, 204319, 86221, 263368, 191197, 368344, 132148, 309295, 33733, 210880, 151831, 506125,
   186823, 363970, 245872, 423019, 49042, 403336, 344287, 521434, 193384, 370531, 134335, 311482, 291799, 468946, 350848, 527995,
   237853, 415000, 296902, 474049, 80389, 257536, 139438, 316585, 185365, 362512, 244414, 421561, 27901, 205048, 86950, 264097,
   240040, 417187, 299089, 476236, 43210, 397504, 102259, 456553, 187552, 364699, 246601, 423748, 49771, 404065, 345016, 522163,
   7732, 362026, 66781, 421075, 204562, 381709, 263611, 440758, 14293, 368587, 309538, 486685, 211123, 388270, 152074, 329221,
   202375, 379522, 261424, 438571, 44911, 222058, 103960, 281107, 208936, 386083, 149887, 327034, 51472, 228619, 169570, 523864,
   60949, 415243, 119998, 474292, 257779, 434926, 316828, 493975, 8461, 362755, 67510, 421804, 205291, 382438, 264340, 441487,
   203104, 380251, 262153, 439300, 45640, 222787, 104689, 281836, 255592, 432739, 314641, 491788, 98128, 275275, 157177, 334324,
   4, 177151, 59053, 236200, 196834, 373981, 255883, 433030, 242761, 419908, 301810, 478957, 85297, 439591, 144346, 498640,
   80923, 435217, 139972, 494266, 100606, 277753, 159655, 336802, 205582, 382729, 146533, 323680, 48118, 402412, 343363, 520510,
   26977, 381271, 322222, 499369, 46660, 223807, 164758, 519052, 33538, 210685, 92587, 269734, 230368, 407515, 289417, 466564,
   68530, 422824, 127579, 481873, 225994, 403141, 285043, 462190, 193189, 370336, 134140, 311287, 114457, 468751, 173506, 527800,
   8995, 363289, 304240, 481387, 107410, 284557, 166459, 343606, 15556, 192703, 74605, 251752, 54922, 409216, 350167, 527314,
   11182, 188329, 70231, 247378, 208012, 385159, 267061, 444208, 253939, 431086, 312988, 490135, 96475, 450769, 155524, 509818,
   199993, 377140, 140944, 318091, 42529, 396823, 337774, 514921, 75334, 429628, 134383, 488677, 95017, 272164, 154066, 331213,
   241546, 418693, 300595, 477742, 44716, 221863, 103765, 280912, 38155, 392449, 333400, 510547, 57838, 234985, 175936, 530230,
   166, 177313, 59215, 236362, 196996, 374143, 256045, 433192, 242923, 420070, 301972, 479119, 85459, 439753, 144508, 498802,
   81085, 435379, 140134, 494428, 100768, 277915, 159817, 336964, 205744, 382891, 146695, 323842, 48280, 402574, 343525, 520672,
   178771, 355918, 237820, 414967, 21307, 375601, 80356, 434650, 191893, 369040, 132844, 309991, 113161, 467455, 172210, 526504,
   32242, 209389, 91291, 268438, 229072, 406219, 288121, 465268, 274999, 452146, 334048, 511195, 117535, 471829, 176584, 530878,
   239764, 416911, 298813, 475960, 42934, 220081, 101983, 279130, 10129, 187276, 128227, 482521, 285691, 462838, 344740, 521887,
   5755, 182902, 123853, 478147, 202585, 379732, 143536, 320683, 189463, 366610, 248512, 425659, 31999, 386293, 91048, 445342,
   10858, 188005, 69907, 247054, 207688, 384835, 266737, 443884, 253615, 430762, 312664, 489811, 96151, 450445, 155200, 509494,
   91777, 446071, 150826, 505120, 111460, 288607, 170509, 347656, 216436, 393583, 157387, 334534, 58972, 413266, 354217, 531364,
   20686, 197833, 138784, 493078, 217516, 394663, 158467, 335614, 250321, 427468, 309370, 486517, 92857, 447151, 151906, 506200,
   62239, 416533, 121288, 475582, 219703, 396850, 278752, 455899, 35995, 213142, 154093, 508387, 232825, 409972, 173776, 350923,
   1732, 356026, 60781, 415075, 218245, 395392, 159196, 336343, 67342, 244489, 126391, 303538, 47659, 401953, 106708, 461002,
   62968, 417262, 122017, 476311, 82651, 259798, 141700, 318847, 187627, 364774, 128578, 305725, 30163, 384457, 325408, 502555,
   62482, 416776, 121531, 475825, 219946, 397093, 278995, 456142, 187141, 364288, 128092, 305239, 108409, 462703, 167458, 521752,
   5620, 182767, 123718, 478012, 202450, 379597, 143401, 320548, 189328, 366475, 248377, 425524, 31864, 386158, 90913, 445207,
   187870, 365017, 128821, 305968, 30406, 384700, 325651, 502798, 17284, 371578, 76333, 430627, 36967, 214114, 96016, 273163,
   32593, 386887, 91642, 445936, 52276, 229423, 111325, 288472, 98203, 275350, 157252, 334399, 295033, 472180, 354082, 531229,
   242950, 420097, 301999, 479146, 85486, 439780, 144535, 498829, 13315, 190462, 131413, 485707, 210145, 387292, 151096, 328243,
   181714, 358861, 240763, 417910, 43933, 221080, 162031, 516325, 70177, 424471, 129226, 483520, 227641, 404788, 286690, 463837,
   237118, 414265, 296167, 473314, 40288, 217435, 99337, 276484, 33727, 388021, 328972, 506119, 53410, 230557, 171508, 525802,
   70906, 248053, 129955, 307102, 267736, 444883, 326785, 503932, 18418, 372712, 313663, 490810, 38101, 215248, 156199, 510493,
   79168, 256315, 138217, 315364, 275998, 453145, 335047, 512194, 13558, 367852, 72607, 426901, 33241, 210388, 92290, 269437,
   2623, 179770, 61672, 238819, 41989, 396283, 337234, 514381, 94477, 271624, 153526, 330673, 291307, 468454, 350356, 527503,
   178312, 355459, 119263, 296410, 99580, 453874, 158629, 512923, 7726, 362020, 66775, 421069, 224239, 401386, 165190, 342337,
   180499, 357646, 239548, 416695, 23035, 377329, 82084, 436378, 68962, 423256, 128011, 482305, 88645, 265792, 147694, 324841,
   196843, 373990, 137794, 314941, 39379, 393673, 334624, 511771, 72184, 249331, 131233, 308380, 269014, 446161, 328063, 505210,
   247144, 424291, 306193, 483340, 50314, 227461, 109363, 286510, 17509, 371803, 312754, 489901, 115924, 293071, 174973, 352120,
   62707, 417001, 121756, 476050, 220171, 397318, 279220, 456367, 10219, 187366, 128317, 482611, 285781, 462928, 344830, 521977,
   242041, 419188, 301090, 478237, 84577, 438871, 143626, 497920, 12406, 366700, 307651, 484798, 32089, 209236, 150187, 504481,
   1228, 178375, 119326, 473620, 276790, 453937, 335839, 512986, 7789, 184936, 66838, 243985, 47155, 401449, 342400, 519547,
   3415, 357709, 298660, 475807, 23098, 200245, 141196, 495490, 9976, 364270, 69025, 423319, 29659, 206806, 88708, 265855,
   8518, 362812, 303763, 480910, 106933, 284080, 165982, 343129, 15079, 369373, 74128, 428422, 231592, 408739, 172543, 349690,
   187852, 364999, 128803, 305950, 30388, 384682, 325633, 502780, 194413, 371560, 253462, 430609, 36949, 391243, 95998, 450292,
   6655, 183802, 124753, 479047, 203485, 380632, 144436, 321583, 13216, 190363, 72265, 249412, 210046, 387193, 269095, 446242,
   181615, 358762, 122566, 299713, 102883, 457177, 161932, 516226, 188176, 365323, 247225, 424372, 50395, 227542, 168493, 522787,
   197653, 374800, 256702, 433849, 40189, 394483, 99238, 453532, 191092, 368239, 132043, 309190, 33628, 387922, 328873, 506020,
   11758, 366052, 307003, 484150, 110173, 287320, 169222, 346369, 18319, 372613, 77368, 431662, 234832, 411979, 175783, 352930,
   245524, 422671, 304573, 481720, 48694, 225841, 107743, 284890, 15889, 370183, 311134, 488281, 114304, 291451, 173353, 350500,
   70564, 247711, 129613, 306760, 267394, 444541, 326443, 503590, 195223, 372370, 136174, 313321, 37759, 392053, 333004, 510151,
   61087, 238234, 120136, 297283, 41404, 395698, 100453, 454747, 185746, 362893, 126697, 303844, 107014, 461308, 166063, 520357,
   63274, 417568, 122323, 476617, 82957, 260104, 142006, 319153, 10786, 187933, 128884, 483178, 207616, 384763, 148567, 325714,
   6601, 360895, 301846, 478993, 26284, 203431, 144382, 498676, 13162, 367456, 72211, 426505, 32845, 209992, 91894, 269041,
   181561, 358708, 122512, 299659, 102829, 457123, 161878, 516172, 188122, 365269, 247171, 424318, 50341, 227488, 168439, 522733,
   239881, 417028, 298930, 476077, 43051, 220198, 102100, 279247, 36490, 213637, 154588, 508882, 233320, 410467, 174271, 351418,
   64921, 419215, 123970, 478264, 84604, 261751, 143653, 320800, 18994, 196141, 78043, 255190, 58360, 412654, 353605, 530752,
   262723, 439870, 321772, 498919, 105259, 459553, 164308, 518602, 33088, 387382, 328333, 505480, 52771, 229918, 170869, 525163,
   9031, 363325, 304276, 481423, 107446, 284593, 166495, 343642, 15592, 369886, 74641, 428935, 232105, 409252, 173056, 350203,
   1741, 356035, 60790, 415084, 218254, 395401, 159205, 336352, 67351, 421645, 126400, 480694, 224815, 401962, 283864, 461011,
   25798, 380092, 84847, 439141, 45481, 222628, 104530, 281677, 19237, 373531, 314482, 491629, 38920, 216067, 157018, 511312,
   196951, 374098, 137902, 315049, 39487, 393781, 334732, 511879, 72292, 249439, 131341, 308488, 269122, 446269, 328171, 505318,
   70105, 424399, 129154, 483448, 227569, 404716, 286618, 463765, 17617, 194764, 135715, 490009, 293179, 470326, 352228, 529375,
   20533, 374827, 79582, 433876, 40216, 217363, 99265, 276412, 86143, 440437, 145192, 499486, 105826, 282973, 164875, 342022,
   64273, 241420, 123322, 300469, 261103, 438250, 320152, 497299, 195493, 372640, 254542, 431689, 57712, 234859, 175810, 530104,
   59413, 413707, 118462, 472756, 216877, 394024, 275926, 453073, 210316, 387463, 151267, 328414, 52852, 407146, 348097, 525244,
   61600, 238747, 120649, 297796, 258430, 435577, 317479, 494626, 192820, 369967, 251869, 429016, 55039, 232186, 173137, 527431,
   178240, 355387, 119191, 296338, 99508, 453802, 158557, 512851, 184801, 361948, 243850, 420997, 47020, 224167, 165118, 519412,
   3280, 357574, 298525, 475672, 22963, 200110, 141061, 495355, 9841, 364135, 68890, 423184, 29524, 206671, 88573, 265720]

/-- KERNEL RECEIPT: the modular survivor tree at level 13 is the table `level13` (12285 modular
digits, exponents below 3 ^ 12, moduli below 3 ^ 14; no power of 4 is formed). -/
theorem survMod12 : survMod 12 = level13 := by
  decide

/-- Membership in the table is membership in level 13 of the survivor tree. -/
theorem level13_mem (r : Nat) : r ∈ level13 ↔ r ∈ surv 13 := by
  rw [← survMod12, survMod_eq 12]

/-- The clauses of the tail for the pair (s, core) read by modular arithmetic: the sheet class, the
cut-word window, the two second-sheet conditions and the tower condition. The implications of the
tail are written as disjunctions so that the statement is decidable, and the definition is an
abbreviation so that instance search unfolds it for the kernel receipts below. -/
abbrev TailReceipt (s core : Nat) : Prop :=
  (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) ∧
  (cutModB (3 ^ s * core) s (s + 2) < 2 * 3 ^ (s + 1)) ∧
  (s < 1 ∨ core % 9 ≠ 4 ∨ 3 ^ (s + 2) ≤ sheetWordB s core) ∧
  (s < 1 ∨ core % 9 ≠ 7 ∨ (sheetWordB s core < 3 ^ (s + 2) ∨ 2 * 3 ^ (s + 2) ≤ sheetWordB s core)) ∧
  (∀ k : Nat, k < s + 2 → k < 3 ∨ cutModB (3 ^ s * core) s k < 2 * 3 ^ (k - 1))

/-- THE MODULAR READING IS THE TAIL. `TailReceipt s core` holds exactly when the sheet class, the
cut-word window, the two second-sheet conditions and the tower condition of the omega tail hold for
(s, core). -/
theorem tailReceipt_iff (s core : Nat) :
    TailReceipt s core ↔
      ((core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) ∧
      (omegaCutWord s core % 3 ^ (s + 2) < 2 * 3 ^ (s + 1)) ∧
      (1 ≤ s → core % 9 = 4 → 3 ^ (s + 2) ≤ (lteCoeff s * core) % 3 ^ (s + 3)) ∧
      (1 ≤ s → core % 9 = 7 →
        ((lteCoeff s * core) % 3 ^ (s + 3) < 3 ^ (s + 2)
          ∨ 2 * 3 ^ (s + 2) ≤ (lteCoeff s * core) % 3 ^ (s + 3))) ∧
      (∀ k : Nat, 3 ≤ k → k ≤ s + 1 → (omegaCutWord s 1 * core) % 3 ^ k < 2 * 3 ^ (k - 1))) := by
  have hsheet : (lteCoeff s * core) % 3 ^ (s + 3) = sheetWordB s core := sheet_mod_modPow s core
  have hcut : ∀ m : Nat, 1 ≤ m → omegaCutWord s core % 3 ^ m = cutModB (3 ^ s * core) s m :=
    fun m hm => cut_mod_modPow s core m hm
  unfold TailReceipt
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · rw [hcut (s + 2) (by omega)]
      exact h2
    · intro hs h4c
      rcases h3 with h | h | h
      · omega
      · exact absurd h4c h
      · rw [hsheet]
        exact h
    · intro hs h7c
      rcases h4 with h | h | h
      · omega
      · exact absurd h7c h
      · rw [hsheet]
        exact h
    · intro k hk3 hks
      rw [cut_word_one, sheet_word_mod s core k hks, hcut k (by omega)]
      rcases h5 k (by omega) with h | h
      · omega
      · exact h
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · rw [← hcut (s + 2) (by omega)]
      exact h2
    · rcases Nat.lt_or_ge s 1 with hs | hs
      · exact Or.inl hs
      · right
        by_cases h4c : core % 9 = 4
        · right
          rw [← hsheet]
          exact h3 (by omega) h4c
        · exact Or.inl h4c
    · rcases Nat.lt_or_ge s 1 with hs | hs
      · exact Or.inl hs
      · right
        by_cases h7c : core % 9 = 7
        · right
          rw [← hsheet]
          exact h4 (by omega) h7c
        · exact Or.inl h7c
    · intro k hk
      by_cases hk3 : 3 ≤ k
      · right
        rw [← hcut k (by omega), ← sheet_word_mod s core k (by omega), ← cut_word_one]
        exact h5 k hk3 (by omega)
      · exact Or.inl (by omega)

/-- KERNEL RECEIPT (1918 classes). Among the survivor classes r of level 13 with 500 < r and
1 ≤ v3 r ≤ 4, none fails the modular reading of the tail clauses. -/
theorem tail_receipt_kernel :
    (level13.filter (fun r => decide (500 < r ∧ 1 ≤ v3f 12 r ∧ v3f 12 r ≤ 4 ∧
      ¬ TailReceipt (v3f 12 r) (r / 3 ^ v3f 12 r)))) = [] := by
  decide

/-- STRUCTURAL RECEIPT. Every survivor class r of level 13 above 500 whose 3-adic valuation lies
between 1 and 4 satisfies the omega tail (with s = v3 r, core = r / 3 ^ s). For such r the columns
0..2 s + 3 of 4 ^ r are below column 13, so the window theorem `tail_window` applies; the receipt
checks the clauses independently by modular arithmetic. -/
theorem tail_clauses_survivors : ∀ r ∈ surv 13, 500 < r → 1 ≤ v3 r → v3 r ≤ 4 → OmegaTail r := by
  intro r hr h500 hs1 hs4
  have hlt : r < 3 ^ 12 := ((surv_mem 12 r).mp hr).1
  have hv : v3f 12 r = v3 r := v3f_eq 12 r hlt
  have hmem : r ∈ level13 := (level13_mem r).mpr hr
  have hrec : TailReceipt (v3 r) (r / 3 ^ v3 r) := by
    apply Classical.byContradiction
    intro hcon
    have hf : r ∈ level13.filter (fun r => decide (500 < r ∧ 1 ≤ v3f 12 r ∧ v3f 12 r ≤ 4 ∧
        ¬ TailReceipt (v3f 12 r) (r / 3 ^ v3f 12 r))) :=
      List.mem_filter.mpr ⟨hmem, decide_eq_true (by rw [hv]; exact ⟨h500, hs1, hs4, hcon⟩)⟩
    rw [tail_receipt_kernel] at hf
    simp at hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := (tailReceipt_iff (v3 r) (r / 3 ^ v3 r)).mp hrec
  obtain ⟨hm, hc3⟩ := v3_spec r (by omega)
  refine ⟨v3 r, r / 3 ^ v3 r, hm, fun hd => hc3 (Nat.dvd_iff_mod_eq_zero.mp hd), h1, h2, h3, h4,
    fun hs0 _ => absurd hs0 (by omega), h5⟩

/-- The sheet-zero window clauses read by modular arithmetic: the sheet class at sheet zero, the
cut-word window `omegaCutWord 0 core % 9 < 6`, and the row condition
`omegaCutWord 0 core % 3 ^ (j + 1) < 2 * 3 ^ j` in the columns j + 1 ≤ 12 (an abbreviation, see
`TailReceipt`). -/
abbrev TailReceiptZero (core : Nat) : Prop :=
  (core % 9 = 4 ∨ core % 9 = 1) ∧ cutModB core 0 2 < 2 * 3 ∧
  ∀ j : Nat, j < 12 → j < 2 ∨ cutModB core 0 (j + 1) < 2 * 3 ^ j

/-- KERNEL RECEIPT (2044 classes). Among the survivor classes r of level 13 with 500 < r and
v3 r = 0, none fails the modular reading of the sheet-zero window clauses. -/
theorem tail_receipt_zero_kernel :
    (level13.filter (fun r => decide (500 < r ∧ v3f 12 r = 0 ∧ ¬ TailReceiptZero r))) = [] := by
  decide

/-- STRUCTURAL RECEIPT AT SHEET ZERO. Every survivor class r of level 13 above 500 with 3 ∤ r lies
in a sheet class, its cut-word window is below two thirds, and the row condition of the tail holds
in the columns up to 12 (the columns that level 13 sees). The row condition in every column is the
fifth clause of the tail and characterises the shadows among these classes (`tail_clauses_of_quiet`). -/
theorem tail_window_zero : ∀ r ∈ surv 13, 500 < r → v3 r = 0 →
    (r % 9 = 4 ∨ r % 9 = 1) ∧ omegaCutWord 0 r % 3 ^ 2 < 2 * 3 ^ 1 ∧
    ∀ j : Nat, 2 ≤ j → j + 1 ≤ 12 → omegaCutWord 0 r % 3 ^ (j + 1) < 2 * 3 ^ j := by
  intro r hr h500 hs0
  have hlt : r < 3 ^ 12 := ((surv_mem 12 r).mp hr).1
  have hv : v3f 12 r = v3 r := v3f_eq 12 r hlt
  have hmem : r ∈ level13 := (level13_mem r).mpr hr
  have hrec : TailReceiptZero r := by
    apply Classical.byContradiction
    intro hcon
    have hf : r ∈ level13.filter (fun r => decide (500 < r ∧ v3f 12 r = 0 ∧ ¬ TailReceiptZero r)) :=
      List.mem_filter.mpr ⟨hmem, decide_eq_true (by rw [hv, hs0]; exact ⟨h500, rfl, hcon⟩)⟩
    rw [tail_receipt_zero_kernel] at hf
    simp at hf
  obtain ⟨h1, h2, h3⟩ := hrec
  refine ⟨h1, ?_, ?_⟩
  · rw [cut_mod_zero r 2 (by omega)]
    exact h2
  · intro j hj2 hj
    rcases h3 j (by omega) with h | h
    · omega
    · rw [cut_mod_zero r (j + 1) (by omega)]
      exact h

/-- The count of the level-13 survivors above 500 with 1 ≤ v3 r ≤ 4 (kernel receipt): the structural
receipt `tail_clauses_survivors` has 1918 instances. -/
theorem level13_window_count :
    ((level13.filter (fun r => decide (500 < r ∧ 1 ≤ v3f 12 r ∧ v3f 12 r ≤ 4))).length = 1918) := by
  decide

/-- The count of the level-13 survivors above 500 with v3 r = 0 (kernel receipt): the sheet-zero
window receipt `tail_window_zero` has 2044 instances. -/
theorem level13_zero_count :
    ((level13.filter (fun r => decide (500 < r ∧ v3f 12 r = 0))).length = 2044) := by
  decide

/-! ### Audit: axioms of the main theorems -/

#print axioms digit3_eq
#print axioms pow_two
#print axioms lteCoeff_eq
#print axioms pow4_three_power_lte_exact
#print axioms lteCoeff_mod3_one
#print axioms cut_word_e
#print axioms geo_succ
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
#print axioms cut_residue_modPow
#print axioms e_mod_modPow
#print axioms cut_mod_modPow
#print axioms cut_mod_zero
#print axioms sheet_mod_modPow
#print axioms sheet_word_mod
#print axioms v3f_eq
#print axioms filter_congr
#print axioms liftsMod_eq
#print axioms liftResMod_eq
#print axioms survMod_eq
#print axioms survMod12
#print axioms level13_mem
#print axioms tailReceipt_iff
#print axioms tail_receipt_kernel
#print axioms tail_clauses_survivors
#print axioms tail_receipt_zero_kernel
#print axioms tail_window_zero
#print axioms level13_window_count
#print axioms level13_zero_count

end R8C
