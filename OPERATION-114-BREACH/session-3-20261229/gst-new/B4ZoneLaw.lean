-- Operation 114, seat B4 (wave 20, session 3): THE ZONE LAW OF THE Z-CHART — THE ROW LAW AT EVERY ROW.
-- Repository mathematics only (GST framework): the repunit state `Z_m` of BX1RepunitReductionLaw
-- (`Z_0 = 0`, `Z_(m+1) = 64 Z_m + 7`, `9 Z_m + 1 = 64^m`, `op114_bx1_has_two_zero_iff`), the Pascal
-- coefficient and the finite sum of A2BinomialLaw (`op114_a2_choose`, `op114_a2_sum` and their sum laws),
-- the unit `E_j = Z_(3^j) / 3^j` and the spine rows of B2SpineLaw (`op114_b2_E`, `op114_b2_E_mul`,
-- `op114_b2_E_mod_three`, `op114_b2_rows_zero`, `op114_b2_spine_rows`), the digit congruence
-- `my49_digit3_congr` of MY49QuietTilingLaw and the monolith's `hasTernaryTwo_of_digit`.
-- Core tactics only (no Mathlib lemma): exact, refine, obtain, induction, rw, simp only (core lemmas),
-- omega, decide on closed numerals.  No sorry / admit / axiom / native_decide / set_option.
-- Every theorem is preceded by a `-- LABEL:` line (NEW, or RESTATEMENT of the repository theorem it combines).
-- CONTENTS:
--   §1 THE FULL BINOMIAL LAW `(1 + x)^u = 1 + Σ_{i=1..u} C(u,i) · x^i` on the repository's Pascal
--      coefficient and sum (the order-free form of B2's quadratic law `op114_b2_binom_quad`)
--   §2 THE ZONE LAW: `Z_(u·3^j) = T(u, j, u, E_j)` with `T(u, j, k, E) = Σ_{i=1..k} C(u,i)·3^((j+2)·i−2)·E^i`
--      (exact), hence for every order k the row law
--      `Z_(u·3^j) ≡ T(u, j, k, E_j) (mod 3^((k+1)·(j+2) − 2))` and the zone rows
--      `digit3 (Z_(u·3^j)) r = digit3 (T(u, j, k, E_j)) r` for `r < (k+1)·(j+2) − 2`:
--      the term of order i enters at row `(j+2)·i − 2`; the spine of B2 is the zone k = 1 (rows < 2j+2)
--   §3 THE FIRST NONLINEAR ROW `2j+2`: `digit3 (Z_(u·3^j)) (2j+2) = (digit3 (u·E_j) (j+2) + C(u,2)) % 3`,
--      the linear continuation for `u ≡ 0, 1 (mod 3)` (`C(u,2) ≡ 0`, the quadratic term is invisible),
--      and the death-row theorem at row `2j+2` with its target instances
-- NOT IN THIS FILE: the trits of `E_j` above `j+1` (they are the trits of the repository's limit value),
-- the zones above order two for the surviving families, the general index (not a multiple of `3^j`).
-- THE TARGET (every `4^K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE: the zone law gives every
-- row of `Z_(u·3^j)` from the trits of the partial chart sums; which trits of `E_j` are 2 is the socket.
import ErdosTernary2
import MY49QuietTilingLaw
import BX1RepunitReductionLaw
import A2BinomialLaw
import B2SpineLaw
import SZ2QuietPassLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 1. The full binomial law -/

/-- The partial binomial sum `S(u, x) = Σ_{i=1..u} C(u,i) · x^i` on A2's coefficient and sum. -/
-- LABEL: NEW (definitional)
def op114_b4_S (u x : Nat) : Nat := op114_a2_sum (fun i => op114_a2_choose u i * x ^ i) u

/-- A constant factor leaves the repository's sum: `x · Σ f = Σ (x · f)`. -/
-- LABEL: NEW (op114_a2_sum_succ)
theorem op114_b4_sum_mul (x : Nat) (f : Nat → Nat) :
    ∀ j : Nat, x * op114_a2_sum f j = op114_a2_sum (fun i => x * f i) j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [op114_a2_sum_succ f j, op114_a2_sum_succ (fun i => x * f i) j, Nat.mul_add, ih]

/-- THE FULL BINOMIAL LAW: `(1 + x) ^ u = 1 + Σ_{i=1..u} C(u,i) · x^i`.
LABEL: NEW (op114_a2_choose_pascal + op114_a2_sum_add + op114_a2_sum_shift + op114_a2_sum_extend_zero). -/
-- LABEL: NEW (op114_a2_choose_pascal + op114_a2_sum_add + op114_a2_sum_shift + op114_a2_sum_extend_zero)
theorem op114_b4_binomial (x : Nat) : ∀ u : Nat, (1 + x) ^ u = 1 + op114_b4_S u x := by
  intro u
  induction u with
  | zero => rfl
  | succ u ih =>
      have hp : (1 + x) ^ (u + 1) = (1 + x) ^ u * (1 + x) := Nat.pow_succ (1 + x) u
      have hS : op114_b4_S (u + 1) x = op114_b4_S u x + x * (1 + op114_b4_S u x) := by
        have hcongr : op114_b4_S (u + 1) x =
            op114_a2_sum (fun i => op114_a2_choose u i * x ^ i + op114_a2_choose u (i - 1) * x ^ i) (u + 1) := by
          unfold op114_b4_S
          apply op114_a2_sum_congr
          intro i hi hi'
          have h := op114_a2_choose_pascal u (i - 1)
          have hi' : i - 1 + 1 = i := by omega
          rw [hi'] at h
          rw [h, Nat.add_mul]
          omega
        have hadd := op114_a2_sum_add (fun i => op114_a2_choose u i * x ^ i)
          (fun i => op114_a2_choose u (i - 1) * x ^ i) (u + 1)
        rw [hcongr, hadd]
        have h1 : op114_a2_sum (fun i => op114_a2_choose u i * x ^ i) (u + 1) = op114_b4_S u x := by
          unfold op114_b4_S
          apply op114_a2_sum_extend_zero (fun i => op114_a2_choose u i * x ^ i) u (u + 1) (by omega)
          intro i hi hi'
          rw [op114_a2_choose_zero_of_lt u i (by omega)]
          exact Nat.zero_mul _
        have h2 : op114_a2_sum (fun i => op114_a2_choose u (i - 1) * x ^ i) (u + 1)
            = x * (1 + op114_b4_S u x) := by
          have hcongr2 : op114_a2_sum (fun i => op114_a2_choose u (i - 1) * x ^ i) (u + 1)
              = op114_a2_sum (fun i => x * (op114_a2_choose u (i - 1) * x ^ (i - 1))) (u + 1) := by
            apply op114_a2_sum_congr
            intro i hi hi'
            have hps : x ^ i = x ^ (i - 1) * x := by
              have h := Nat.pow_succ x (i - 1)
              rw [show (i - 1).succ = i from by omega] at h
              exact h
            rw [hps]
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          rw [hcongr2, ← op114_b4_sum_mul x (fun i => op114_a2_choose u (i - 1) * x ^ (i - 1)) (u + 1),
            op114_a2_sum_shift (fun i => op114_a2_choose u i * x ^ i) u]
          unfold op114_b4_S
          have hc0 : op114_a2_choose u 0 = 1 := by
            cases u with
            | zero => rfl
            | succ u => rfl
          rw [hc0, Nat.pow_zero, Nat.mul_one]
        rw [h1, h2]
      rw [hp, ih, hS]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega

/-- The repository's sum of one term. -/
-- LABEL: NEW (op114_a2_sum_succ)
theorem op114_b4_sum_one (f : Nat → Nat) : op114_a2_sum f 1 = f 1 := by
  have h := op114_a2_sum_succ f 0
  rw [show (0 : Nat) + 1 = 1 from rfl] at h
  exact h

/-- The repository's sum of two terms. -/
-- LABEL: NEW (op114_a2_sum_succ)
theorem op114_b4_sum_two (f : Nat → Nat) : op114_a2_sum f 2 = f 1 + f 2 := by
  have h1 := op114_a2_sum_succ f 1
  rw [show (2 : Nat) = 1 + 1 from rfl, h1, op114_b4_sum_one]

/-! ## 2. The zone law: the row law of the chart j at every row -/

/-- The chart term of order i: `C(u,i) · 3^((j+2)·i − 2) · E^i` (the term of order i enters at row `(j+2)·i − 2`). -/
-- LABEL: NEW (definitional)
def op114_b4_term (u j E i : Nat) : Nat :=
  op114_a2_choose u i * 3 ^ ((j + 2) * i - 2) * E ^ i

/-- The partial chart sum of order k: `T(u, j, k, E) = Σ_{i=1..k} C(u,i) · 3^((j+2)·i − 2) · E^i`. -/
-- LABEL: NEW (definitional)
def op114_b4_T (u j k E : Nat) : Nat := op114_a2_sum (op114_b4_term u j E) k

/-- THE ZONE LAW (exact form): the state is the chart sum at full order, `Z_(u·3^j) = T(u, j, u, E_j)`
(from `64^(u·3^j) = (1 + 3^(j+2)·E_j)^u` and the full binomial law).
LABEL: NEW (op114_bx1_Z_pow + op114_b2_E_mul + op114_b4_binomial). -/
-- LABEL: NEW (op114_bx1_Z_pow + op114_b2_E_mul + op114_b4_binomial)
theorem op114_b4_Z_eq_T (u j : Nat) : op114_bx1_Z (u * 3 ^ j) = op114_b4_T u j u (op114_b2_E j) := by
  have h1 : 64 ^ (u * 3 ^ j) = (64 ^ (3 ^ j)) ^ u := by rw [Nat.mul_comm, Nat.pow_mul]
  have h2 : 64 ^ (3 ^ j) = 1 + 3 ^ (j + 2) * op114_b2_E j := by
    have h := op114_bx1_Z_pow (3 ^ j)
    rw [← op114_b2_E_mul j] at h
    have hp : 3 ^ (j + 2) = 9 * 3 ^ j := by
      rw [show j + 2 = (j + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc,
        show (3 : Nat) * 3 = 9 from rfl, Nat.mul_comm]
    have h9 : 9 * (3 ^ j * op114_b2_E j) = 3 ^ (j + 2) * op114_b2_E j := by
      rw [hp]
      simp only [Nat.mul_assoc]
    rw [h9] at h
    omega
  have h3 : (1 + 3 ^ (j + 2) * op114_b2_E j) ^ u = 1 + op114_b4_S u (3 ^ (j + 2) * op114_b2_E j) :=
    op114_b4_binomial (3 ^ (j + 2) * op114_b2_E j) u
  have h4 : op114_b4_S u (3 ^ (j + 2) * op114_b2_E j) = 9 * op114_b4_T u j u (op114_b2_E j) := by
    unfold op114_b4_S op114_b4_T op114_b4_term
    rw [op114_b4_sum_mul 9
      (fun i => op114_a2_choose u i * 3 ^ ((j + 2) * i - 2) * op114_b2_E j ^ i) u]
    apply op114_a2_sum_congr
    intro i hi hi'
    have hge : 2 ≤ (j + 2) * i := by
      have hle := Nat.mul_le_mul_left (j + 2) (show 1 ≤ i from hi)
      rw [Nat.mul_one] at hle
      omega
    have hp1 : 3 ^ ((j + 2) * i) = 3 ^ ((j + 2) * i - 2) * 3 ^ 2 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hpow : (3 ^ (j + 2) * op114_b2_E j) ^ i = 9 * (3 ^ ((j + 2) * i - 2) * op114_b2_E j ^ i) := by
      have h9 : (3 : Nat) ^ 2 = 9 := by
        have h := Nat.pow_succ 3 1
        rw [show (1 : Nat) + 1 = 2 from rfl, Nat.pow_one] at h
        exact h
      rw [Nat.mul_pow, Nat.pow_mul, hp1, h9]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hpow]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hpow' := op114_bx1_Z_pow (u * 3 ^ j)
  rw [h1, h2, h3, h4] at hpow'
  omega

/-- Tail terms divisible by the modulus do not change the residue of the repository's sum. -/
-- LABEL: NEW (op114_a2_sum_succ)
theorem op114_b4_sum_mod_tail (f : Nat → Nat) (n : Nat) : ∀ m k : Nat, k ≤ m →
    (∀ i, k < i → i ≤ m → n ∣ f i) →
    op114_a2_sum f m % n = op114_a2_sum f k % n := by
  intro m
  induction m with
  | zero =>
      intro k hk _
      have hk0 : k = 0 := by omega
      rw [hk0]
  | succ m ih =>
      intro k hk h
      by_cases hk' : k = m + 1
      · rw [hk']
      · have hle : k ≤ m := by omega
        rw [op114_a2_sum_succ]
        obtain ⟨c, hc⟩ := h (m + 1) (by omega) (by omega)
        rw [hc, Nat.add_mul_mod_self_left]
        exact ih k hle (fun i hi hi' => h i (by omega) (by omega))

/-- THE ROW LAW OF THE CHART j AT EVERY ORDER k: for every k,
`Z_(u·3^j) ≡ T(u, j, k, E_j) (mod 3^((k+1)·(j+2) − 2))`; the term of order i enters at row `(j+2)·i − 2`.
LABEL: NEW (op114_b4_Z_eq_T + op114_b4_sum_mod_tail). -/
-- LABEL: NEW (op114_b4_Z_eq_T + op114_b4_sum_mod_tail)
theorem op114_b4_row_law (u j k : Nat) :
    op114_bx1_Z (u * 3 ^ j) % 3 ^ ((k + 1) * (j + 2) - 2) =
      op114_b4_T u j k (op114_b2_E j) % 3 ^ ((k + 1) * (j + 2) - 2) := by
  rw [op114_b4_Z_eq_T u j]
  unfold op114_b4_T
  rcases Nat.le_total k u with hku | huk
  · apply op114_b4_sum_mod_tail _ _ u k hku
    intro i hi hi'
    have h2 : (j + 2) * (k + 1) ≤ (j + 2) * i := Nat.mul_le_mul_left (j + 2) (by omega)
    have hle : (k + 1) * (j + 2) - 2 ≤ (j + 2) * i - 2 := by
      have hm : (k + 1) * (j + 2) = (j + 2) * (k + 1) := Nat.mul_comm _ _
      omega
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 3 hle
    refine ⟨op114_a2_choose u i * c * op114_b2_E j ^ i, ?_⟩
    unfold op114_b4_term
    rw [hc]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  · have hext : op114_a2_sum (op114_b4_term u j (op114_b2_E j)) k =
        op114_a2_sum (op114_b4_term u j (op114_b2_E j)) u :=
      op114_a2_sum_extend_zero _ u k huk (fun i hi hi' => by
        unfold op114_b4_term
        rw [op114_a2_choose_zero_of_lt u i (by omega)]
        exact Nat.zero_mul _)
    rw [hext]

/-- THE ZONE ROWS: for `r < (k+1)·(j+2) − 2`, row `r` of `Z_(u·3^j)` is row `r` of the partial chart sum
`T(u, j, k, E_j)`.  The zone of order one (`r < 2j+2`) is the spine of B2.
LABEL: NEW (op114_b4_row_law + MY49 `my49_digit3_congr`). -/
-- LABEL: NEW (op114_b4_row_law + MY49 my49_digit3_congr)
theorem op114_b4_zone_rows (u j k r : Nat) (h : r < (k + 1) * (j + 2) - 2) :
    digit3 (op114_bx1_Z (u * 3 ^ j)) r = digit3 (op114_b4_T u j k (op114_b2_E j)) r :=
  my49_digit3_congr _ _ ((k + 1) * (j + 2) - 2) r (op114_b4_row_law u j k) h

/-- `C(u,1) = u`. -/
-- LABEL: NEW (op114_a2_choose_pascal)
theorem op114_b4_choose_one (u : Nat) : op114_a2_choose u 1 = u := by
  induction u with
  | zero => rfl
  | succ u ih =>
      have h := op114_a2_choose_pascal u 0
      rw [show (0 : Nat) + 1 = 1 from rfl] at h
      have h0 : op114_a2_choose u 0 = 1 := by
        cases u with
        | zero => rfl
        | succ u => rfl
      rw [h, ih, h0]

/-- The chart sum of order two: `T(u, j, 2, E) = u · 3^j · E + C(u,2) · 3^(2j+2) · E^2`. -/
-- LABEL: NEW (op114_b4_sum_two + op114_b4_choose_one)
theorem op114_b4_T_two (u j E : Nat) :
    op114_b4_T u j 2 E = u * 3 ^ j * E + op114_a2_choose u 2 * 3 ^ (2 * j + 2) * E ^ 2 := by
  unfold op114_b4_T
  rw [op114_b4_sum_two]
  unfold op114_b4_term
  rw [op114_b4_choose_one]
  have e1 : (j + 2) * 1 - 2 = j := by omega
  have e2 : (j + 2) * 2 - 2 = 2 * j + 2 := by omega
  have p1 : E ^ 1 = E := Nat.pow_one E
  rw [e1, e2, p1]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-! ## 3. The first nonlinear row `2j+2` -/

/-- THE FIRST NONLINEAR ROW of the chart j: row `2j+2` of `Z_(u·3^j)` is
`(trit (j+2) of u·E_j) + C(u,2)` modulo 3 — the quadratic term `C(u,2)·E_j^2` enters exactly at this row.
LABEL: NEW (op114_b4_zone_rows + op114_b4_T_two + op114_b2_E_mod_three). -/
-- LABEL: NEW (op114_b4_zone_rows + op114_b4_T_two + op114_b2_E_mod_three)
theorem op114_b4_row_two_j_two (u j : Nat) :
    digit3 (op114_bx1_Z (u * 3 ^ j)) (2 * j + 2) =
      (digit3 (u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 := by
  have hrow := op114_b4_zone_rows u j 2 (2 * j + 2) (by omega)
  rw [hrow, op114_b4_T_two]
  have hB : op114_a2_choose u 2 * 3 ^ (2 * j + 2) * op114_b2_E j ^ 2 =
      op114_a2_choose u 2 * op114_b2_E j ^ 2 * 3 ^ (2 * j + 2) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hA : u * 3 ^ j * op114_b2_E j = 3 ^ j * (u * op114_b2_E j) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hB, hA, show 2 * j + 2 = j + (j + 2) by omega, sz2_digit_add_pow, op114_b2_digit_shift]
  have hE : op114_b2_E j % 3 = 1 := op114_b2_E_mod_three j
  have hsq : op114_b2_E j ^ 2 = op114_b2_E j * op114_b2_E j := by
    have h := Nat.pow_succ (op114_b2_E j) 1
    rw [show (1 : Nat) + 1 = 2 from rfl, Nat.pow_one] at h
    exact h
  have hE2 : op114_b2_E j ^ 2 % 3 = 1 := by
    rw [hsq, Nat.mul_mod, hE]
    decide
  rw [Nat.add_mod, Nat.mul_mod, hE2, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]

/-- The step of the quadratic coefficient: `C(u+3, 2) = C(u, 2) + 3·u + 3`. -/
-- LABEL: NEW (op114_a2_choose_pascal + op114_b4_choose_one)
theorem op114_b4_choose_two_step (u : Nat) :
    op114_a2_choose (u + 3) 2 = op114_a2_choose u 2 + 3 * u + 3 := by
  have h21 : (1 : Nat) + 1 = 2 := rfl
  have h3 := op114_a2_choose_pascal (u + 2) 1
  rw [h21, show u + 2 + 1 = u + 3 by omega] at h3
  have h2 := op114_a2_choose_pascal (u + 1) 1
  rw [h21, show u + 1 + 1 = u + 2 by omega] at h2
  have h1 := op114_a2_choose_pascal u 1
  rw [h21] at h1
  rw [h3, h2, h1, op114_b4_choose_one, op114_b4_choose_one, op114_b4_choose_one]
  omega

/-- The quadratic coefficient is invisible modulo 3 for `u ≡ 0, 1 (mod 3)`.
LABEL: NEW (op114_b4_choose_two_step). -/
-- LABEL: NEW (op114_b4_choose_two_step)
theorem op114_b4_choose_two_mod_three : ∀ u : Nat, u % 3 = 0 ∨ u % 3 = 1 → op114_a2_choose u 2 % 3 = 0 := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro h
      by_cases hu : 3 ≤ u
      · have hu' : u - 3 + 3 = u := by omega
        have hstep := op114_b4_choose_two_step (u - 3)
        rw [hu'] at hstep
        have hmod : (u - 3) % 3 = u % 3 := by omega
        have hlt : u - 3 < u := by omega
        have hprev := ih (u - 3) hlt (by rw [hmod]; exact h)
        rw [hstep]
        omega
      · have hu3 : u = 0 ∨ u = 1 ∨ u = 2 := by omega
        rcases hu3 with h0 | h1 | h2
        · rw [h0]
          decide
        · rw [h1]
          decide
        · rw [h2] at h
          exact absurd h (by decide)

/-- THE LINEAR CONTINUATION AT ROW `2j+2`: for `u ≡ 0, 1 (mod 3)` the quadratic term is invisible and row
`2j+2` of `Z_(u·3^j)` is the next trit `j+2` of `u·E_j` — the socket of the chart j continues one row
past the spine for two of the three residue classes of `u`.
LABEL: NEW (op114_b4_row_two_j_two + op114_b4_choose_two_mod_three). -/
-- LABEL: NEW (op114_b4_row_two_j_two + op114_b4_choose_two_mod_three)
theorem op114_b4_row_two_j_two_linear (u j : Nat) (h : u % 3 = 0 ∨ u % 3 = 1) :
    digit3 (op114_bx1_Z (u * 3 ^ j)) (2 * j + 2) = digit3 (u * op114_b2_E j) (j + 2) := by
  rw [op114_b4_row_two_j_two u j]
  rw [Nat.add_mod, op114_b4_choose_two_mod_three u h, Nat.add_zero]
  unfold digit3
  exact Nat.mod_mod _ _

/-- THE DEATH-ROW THEOREM AT THE FIRST NONLINEAR ROW: if the trits `0 .. j+1` of `u·E_j` are not 2 and
`(trit (j+2) + C(u,2)) % 3 = 2`, then `Z_(u·3^j)` has no digit 2 below row `2j+2` and has digit 2 AT
row `2j+2`.
LABEL: NEW (op114_b2_rows_zero + op114_b2_spine_rows + op114_b4_row_two_j_two). -/
-- LABEL: NEW (op114_b2_rows_zero + op114_b2_spine_rows + op114_b4_row_two_j_two)
theorem op114_b4_death_row_two_j_two (u j : Nat)
    (hq : ∀ q < j + 2, digit3 (u * op114_b2_E j) q ≠ 2)
    (h2 : (digit3 (u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 = 2) :
    (∀ q < 2 * j + 2, digit3 (op114_bx1_Z (u * 3 ^ j)) q ≠ 2) ∧
      digit3 (op114_bx1_Z (u * 3 ^ j)) (2 * j + 2) = 2 := by
  refine ⟨fun q hq' => ?_, ?_⟩
  · rcases Nat.lt_or_ge q j with hj | hj
    · rw [op114_b2_rows_zero u j q hj]
      exact fun h => (by decide : (0 : Nat) ≠ 2) h
    · obtain ⟨q', rfl⟩ : ∃ q', q = j + q' := ⟨q - j, by omega⟩
      rw [op114_b2_spine_rows u j q' (by omega)]
      exact hq q' (by omega)
  · rw [op114_b4_row_two_j_two u j]
    exact h2

/-- The death row at `2j+2` gives a digit 2, hence `hasTernaryTwo`.
LABEL: NEW (op114_b4_death_row_two_j_two + monolith `hasTernaryTwo_of_digit`). -/
-- LABEL: NEW (op114_b4_death_row_two_j_two + monolith hasTernaryTwo_of_digit)
theorem op114_b4_has_two_of_row_two_j_two (u j : Nat)
    (hq : ∀ q < j + 2, digit3 (u * op114_b2_E j) q ≠ 2)
    (h2 : (digit3 (u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 = 2) :
    hasTernaryTwo (op114_bx1_Z (u * 3 ^ j)) = true :=
  hasTernaryTwo_of_digit _ (2 * j + 2) (op114_b4_death_row_two_j_two u j hq h2).2

/-- The target instances at the first nonlinear row: `4 ^ (3 · (u · 3^j))` has a ternary digit 2 whenever
the family `u` dies at row `2j+2` of its chart.
LABEL: NEW (op114_b4_has_two_of_row_two_j_two + BX1 `op114_bx1_has_two_zero_iff`). -/
-- LABEL: NEW (op114_b4_has_two_of_row_two_j_two + BX1 op114_bx1_has_two_zero_iff)
theorem op114_b4_target_of_row_two_j_two (u j : Nat)
    (hq : ∀ q < j + 2, digit3 (u * op114_b2_E j) q ≠ 2)
    (h2 : (digit3 (u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 = 2) :
    hasTernaryTwo (4 ^ (3 * (u * 3 ^ j))) = true :=
  (op114_bx1_has_two_zero_iff (u * 3 ^ j)).2 (op114_b4_has_two_of_row_two_j_two u j hq h2)

#print axioms op114_b4_sum_mul
#print axioms op114_b4_binomial
#print axioms op114_b4_sum_one
#print axioms op114_b4_sum_two
#print axioms op114_b4_Z_eq_T
#print axioms op114_b4_sum_mod_tail
#print axioms op114_b4_row_law
#print axioms op114_b4_zone_rows
#print axioms op114_b4_choose_one
#print axioms op114_b4_T_two
#print axioms op114_b4_row_two_j_two
#print axioms op114_b4_choose_two_step
#print axioms op114_b4_choose_two_mod_three
#print axioms op114_b4_row_two_j_two_linear
#print axioms op114_b4_death_row_two_j_two
#print axioms op114_b4_has_two_of_row_two_j_two
#print axioms op114_b4_target_of_row_two_j_two
