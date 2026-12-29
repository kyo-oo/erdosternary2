/-
OPERATION 114 — WAVE 2 — LEAN-T2 — THE EXACT SPINE AND THE FIRST NONLINEAR BOUNDARY (integer form)
====================================================================================================
Lean 4.33.0-rc2 core only (no imports, no Mathlib).  No sorry, no admit, no new axioms,
no native_decide.  Ring-free: core has no `ring`/`norm_num`, so all algebra is done by a small
simp normaliser (`nring`, below) plus `omega`.

Digit convention (repo convention `digit3`):  d p x = x / 3^p % 3   (LSB-indexed ternary digit).

Integer objects (no 3-adic numbers anywhere in this file):
  e s   := (4^(3^s) - 1) / 3^(s+1)              the stabilised unit e(s);  e(s) ≡ 1 (mod 3)
  q j   := 0, 0, 1, 3, 6, ...  (q 0 = 0, q (j+1) = q j + j)   i.e. q j = C(j,2) = j(j-1)/2

GOAL A  (LTE for the base 4, at the stabilised exponents)
  pow4_3s_eq   : 4^(3^s) = 1 + 3^(s+1) * e s            (so 3^(s+1) | 4^(3^s) - 1, and e s is an exact integer)
  dvd_pow4     : 3^(s+1) | 4^(3^s) - 1
  e_succ       : e(s+1) = e s * (1 + 3^(s+1) e s + 3^(2s+1) (e s)^2)        (the stabilised recursion)
  e_mod_three   : e s % 3 = 1
  not_dvd_pow4 : ¬ 3^(s+2) | 4^(3^s) - 1                 (the valuation is EXACTLY s+1)

GOAL B  (Theorem I, exact spine):  s ≥ 1 not needed, j ≥ 0, 4^a < 3^(s+1), K = a + 3^s j:
  theorem_I    : d_(s+1+i) (4^K) = d_i ((4^a j e(s)) % 3^(s+1))   for every i ≤ s
  theorem_I'   : the same without the `%`
  theorem_I_low: d_i (4^K) = d_i (4^a) for i ≤ s   (the low block is untouched)

GOAL C  (Theorem II, first nonlinear boundary, integer form):
  four_pow_K_decomp : 4^K = 4^a + 3^(s+1) M + 3^(2s+2) (4^a q(j) e(s)^2 + 3^(s+1) c)   for some c,  M = 4^a j e(s)
  edge_exact  : d_(2s+2)(4^K) = ( M / 3^(s+1) + 4^a q(j) e(s)^2 ) % 3          (exact, no hypothesis on j)
  L_exact     : d_(s+1)(4^a j e(s+1)) = ( M / 3^(s+1) + 4^a j e(s)^2 + 3^s 4^a j e(s)^3 ) % 3
  Ls          : s ≥ 1 : d_(s+1)(4^a j e(s+1)) = ( M / 3^(s+1) + j ) % 3
  theorem_II  : s ≥ 1, 3 ∤ j, 4^a < 3^(s+1) :
               d_(2s+2)(4^K) = ( d_(s+1)(4^a j e(s+1)) + 2 ) % 3
  theorem_II' : the same with the right side written ( M / 3^(s+1) + j + 2 ) % 3

How theorem_II translates to the u* form of the brief is recorded in a comment at the end
of GOAL C.  Hypotheses are sharp: the Python cross-check (pycheck.py) shows Goal I fails in
390/390 sampled cases once 4^a ≥ 3^(s+1), and the Theorem II formula fails in 1082/1082
sampled cases with 3 | j.

GOAL D  (warm-up, by decide): quadratic_edge_instances, first_hit_at_quadratic_edge.
-/

/-- p-th ternary digit, LSB-indexed (repo convention `digit3`). -/
def d (p x : Nat) : Nat := x / 3 ^ p % 3

/-- The stabilised unit e(s) = (4^(3^s) - 1) / 3^(s+1); integrality is theorem `pow4_3s_eq`. -/
def e (s : Nat) : Nat := (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)

/-- The quadratic binomial coefficient q j = C(j,2) = j(j-1)/2 (theorem `two_mul_q`). -/
def q : Nat → Nat
  | 0 => 0
  | j + 1 => q j + j

/-- Ring-free normaliser for ℕ: distribute `*` over `+`, canonical-order products and sums
by ordered rewriting (so that `omega` sees identical atoms), then finish with `omega` if needed. -/
macro "nring" : tactic =>
  `(tactic|
    (simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      <;> try omega))

/-- `nring` with one extra simp lemma `h` (typically a pointwise rewrite hypothesis). -/
macro "nringh" h:(Lean.Parser.Tactic.simpLemma) : tactic =>
  `(tactic|
    (simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, $h]
      <;> try omega))

/-! ### Basic digit lemmas -/

theorem three_pow_pos (k : Nat) : 0 < 3 ^ k := Nat.pow_pos (by decide)

theorem pow3_succ_mod (k : Nat) : 3 ^ (k + 1) % 3 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 (show 1 ≤ k + 1 by omega))

theorem pow4_mod_three (a : Nat) : 4 ^ a % 3 = 1 := by
  induction a with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- Shifting the row index by s+1 is dividing the number by 3^(s+1). -/
theorem digit_shift (x s i : Nat) : d (s + 1 + i) x = d i (x / 3 ^ (s + 1)) := by
  unfold d
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- Digits below column k agree when the numbers agree mod 3^k. -/
theorem digit_eq_of_mod {x y : Nat} {k p : Nat} (hk : p + 1 ≤ k) (h : x % 3 ^ k = y % 3 ^ k) :
    d p x = d p y := by
  have hdvd : 3 ^ (p + 1) ∣ 3 ^ k := Nat.pow_dvd_pow 3 hk
  have hx : x % 3 ^ (p + 1) = x % 3 ^ k % 3 ^ (p + 1) := (Nat.mod_mod_of_dvd x hdvd).symm
  have hy : y % 3 ^ (p + 1) = y % 3 ^ k % 3 ^ (p + 1) := (Nat.mod_mod_of_dvd y hdvd).symm
  unfold d
  have ez (z : Nat) : z / 3 ^ p % 3 = z % 3 ^ (p + 1) / 3 ^ p := by
    rw [Nat.pow_succ]
    exact (Nat.mod_mul_right_div_self z (3 ^ p) 3).symm
  rw [ez x, ez y, hx, h, hy]

/-- Adding a multiple of 3^(s+1) does not change digits in columns 0..s. -/
theorem digit_add_multiple (r W s i : Nat) (hi : i + 1 ≤ s + 1) :
    d i (r + 3 ^ (s + 1) * W) = d i r := by
  apply digit_eq_of_mod hi
  rw [Nat.add_mul_mod_self_left]

/-! ### GOAL D — warm-up by `decide` (checked against Python first: pycheck.py) -/

/-- The four suggested instances of the quadratic-edge law d_(2s+2)(4^K) = (L_(s+1) + 2) % 3,
L_(s+1) = d_(s+1)(4^a j e(s+1)), (a,s,j) = (0,1,1), (0,1,2), (1,1,1), (0,2,1). -/
theorem quadratic_edge_instances :
    d 4 (4 ^ (0 + 3 ^ 1 * 1)) = (d 2 (4 ^ 0 * 1 * e 2) + 2) % 3 ∧
    d 4 (4 ^ (0 + 3 ^ 1 * 2)) = (d 2 (4 ^ 0 * 2 * e 2) + 2) % 3 ∧
    d 4 (4 ^ (1 + 3 ^ 1 * 1)) = (d 2 (4 ^ 1 * 1 * e 2) + 2) % 3 ∧
    d 6 (4 ^ (0 + 3 ^ 2 * 1)) = (d 3 (4 ^ 0 * 1 * e 3) + 2) % 3 := by
  decide

/-- The explicit digits behind `quadratic_edge_instances`
((0,1,1): 64 = 2101₃, edge digit 0 — suppression; (0,1,2): edge digit 2;
(1,1,1): 256 = 100111₃ is quiet, edge digit 0 — suppression; (0,2,1): edge digit 2). -/
theorem quadratic_edge_values :
    d 4 (4 ^ 3) = 0 ∧ d 2 (e 2) = 1 ∧
    d 4 (4 ^ 6) = 2 ∧ d 2 (2 * e 2) = 0 ∧
    d 4 (4 ^ 4) = 0 ∧ d 2 (4 * e 2) = 1 ∧
    d 6 (4 ^ 9) = 2 ∧ d 3 (e 3) = 0 := by
  decide

/-- The first digit 2 of 4^K sits exactly at the quadratic edge 2s+2 (the "trap door"):
K = a + 3^s j with (a,s,j) = (0,1,7), (1,1,19), (0,2,16), (1,2,4); 3 ∤ j in each case. -/
theorem first_hit_at_quadratic_edge :
    ((∀ p, p < 2 * 1 + 2 → d p (4 ^ (0 + 3 ^ 1 * 7)) ≠ 2) ∧ d (2 * 1 + 2) (4 ^ (0 + 3 ^ 1 * 7)) = 2) ∧
    ((∀ p, p < 2 * 1 + 2 → d p (4 ^ (1 + 3 ^ 1 * 19)) ≠ 2) ∧ d (2 * 1 + 2) (4 ^ (1 + 3 ^ 1 * 19)) = 2) ∧
    ((∀ p, p < 2 * 2 + 2 → d p (4 ^ (0 + 3 ^ 2 * 16)) ≠ 2) ∧ d (2 * 2 + 2) (4 ^ (0 + 3 ^ 2 * 16)) = 2) ∧
    ((∀ p, p < 2 * 2 + 2 → d p (4 ^ (1 + 3 ^ 2 * 4)) ≠ 2) ∧ d (2 * 2 + 2) (4 ^ (1 + 3 ^ 2 * 4)) = 2) ∧
    7 % 3 ≠ 0 ∧ 19 % 3 ≠ 0 ∧ 16 % 3 ≠ 0 ∧ 4 % 3 ≠ 0 := by
  decide

/-! ### GOAL A — LTE for the base 4 at the stabilised exponents 3^s -/

theorem pow_three (X : Nat) : X ^ 3 = X * X * X := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]

/-- The factorisation x^3 - 1 = (x - 1)(x^2 + x + 1), written with x = 1 + t to avoid subtraction. -/
theorem cube_fact (t : Nat) : (1 + t) * (1 + t) * (1 + t) = 1 + t * ((1 + t) * (1 + t) + (1 + t) + 1) := by
  nring

/-- When y = 3z the second factor x^2 + x + 1 (x = 1 + y) is exactly 3 times a unit. -/
theorem three_unit (y z : Nat) (hy : y = 3 * z) :
    (1 + y) * (1 + y) + (1 + y) + 1 = 3 * (1 + y + z * y) := by
  have hyy : y * y = 3 * (z * y) := by rw [hy, Nat.mul_assoc]
  have hsquare : (1 + y) * (1 + y) = 1 + 2 * y + y * y := by nring
  rw [hsquare, hyy]
  nring

/-- The induction step of GOAL A, isolated: from 4^(3^s) = 1 + 3^(s+1) e(s) one gets
4^(3^(s+1)) - 1 = 3^(s+2) * (e(s) * G) with G = 1 + 3^(s+1) e(s) + 3^(2s+1) e(s)^2. -/
theorem factor_succ (s : Nat) (ih : 4 ^ (3 ^ s) = 1 + 3 ^ (s + 1) * e s) :
    4 ^ (3 ^ (s + 1)) - 1 =
      3 ^ (s + 2) * (e s * (1 + 3 ^ (s + 1) * e s + 3 ^ (2 * s + 1) * e s * e s)) := by
  have hp : 3 ^ (s + 1) = 3 ^ s * 3 := by rw [Nat.pow_succ]
  have hpos : 1 ≤ 4 ^ (3 ^ s) := Nat.one_le_pow _ 4 (by decide)
  have hpos3 : 1 ≤ 4 ^ (3 ^ s) * 4 ^ (3 ^ s) * 4 ^ (3 ^ s) := by
    have := Nat.one_le_pow 3 (4 ^ (3 ^ s)) (Nat.pow_pos (show 0 < 4 by decide))
    rw [pow_three] at this
    exact this
  -- (1) the factorisation of 4^(3^(s+1)) - 1
  have hf : 4 ^ (3 ^ (s + 1)) - 1 =
      (4 ^ (3 ^ s) - 1) * (4 ^ (3 ^ s) * 4 ^ (3 ^ s) + 4 ^ (3 ^ s) + 1) := by
    have hc := cube_fact (4 ^ (3 ^ s) - 1)
    have h1 : 1 + (4 ^ (3 ^ s) - 1) = 4 ^ (3 ^ s) := by omega
    rw [h1] at hc
    have hcube : 4 ^ (3 ^ (s + 1)) = 4 ^ (3 ^ s) * 4 ^ (3 ^ s) * 4 ^ (3 ^ s) := by
      rw [hp, Nat.pow_mul, pow_three]
    omega
  -- (2) the first factor
  have hfirst : 4 ^ (3 ^ s) - 1 = 3 ^ (s + 1) * e s := by omega
  -- (3) the second factor is 3 times a unit
  have hz : 3 ^ (s + 1) * e s = 3 * (3 ^ s * e s) := by rw [hp]; nring
  have hzy : 3 ^ s * 3 ^ (s + 1) = 3 ^ (2 * s + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hsecond : 4 ^ (3 ^ s) * 4 ^ (3 ^ s) + 4 ^ (3 ^ s) + 1 =
      3 * (1 + 3 ^ (s + 1) * e s + 3 ^ (2 * s + 1) * e s * e s) := by
    rw [ih, three_unit _ _ hz]
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm, Nat.add_assoc, hzy]
  -- (4) combine
  have hu : 3 ^ (s + 2) = 3 * 3 ^ (s + 1) := by rw [Nat.pow_succ]; nring
  rw [hf, hfirst, hsecond]
  nringh hu

/-- GOAL A(i): 4^(3^s) = 1 + 3^(s+1) * e s.  Hence e s is an exact integer and
3^(s+1) divides 4^(3^s) - 1 for every s. -/
theorem pow4_3s_eq (s : Nat) : 4 ^ (3 ^ s) = 1 + 3 ^ (s + 1) * e s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h := factor_succ s ih
    have hpos : 1 ≤ 4 ^ (3 ^ (s + 1)) := Nat.one_le_pow _ 4 (by decide)
    have he : e (s + 1) = e s * (1 + 3 ^ (s + 1) * e s + 3 ^ (2 * s + 1) * e s * e s) :=
      Nat.div_eq_of_eq_mul_right (three_pow_pos (s + 2)) h
    rw [he, ← h]
    omega

/-- GOAL A(i), divisibility form. -/
theorem dvd_pow4 (s : Nat) : 3 ^ (s + 1) ∣ 4 ^ (3 ^ s) - 1 :=
  ⟨e s, by have := pow4_3s_eq s; have := Nat.one_le_pow (3 ^ s) 4 (by decide); omega⟩

/-- The stabilised recursion for e: e(s+1) = e(s) * G with G ≡ 1 (mod 3). -/
theorem e_succ (s : Nat) :
    e (s + 1) = e s * (1 + 3 ^ (s + 1) * e s + 3 ^ (2 * s + 1) * e s * e s) := by
  exact Nat.div_eq_of_eq_mul_right (three_pow_pos (s + 2)) (factor_succ s (pow4_3s_eq s))

/-- GOAL A(ii), unit form: e(s) ≡ 1 (mod 3) for every s. -/
theorem e_mod_three (s : Nat) : e s % 3 = 1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [e_succ]
    simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod, pow3_succ_mod, ih]

/-- GOAL A(ii): the valuation is exact — 3^(s+2) does NOT divide 4^(3^s) - 1. -/
theorem not_dvd_pow4 (s : Nat) : ¬ 3 ^ (s + 2) ∣ 4 ^ (3 ^ s) - 1 := by
  intro hdvd
  have h := pow4_3s_eq s
  have hpos : 1 ≤ 4 ^ (3 ^ s) := Nat.one_le_pow _ 4 (by decide)
  have hsub : 4 ^ (3 ^ s) - 1 = 3 ^ (s + 1) * e s := by omega
  rw [hsub] at hdvd
  -- e s = 3 * (e s / 3) + 1
  have hdm : 3 * (e s / 3) + e s % 3 = e s := Nat.div_add_mod (e s) 3
  have h3 : e s % 3 = 1 := e_mod_three s
  have he : e s = 3 * (e s / 3) + 1 := by omega
  rw [he] at hdvd
  -- 3^(s+1) * (3 * k + 1) = 3^(s+2) * k + 3^(s+1)
  have hsplit : 3 ^ (s + 1) * (3 * (e s / 3) + 1) = 3 ^ (s + 2) * (e s / 3) + 3 ^ (s + 1) := by
    have hu : 3 ^ (s + 2) = 3 * 3 ^ (s + 1) := by rw [Nat.pow_succ]; nring
    nringh hu
  rw [hsplit] at hdvd
  have hdvd1 : 3 ^ (s + 2) ∣ 3 ^ (s + 2) * (e s / 3) := ⟨e s / 3, rfl⟩
  have hdvd2 : 3 ^ (s + 2) ∣ 3 ^ (s + 1) := by
    rw [← Nat.add_sub_cancel_left (3 ^ (s + 2) * (e s / 3)) (3 ^ (s + 1))]
    exact Nat.dvd_sub hdvd hdvd1
  have hle := Nat.le_of_dvd (three_pow_pos (s + 1)) hdvd2
  have hlt : 3 ^ (s + 1) < 3 ^ (s + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-! ### The weak binomial expansion  (1 + x)^j = 1 + j x + x^2 q(j) + x^3 c -/

/-- By induction on j: (1 + x)^j = 1 + j*x + x^2 * q j + x^3 * c for some c.
(The exact quadratic coefficient is q j = C(j,2); everything from degree 3 on is lumped into c.) -/
theorem binom_quad (x j : Nat) : ∃ c, (1 + x) ^ j = 1 + j * x + x * x * q j + x * x * x * c := by
  induction j with
  | zero => exact ⟨0, by simp [q]⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + q j + x * c, ?_⟩
    rw [Nat.pow_succ, hc]
    simp only [q]
    nring

/-- q j is the binomial coefficient C(j,2): 2 q(j) = j (j - 1). -/
theorem two_mul_q (j : Nat) : 2 * q j = j * (j - 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : 2 * q (j + 1) = 2 * q j + 2 * j := by simp [q]; omega
    rw [h, ih]
    cases j with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
      nring

theorem q_add_three (j : Nat) : q (j + 3) = q j + 3 * j + 3 := by
  have h1 : q (j + 3) = q (j + 2) + (j + 2) := rfl
  have h2 : q (j + 2) = q (j + 1) + (j + 1) := rfl
  have h3 : q (j + 1) = q j + j := rfl
  rw [h1, h2, h3]
  omega

theorem q_mod_aux (k : Nat) : ∀ t, 1 ≤ t → t ≤ 2 → q (3 * k + t) % 3 = (3 * k + t + 2) % 3 := by
  induction k with
  | zero =>
    intro t h1 h2
    have ht : t = 1 ∨ t = 2 := by omega
    obtain ht | ht := ht <;> rw [ht] <;> decide
  | succ k ih =>
    intro t h1 h2
    have h : 3 * (k + 1) + t = 3 * k + t + 3 := by omega
    rw [h, q_add_three]
    have := ih t h1 h2
    omega

/-- For 3 ∤ j the quadratic coefficient satisfies C(j,2) ≡ j + 2 (mod 3). -/
theorem q_mod_three (j : Nat) (hj : j % 3 ≠ 0) : q j % 3 = (j + 2) % 3 := by
  have hd : 3 * (j / 3) + j % 3 = j := Nat.div_add_mod j 3
  have hk := q_mod_aux (j / 3) (j % 3) (by omega) (by omega)
  rw [hd] at hk
  exact hk

/-! ### The exact decomposition of 4^K behind Theorems I and II -/

/-- Pure algebra: substituting x = u * e into the binomial expansion, with u (u z) = v z. -/
theorem decomp_algebra (f u v e j Q c : Nat) (h2 : ∀ z, u * (u * z) = v * z) :
    f * (1 + j * (u * e) + (u * e) * (u * e) * Q + (u * e) * (u * e) * (u * e) * c) =
      f + u * (f * j * e) + v * (f * Q * e * e + u * (f * (e * e * e) * c)) := by
  nringh h2

theorem pow3_sq (s : Nat) : 3 ^ (s + 1) * 3 ^ (s + 1) = 3 ^ (2 * s + 2) := by
  rw [← Nat.pow_add]; congr 1; omega

theorem pow3_sq_pointwise (s : Nat) : ∀ z, 3 ^ (s + 1) * (3 ^ (s + 1) * z) = 3 ^ (2 * s + 2) * z := by
  intro z
  rw [← Nat.mul_assoc, pow3_sq]

/-- THE DECOMPOSITION.  For K = a + 3^s j, with M = 4^a j e(s):
4^K = 4^a + 3^(s+1) M + 3^(2s+2) (4^a q(j) e(s)^2 + 3^(s+1) * 4^a e(s)^3 c)  for a suitable c. -/
theorem four_pow_K_decomp (a j s : Nat) :
    ∃ c, 4 ^ (a + 3 ^ s * j) = 4 ^ a + 3 ^ (s + 1) * (4 ^ a * j * e s)
        + 3 ^ (2 * s + 2) * (4 ^ a * q j * e s * e s + 3 ^ (s + 1) * (4 ^ a * (e s * e s * e s) * c)) := by
  obtain ⟨c, hc⟩ := binom_quad (3 ^ (s + 1) * e s) j
  refine ⟨c, ?_⟩
  rw [Nat.pow_add, Nat.pow_mul, pow4_3s_eq, hc]
  exact decomp_algebra (4 ^ a) (3 ^ (s + 1)) (3 ^ (2 * s + 2)) (e s) j (q j) c (pow3_sq_pointwise s)

/-- Pure algebra: regrouping 3^(s+1) (3^(s+1) R + r) as 3^(2s+2) R + 3^(s+1) r. -/
theorem decomp_regroup (f u v r R Q c : Nat) (h2 : ∀ z, u * (u * z) = v * z) :
    f + u * (u * R + r) + v * (Q + u * c) = (f + u * r) + v * (R + Q + u * c) := by
  nringh h2

/-- The decomposition with M = 4^a j e(s) split as M = 3^(s+1) R + r (R = M / 3^(s+1), r = M % 3^(s+1)). -/
theorem four_pow_K_regrouped (a j s : Nat) :
    ∃ c, 4 ^ (a + 3 ^ s * j) = (4 ^ a + 3 ^ (s + 1) * ((4 ^ a * j * e s) % 3 ^ (s + 1)))
        + 3 ^ (2 * s + 2) * ((4 ^ a * j * e s) / 3 ^ (s + 1) + 4 ^ a * q j * e s * e s
            + 3 ^ (s + 1) * c) := by
  obtain ⟨c, hc⟩ := four_pow_K_decomp a j s
  have hdm : 3 ^ (s + 1) * ((4 ^ a * j * e s) / 3 ^ (s + 1)) + (4 ^ a * j * e s) % 3 ^ (s + 1)
      = 4 ^ a * j * e s := Nat.div_add_mod _ _
  rw [← hdm] at hc
  refine ⟨4 ^ a * (e s * e s * e s) * c, ?_⟩
  rw [hc]
  exact decomp_regroup _ _ _ _ _ _ _ (pow3_sq_pointwise s)

/-- The low block is untouched: 4^K = 4^a + 3^(s+1) * (something). -/
theorem four_pow_K_low (a j s : Nat) :
    ∃ W, 4 ^ (a + 3 ^ s * j) = 4 ^ a + 3 ^ (s + 1) * W := by
  obtain ⟨c, hc⟩ := four_pow_K_decomp a j s
  refine ⟨(4 ^ a * j * e s) + 3 ^ (s + 1) * (4 ^ a * q j * e s * e s)
      + 3 ^ (2 * s + 2) * (4 ^ a * (e s * e s * e s) * c), ?_⟩
  rw [hc]
  nringh (pow3_sq_pointwise s)

/-- The tail 4^a + 3^(s+1) r is below 3^(2s+2). -/
theorem tail_lt (a s r : Nat) (ha : 4 ^ a < 3 ^ (s + 1)) (hr : r < 3 ^ (s + 1)) :
    4 ^ a + 3 ^ (s + 1) * r < 3 ^ (2 * s + 2) := by
  calc 4 ^ a + 3 ^ (s + 1) * r < 3 ^ (s + 1) + 3 ^ (s + 1) * r := by omega
    _ = 3 ^ (s + 1) * (r + 1) := by nring
    _ ≤ 3 ^ (s + 1) * 3 ^ (s + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = 3 ^ (2 * s + 2) := pow3_sq s

/-! ### GOAL B — THEOREM I (exact spine) -/

/-- THEOREM I (exact spine, integer form).  4^a < 3^(s+1), K = a + 3^s j (any j ≥ 0):
for every row i ≤ s the digit of 4^K at position s+1+i equals digit i of (4^a j e(s)) % 3^(s+1). -/
theorem theorem_I (a j s i : Nat) (ha : 4 ^ a < 3 ^ (s + 1)) (hi : i ≤ s) :
    d (s + 1 + i) (4 ^ (a + 3 ^ s * j)) = d i ((4 ^ a * j * e s) % 3 ^ (s + 1)) := by
  obtain ⟨c, hc⟩ := four_pow_K_regrouped a j s
  have hsq : ∀ z, 3 ^ (2 * s + 2) * z = 3 ^ (s + 1) * (3 ^ (s + 1) * z) :=
    fun z => (pow3_sq_pointwise s z).symm
  have hreg : 4 ^ a + 3 ^ (s + 1) * ((4 ^ a * j * e s) % 3 ^ (s + 1))
      + 3 ^ (s + 1) * (3 ^ (s + 1) * ((4 ^ a * j * e s) / 3 ^ (s + 1) + 4 ^ a * q j * e s * e s
        + 3 ^ (s + 1) * c))
      = 4 ^ a + 3 ^ (s + 1) * ((4 ^ a * j * e s) % 3 ^ (s + 1)
        + 3 ^ (s + 1) * ((4 ^ a * j * e s) / 3 ^ (s + 1) + 4 ^ a * q j * e s * e s
          + 3 ^ (s + 1) * c)) := by
    nring
  have hdiv : 4 ^ (a + 3 ^ s * j) / 3 ^ (s + 1) =
      (4 ^ a * j * e s) % 3 ^ (s + 1) + 3 ^ (s + 1) * ((4 ^ a * j * e s) / 3 ^ (s + 1)
        + 4 ^ a * q j * e s * e s + 3 ^ (s + 1) * c) := by
    rw [hc, hsq, hreg, Nat.add_mul_div_left _ _ (three_pow_pos (s + 1)), Nat.div_eq_of_lt ha,
      Nat.zero_add]
  rw [digit_shift, hdiv, digit_add_multiple _ _ _ _ (by omega)]

/-- THEOREM I without the `%`: digits at positions s+1..2s+1 of 4^K are digits 0..s of 4^a j e(s). -/
theorem theorem_I' (a j s i : Nat) (ha : 4 ^ a < 3 ^ (s + 1)) (hi : i ≤ s) :
    d (s + 1 + i) (4 ^ (a + 3 ^ s * j)) = d i (4 ^ a * j * e s) := by
  rw [theorem_I a j s i ha hi]
  exact digit_eq_of_mod (k := s + 1) (by omega) (Nat.mod_mod _ _)

/-- The low block of 4^K (positions 0..s) is the block of 4^a itself. -/
theorem theorem_I_low (a j s i : Nat) (hi : i ≤ s) :
    d i (4 ^ (a + 3 ^ s * j)) = d i (4 ^ a) := by
  obtain ⟨W, hW⟩ := four_pow_K_low a j s
  rw [hW, digit_add_multiple _ _ _ _ (by omega)]

/-! ### GOAL C — THEOREM II (first nonlinear boundary) -/

/-- Pure algebra: M + u X = r + u (R + X) when u R + r = M. -/
theorem split_add (M u r R X : Nat) (h : u * R + r = M) : M + u * X = r + u * (R + X) := by
  rw [← h]
  nring

/-- The exact integer value of the row-(s+1) observation:
d_(s+1)(4^a j e(s+1)) = ( R + M e(s) + 3^s M e(s)^2 ) % 3, with M = 4^a j e(s), R = M / 3^(s+1). -/
theorem L_exact (a j s : Nat) :
    d (s + 1) (4 ^ a * j * e (s + 1)) =
      ((4 ^ a * j * e s) / 3 ^ (s + 1) + (4 ^ a * j * e s) * e s
        + 3 ^ s * ((4 ^ a * j * e s) * e s * e s)) % 3 := by
  have hst : 3 ^ (s + 1) * 3 ^ s = 3 ^ (2 * s + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hstep : 4 ^ a * j * e (s + 1) =
      (4 ^ a * j * e s) + 3 ^ (s + 1) * ((4 ^ a * j * e s) * e s
        + 3 ^ s * ((4 ^ a * j * e s) * e s * e s)) := by
    rw [e_succ, ← hst]
    nring
  have h2 : 4 ^ a * j * e (s + 1) = (4 ^ a * j * e s) % 3 ^ (s + 1)
      + 3 ^ (s + 1) * ((4 ^ a * j * e s) / 3 ^ (s + 1) + ((4 ^ a * j * e s) * e s
        + 3 ^ s * ((4 ^ a * j * e s) * e s * e s))) := by
    rw [hstep]
    exact split_add _ _ _ _ _ (Nat.div_add_mod _ _)
  unfold d
  rw [h2, Nat.add_mul_div_left _ _ (three_pow_pos (s + 1)), Nat.div_eq_of_lt (Nat.mod_lt _ (three_pow_pos _)),
    Nat.zero_add, Nat.add_assoc]

/-- For s ≥ 1 the row-(s+1) observation simplifies to (R + j) % 3. -/
theorem Ls (a j s : Nat) (hs : 1 ≤ s) :
    d (s + 1) (4 ^ a * j * e (s + 1)) = ((4 ^ a * j * e s) / 3 ^ (s + 1) + j) % 3 := by
  rw [L_exact]
  have hs3 : 3 ^ s % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 hs)
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [pow4_mod_three, e_mod_three, hs3]
  omega

/-- THEOREM II, exact form (valid for every j, no hypothesis on j mod 3):
the digit at the quadratic edge 2s+2 is ( M / 3^(s+1) + 4^a q(j) e(s)^2 ) % 3. -/
theorem edge_exact (a j s : Nat) (ha : 4 ^ a < 3 ^ (s + 1)) :
    d (2 * s + 2) (4 ^ (a + 3 ^ s * j)) =
      ((4 ^ a * j * e s) / 3 ^ (s + 1) + 4 ^ a * q j * e s * e s) % 3 := by
  obtain ⟨c, hc⟩ := four_pow_K_regrouped a j s
  have hr : (4 ^ a * j * e s) % 3 ^ (s + 1) < 3 ^ (s + 1) := Nat.mod_lt _ (three_pow_pos _)
  have hT := tail_lt a s _ ha hr
  have hdiv : 4 ^ (a + 3 ^ s * j) / 3 ^ (2 * s + 2) =
      (4 ^ a * j * e s) / 3 ^ (s + 1) + 4 ^ a * q j * e s * e s + 3 ^ (s + 1) * c := by
    rw [hc, Nat.add_mul_div_left _ _ (three_pow_pos (2 * s + 2)), Nat.div_eq_of_lt hT, Nat.zero_add]
  unfold d
  rw [hdiv]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.add_zero, pow3_succ_mod, Nat.zero_mul, Nat.zero_mod]

/-- THEOREM II (first nonlinear boundary, integer form).  s ≥ 1, 3 ∤ j, 4^a < 3^(s+1), K = a + 3^s j:
the digit of 4^K at the quadratic edge 2s+2 is the row-(s+1) observation shifted by 2 (mod 3). -/
theorem theorem_II (a j s : Nat) (hs : 1 ≤ s) (hj : j % 3 ≠ 0) (ha : 4 ^ a < 3 ^ (s + 1)) :
    d (2 * s + 2) (4 ^ (a + 3 ^ s * j)) = (d (s + 1) (4 ^ a * j * e (s + 1)) + 2) % 3 := by
  rw [edge_exact a j s ha, Ls a j s hs]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [pow4_mod_three, e_mod_three, q_mod_three j hj]
  omega

/-- THEOREM II with the right-hand side written entirely in terms of e(s):
d_(2s+2)(4^K) = ( M / 3^(s+1) + j + 2 ) % 3. -/
theorem theorem_II' (a j s : Nat) (hs : 1 ≤ s) (hj : j % 3 ≠ 0) (ha : 4 ^ a < 3 ^ (s + 1)) :
    d (2 * s + 2) (4 ^ (a + 3 ^ s * j)) = ((4 ^ a * j * e s) / 3 ^ (s + 1) + j + 2) % 3 := by
  rw [theorem_II a j s hs hj ha, Ls a j s hs]
  omega

/-- Trap door: when the row-(s+1) observation is 0, the quadratic edge carries a digit 2. -/
theorem trap_door (a j s : Nat) (hs : 1 ≤ s) (hj : j % 3 ≠ 0) (ha : 4 ^ a < 3 ^ (s + 1))
    (hL : d (s + 1) (4 ^ a * j * e (s + 1)) = 0) : d (2 * s + 2) (4 ^ (a + 3 ^ s * j)) = 2 := by
  rw [theorem_II a j s hs hj ha, hL]

/-- Suppression: when the row-(s+1) observation is 1, the quadratic edge carries a digit 0. -/
theorem suppression (a j s : Nat) (hs : 1 ≤ s) (hj : j % 3 ≠ 0) (ha : 4 ^ a < 3 ^ (s + 1))
    (hL : d (s + 1) (4 ^ a * j * e (s + 1)) = 1) : d (2 * s + 2) (4 ^ (a + 3 ^ s * j)) = 0 := by
  rw [theorem_II a j s hs hj ha, hL]

/-- Cancellation: when the row-(s+1) observation is 2, the quadratic edge carries a digit 1. -/
theorem cancellation (a j s : Nat) (hs : 1 ≤ s) (hj : j % 3 ≠ 0) (ha : 4 ^ a < 3 ^ (s + 1))
    (hL : d (s + 1) (4 ^ a * j * e (s + 1)) = 2) : d (2 * s + 2) (4 ^ (a + 3 ^ s * j)) = 1 := by
  rw [theorem_II a j s hs hj ha, hL]
/-! ### BONUS — GOAL A in full: LTE for 4^n - 1 at every n ≥ 1, with an explicit valuation -/

/-- If 3^(k+1) | X and the quotient is a unit mod 3, then 3^(k+2) ∤ X. -/
theorem not_dvd_of_rem (k X : Nat) (h1 : 3 ^ (k + 1) ∣ X) (h2 : (X / 3 ^ (k + 1)) % 3 ≠ 0) :
    ¬ 3 ^ (k + 2) ∣ X := by
  intro hdvd
  have hX : X = 3 ^ (k + 1) * (X / 3 ^ (k + 1)) := (Nat.mul_div_cancel' h1).symm
  have hdm : 3 * ((X / 3 ^ (k + 1)) / 3) + (X / 3 ^ (k + 1)) % 3 = X / 3 ^ (k + 1) :=
    Nat.div_add_mod _ 3
  have hr : (X / 3 ^ (k + 1)) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hpos : 0 < (X / 3 ^ (k + 1)) % 3 := by omega
  have hu : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [Nat.pow_succ]; nring
  have hsplit : 3 ^ (k + 1) * (X / 3 ^ (k + 1)) =
      3 ^ (k + 2) * ((X / 3 ^ (k + 1)) / 3) + 3 ^ (k + 1) * ((X / 3 ^ (k + 1)) % 3) := by
    conv => lhs; rw [← hdm]
    nringh hu
  rw [hX, hsplit] at hdvd
  have hdvd1 : 3 ^ (k + 2) ∣ 3 ^ (k + 2) * ((X / 3 ^ (k + 1)) / 3) := ⟨_, rfl⟩
  have hdvd2 : 3 ^ (k + 2) ∣ 3 ^ (k + 1) * ((X / 3 ^ (k + 1)) % 3) := by
    rw [← Nat.add_sub_cancel_left (3 ^ (k + 2) * ((X / 3 ^ (k + 1)) / 3)) (3 ^ (k + 1) * ((X / 3 ^ (k + 1)) % 3))]
    exact Nat.dvd_sub hdvd hdvd1
  have hle := Nat.le_of_dvd (Nat.mul_pos (three_pow_pos _) hpos) hdvd2
  have hlt : 3 ^ (k + 1) * ((X / 3 ^ (k + 1)) % 3) < 3 ^ (k + 1) * 3 :=
    Nat.mul_lt_mul_of_pos_left hr (three_pow_pos _)
  have he : 3 ^ (k + 1) * 3 = 3 ^ (k + 2) := by rw [Nat.pow_succ]; nring
  omega

/-- The 3-adic valuation v_3(n), by recursion on divisibility by 3 (v_3 0 = 0 by convention). -/
def v3 : Nat → Nat
  | 0 => 0
  | n + 1 => if (n + 1) % 3 = 0 then v3 ((n + 1) / 3) + 1 else 0
termination_by n => n
decreasing_by
  simp_wf
  omega

theorem v3_of_dvd {n : Nat} (h : (n + 1) % 3 = 0) : v3 (n + 1) = v3 ((n + 1) / 3) + 1 := by
  simp only [v3]
  rw [if_pos h]

theorem v3_of_not_dvd {n : Nat} (h : ¬ (n + 1) % 3 = 0) : v3 (n + 1) = 0 := by
  simp only [v3]
  rw [if_neg h]

theorem v3_eq_zero_of_not_dvd {n : Nat} (hn : 1 ≤ n) (h3 : ¬ 3 ∣ n) : v3 n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h : ¬ (k + 1) % 3 = 0 := fun hc => h3 ((Nat.dvd_iff_mod_eq_zero).mpr hc)
  exact v3_of_not_dvd h

theorem v3_spec_aux : ∀ k n, n ≤ k → 1 ≤ n →
    n = 3 ^ v3 n * (n / 3 ^ v3 n) ∧ (n / 3 ^ v3 n) % 3 ≠ 0 := by
  intro k
  induction k with
  | zero => intro n hk hn; omega
  | succ k ih =>
    intro n hk hn
    by_cases h3 : n % 3 = 0
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hv : v3 (k' + 1) = v3 ((k' + 1) / 3) + 1 := v3_of_dvd (by simpa using h3)
      obtain ⟨h1, h2⟩ := ih ((k' + 1) / 3) (by omega) (by omega)
      have hn3 : k' + 1 = 3 * ((k' + 1) / 3) := by
        have := Nat.div_add_mod (k' + 1) 3
        omega
      have hdiv : (k' + 1) / (3 ^ v3 ((k' + 1) / 3) * 3) = (k' + 1) / 3 / 3 ^ v3 ((k' + 1) / 3) := by
        rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      refine ⟨?_, ?_⟩
      · show (k' + 1 : Nat) = _
        rw [hv, Nat.pow_succ]
        calc k' + 1 = 3 * ((k' + 1) / 3) := hn3
          _ = 3 * (3 ^ v3 ((k' + 1) / 3) * ((k' + 1) / 3 / 3 ^ v3 ((k' + 1) / 3))) :=
              congrArg (fun z => 3 * z) h1
          _ = 3 ^ v3 ((k' + 1) / 3) * 3 * ((k' + 1) / (3 ^ v3 ((k' + 1) / 3) * 3)) := by
              rw [hdiv]; nring
      · show (k' + 1 : Nat) / _ % 3 ≠ 0
        rw [hv, Nat.pow_succ, hdiv]
        exact h2
    · have hv : v3 n = 0 := v3_eq_zero_of_not_dvd hn (by omega)
      refine ⟨?_, ?_⟩
      · rw [hv, Nat.pow_zero, Nat.div_one]; nring
      · rw [hv, Nat.pow_zero, Nat.div_one]
        exact h3

/-- For n ≥ 1: n = 3^(v_3 n) * m with 3 ∤ m, where m = n / 3^(v_3 n). -/
theorem v3_spec (n : Nat) (hn : 1 ≤ n) :
    n = 3 ^ v3 n * (n / 3 ^ v3 n) ∧ (n / 3 ^ v3 n) % 3 ≠ 0 :=
  v3_spec_aux n n (Nat.le_refl n) hn

/-- GOAL A in full (LTE for the base 4): for every n ≥ 1,
3^(v_3 n + 1) divides 4^n - 1 and 3^(v_3 n + 2) does not. -/
theorem lte_pow4 (n : Nat) (hn : 1 ≤ n) :
    3 ^ (v3 n + 1) ∣ 4 ^ n - 1 ∧ ¬ 3 ^ (v3 n + 2) ∣ 4 ^ n - 1 := by
  obtain ⟨hm, h3m⟩ := v3_spec n hn
  obtain ⟨c, hc⟩ := four_pow_K_decomp 0 (n / 3 ^ v3 n) (v3 n)
  rw [Nat.zero_add, ← hm] at hc
  simp only [Nat.pow_zero, Nat.one_mul] at hc
  have hpos : 1 ≤ 4 ^ n := Nat.one_le_pow _ 4 (by decide)
  have hsub : 4 ^ n - 1 = 3 ^ (v3 n + 1) * (n / 3 ^ v3 n * e (v3 n))
      + 3 ^ (2 * v3 n + 2) * (q (n / 3 ^ v3 n) * e (v3 n) * e (v3 n)
        + 3 ^ (v3 n + 1) * (e (v3 n) * e (v3 n) * e (v3 n) * c)) := by
    rw [hc]
    omega
  have hdvdZ : 3 ^ (v3 n + 1) ∣ 3 ^ (2 * v3 n + 2) * (q (n / 3 ^ v3 n) * e (v3 n) * e (v3 n)
      + 3 ^ (v3 n + 1) * (e (v3 n) * e (v3 n) * e (v3 n) * c)) :=
    ⟨_, (pow3_sq_pointwise (v3 n) _).symm⟩
  have hdvd : 3 ^ (v3 n + 1) ∣ 4 ^ n - 1 := by
    rw [hsub]
    exact Nat.dvd_add ⟨_, rfl⟩ hdvdZ
  refine ⟨hdvd, ?_⟩
  apply not_dvd_of_rem _ _ hdvd ?_
  have hq : (4 ^ n - 1) / 3 ^ (v3 n + 1) = n / 3 ^ v3 n * e (v3 n) + 3 ^ (v3 n + 1)
      * (q (n / 3 ^ v3 n) * e (v3 n) * e (v3 n)
        + 3 ^ (v3 n + 1) * (e (v3 n) * e (v3 n) * e (v3 n) * c)) := by
    rw [hsub]
    have hsq : ∀ z, 3 ^ (2 * v3 n + 2) * z = 3 ^ (v3 n + 1) * (3 ^ (v3 n + 1) * z) :=
      fun z => (pow3_sq_pointwise (v3 n) z).symm
    rw [hsq, Nat.add_mul_div_left _ _ (three_pow_pos (v3 n + 1)), Nat.mul_div_cancel_left _ (three_pow_pos _)]
  rw [hq]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, pow3_succ_mod, Nat.zero_mul, Nat.zero_mod,
    Nat.add_zero, Nat.mul_one, e_mod_three]
  exact h3m

/-! ### The trap door as a general theorem (Theorem S of the C-AMP seat) -/

/-- FIRST HIT AT THE QUADRATIC EDGE, in general.  If 4^a has no digit 2 in columns 0..s, the
linear observation 4^a j e(s) has no digit 2 in columns 0..s, and its column s+1 (read through
e(s+1)) is 0, then the FIRST digit 2 of 4^K sits exactly at the quadratic edge 2s+2. -/
theorem first_hit_at_quadratic_edge_general (a j s : Nat) (hs : 1 ≤ s) (hj : j % 3 ≠ 0)
    (ha : 4 ^ a < 3 ^ (s + 1)) (hlow : ∀ i, i ≤ s → d i (4 ^ a) ≠ 2)
    (hlin : ∀ i, i ≤ s → d i (4 ^ a * j * e s) ≠ 2) (hL : d (s + 1) (4 ^ a * j * e (s + 1)) = 0) :
    (∀ p, p < 2 * s + 2 → d p (4 ^ (a + 3 ^ s * j)) ≠ 2) ∧ d (2 * s + 2) (4 ^ (a + 3 ^ s * j)) = 2 := by
  refine ⟨?_, trap_door a j s hs hj ha hL⟩
  intro p hp
  by_cases hps : p ≤ s
  · rw [theorem_I_low a j s p hps]
    exact hlow p hps
  · obtain ⟨i, rfl⟩ : ∃ i, p = s + 1 + i := ⟨p - (s + 1), by omega⟩
    rw [theorem_I' a j s i ha (by omega)]
    exact hlin i (by omega)

/-- The concrete instance (a,s,j) = (0,1,7), K = 21, derived from the general theorem. -/
theorem first_hit_K21_derived :
    (∀ p, p < 4 → d p (4 ^ (0 + 3 ^ 1 * 7)) ≠ 2) ∧ d 4 (4 ^ (0 + 3 ^ 1 * 7)) = 2 :=
  first_hit_at_quadratic_edge_general 0 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### How `theorem_II` translates to the u* form of the brief (comment, not a theorem)

In the brief, u* = log(4)/3 in Z_3 and L_i = d_i(4^a j u*).  Since 4^(3^s) = exp(3^(s+1) u*) one has
e(s) = (4^(3^s) - 1)/3^(s+1) = u* + 3^(s+1) u*^2/2 + O(3^(2s+2)), so u* ≡ e(s) (mod 3^(s+1)) and
u* ≡ e(s+1) (mod 3^(s+2)).  Consequently
  * for i ≤ s,  L_i = d_i(4^a j u*) = d_i(4^a j e(s)) — this is `theorem_I'`, so the integer
    statement IS the brief's Theorem I;
  * L_(s+1) = d_(s+1)(4^a j u*) = d_(s+1)(4^a j e(s+1)), the right-hand side of `theorem_II`.
The quadratic term of (1 + x)^j, x = 3^(s+1) e(s), is C(j,2) x^2, and C(j,2) = q(j) ≡ j + 2 (mod 3)
when 3 ∤ j (`q_mod_three`); the "+ 2" in `theorem_II` is exactly the discrepancy
C(j,2) - j between the quadratic coefficient and the linear prediction (Ls: the row-(s+1)
observation is (M/3^(s+1) + j) % 3, while edge_exact gives (M/3^(s+1) + C(j,2)) % 3).
All of this is integer arithmetic; no 3-adic object is constructed in this file. -/

/-! ### UNFINISHED (statements only, not proved)

1. Theorem Q of the C-AMP seat for j divisible by 3: with v = v_3(j),
   d_(2(s+v)+2)(4^(a + 3^s j)) = (L_(s+2v+1) + 2) % 3 for 4^a < 3^(s+1), where L is the linear
   observation.  Only the case v = 0 is proved here (`theorem_II`).  The formula with (L_(s+1)+2) % 3
   is false when 3 | j (Python: fails in 1082/1082 sampled cases), so the v = 0 hypothesis is sharp.

2. Theorem I with the hypothesis 4^a < 3^(s+1) weakened.  It cannot simply be dropped (Python:
   fails in 390/390 sampled cases with 4^a ≥ 3^(s+1)); a correct weakening would have to replace
   the low block 4^a by its residue mod 3^(s+1) and is not attempted.

3. Theorem III of the brief (arbitrarily delayed cancellation) is not touched.
-/

/-! ### Audit: axioms of every theorem in this file -/
#print axioms three_pow_pos
#print axioms pow3_succ_mod
#print axioms pow4_mod_three
#print axioms digit_shift
#print axioms digit_eq_of_mod
#print axioms digit_add_multiple
#print axioms quadratic_edge_instances
#print axioms quadratic_edge_values
#print axioms first_hit_at_quadratic_edge
#print axioms pow_three
#print axioms cube_fact
#print axioms three_unit
#print axioms factor_succ
#print axioms pow4_3s_eq
#print axioms dvd_pow4
#print axioms e_succ
#print axioms e_mod_three
#print axioms not_dvd_pow4
#print axioms binom_quad
#print axioms two_mul_q
#print axioms q_add_three
#print axioms q_mod_aux
#print axioms q_mod_three
#print axioms decomp_algebra
#print axioms pow3_sq
#print axioms pow3_sq_pointwise
#print axioms four_pow_K_decomp
#print axioms decomp_regroup
#print axioms four_pow_K_regrouped
#print axioms four_pow_K_low
#print axioms tail_lt
#print axioms theorem_I
#print axioms theorem_I'
#print axioms theorem_I_low
#print axioms split_add
#print axioms L_exact
#print axioms Ls
#print axioms edge_exact
#print axioms theorem_II
#print axioms theorem_II'
#print axioms trap_door
#print axioms suppression
#print axioms cancellation
#print axioms not_dvd_of_rem
#print axioms v3_of_dvd
#print axioms v3_of_not_dvd
#print axioms v3_eq_zero_of_not_dvd
#print axioms v3_spec_aux
#print axioms v3_spec
#print axioms lte_pow4
#print axioms first_hit_at_quadratic_edge_general
#print axioms first_hit_K21_derived
