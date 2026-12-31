/-
r10b_rider.lean — SELECTOR ROUND r10b — THE 3-ADIC RIDER CORE OF THE THIN LOCK AS A LEAN OBJECT
(Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `r5b_order` and `r6a_selector`, both earlier lane modules;
`r5b_order` brings `spine`, `quiet_tree`, `r1b_runs`).  No placeholders, no new axioms, no kernel-bypass
tactics, no `exponentiation.threshold` option (the default stays in force); the kernel evaluates closed
constants only (the six level-1 cores).

THE OBJECT.  R6A's thin lock `R6A.Thin s m' u` says that for every level i ≥ 1
  s = 1 (the rider m' is added):      3 ^ i ∣ 2 * u * e (i - 1) + m', i.e. 2 * u * e (i - 1) ≡ -m' [MOD 3 ^ i],
  s = 0 (the rider m' is subtracted): 2 * u * e (i - 1) ≡ m' [MOD 3 ^ i]
(the sign convention of the header of r6a_selector.lean; the riders are the four non-pinned ones
`(s, m') ∈ {(0, 1), (0, 7), (1, 5), (0, 5)}` = {+1, +7, -5, +5} and the two pins `(1, 7), (1, 1)` =
{-7, -1}).  Each level is a congruence on u modulo 3 ^ i.  Since e (i - 1) ≡ 1 (mod 3) (`e_mod_three`),
the factor 2 * e (i - 1) is a unit modulo 3 ^ i, so the level has exactly one solution modulo 3 ^ i.
The levels are nested because e (i) ≡ e (i - 1) (mod 3 ^ i) (`e_stab`, the tower stabilisation), so the
solutions cohere and form one 3-adic integer, THE RIDER CORE `riderCore s m' : Nat → Nat` (level n: the
residue modulo 3 ^ n).  It is defined by an explicit lift recursion (the lift digit is a closed formula,
Section 2), not by choice.

THE LEVEL CONGRUENCE (`ThinLevel s m' n u`):  2 * u * e (n - 1) % 3 ^ n = target s m' n, where the
target residue `target s m' n` is (-m') % 3 ^ n for s = 1 and m' % 3 ^ n for s = 0.  Level n of R6A's
`Thin` is exactly this congruence (`level_one_iff`, `level_zero_iff`), and for s ∈ {0, 1}
  Thin s m' u  ↔  ∀ n, u % 3 ^ n = riderCore s m' n            (`thin_iff_all_levels`)
with NO hypothesis on u: the right side says that the 3-adic core is the natural number u.

Contents.
  Section 0 — the target residue and the level congruence: `target`, `ThinLevel`, `target_one`,
  `target_of_ne_one`, `target_lt`, `target_zero`, `thinLevel_zero`, `target_add`, `target_of_add`,
  `target_mod`, `level_one_iff`, `level_zero_iff`.
  Section 1 — arithmetic: `mod_three_cases`, `mod_three_ne_zero`, `mod_split` (a residue modulo
  3 ^ (n + 1) in terms of its two halves), `mul_mod_right`, `unit_dvd` and `unit_congr` (cancellation
  of a factor not divisible by 3), `add_cancel_mod` (cancellation of a common summand), `e_stab` (the
  tower stabilisation), `lt_three_pow`.
  Section 2 — the rider core: `riderCore`, `riderCore_succ`, `riderCore_zero`, `riderCore_lt`,
  `riderCore_coherent`, `lift_step`, `lift_digit`, `riderCore_spec`, `level_iff_core`,
  `thin_unique_mod`, `riderCore_mod`.
  Section 3 — the thin lock is the rider core: `thin_iff_all_levels`, `thin_unique`.
  Section 4 — the two citation lanes in terms of the rider cores: `sixRider_sign`,
  `pinnedRider_sign`, `SixExclusionLane'`, `ParityStaircaseLane'`, `six_exclusion_lane_iff`,
  `parity_staircase_lane_iff`.
  Section 5 — receipts and structure: `riderCore_one`, `riderCore_mod_three`,
  `riderCore_mod_three_receipts` (the six level-1 cores, kernel-evaluated), `target_mod_three`,
  `riderCore_unit`, `riderCore_zero_rider`, `target_add'`, `level_add`, `riderCore_add`,
  `riderCore_smul`, `riderCore_neg`.

Exact arithmetic (`../scripts/r10b_research.py`, `../scripts/r10b_check.py`).  On all u < 3 ^ 12 and all
levels n ≤ 12 the level congruence is equivalent to R6A's level clause (4 782 960 instances), each level
has exactly one solution, the cores cohere, and Thin (through level 12) holds exactly for
u = riderCore s m' 12.  DEPTH RECEIPTS, the largest n such that some natural core j * 4 ^ c
(j < 3 ^ 12, c ∈ {0, 1, 4}, 3 ∤ j) agrees with the rider core modulo 3 ^ n (exact, exhaustive over j):
    rider            c = 0   c = 1   c = 4
    +1  = (0, 1)       12      12      12
    +7  = (0, 7)       12      12      12
    -5  = (1, 5)       12      12      12
    +5  = (0, 5)       13      13      12
    -7  = (1, 7)       14      14      12
    -1  = (1, 1)       12      13      12
  (the deepest agreement: the pin -7 with the cores 187168 and 46792 * 4, through level 14).  No rider
  core is constant on the levels 0..40.

Refuted forms (exact arithmetic, smallest counterexamples):
  * "`Thin s m' u ↔ ∀ n, u % 3 ^ n = riderCore s m' n` without `s = 0 ∨ s = 1`": at (s, m', u) = (2, 1, 2)
    the right side holds (riderCore 2 1 n = riderCore 0 1 n, and 2 is its level-1 value) but `Thin 2 1 2`
    is false (neither branch of the disjunction applies for s = 2).
  * "the rider core is a unit at every level": level 0 gives riderCore s m' 0 = 0; the law `riderCore_unit`
    needs `1 ≤ n`.
  * "`riderCore_unit` without `m' % 3 ≠ 0`": riderCore 0 3 1 = 0 (the rider 3 is 0 modulo 3).
-/

import r5b_order
import r6a_selector

set_option maxHeartbeats 1000000

namespace R10B

/-! ### Section 0 — the target residue of a rider and the level congruence -/

/-- THE TARGET RESIDUE.  `target s m' n` is the residue of the rider `m'` modulo 3 ^ n that the product
2 * u * e (n - 1) has to carry at level n: `m' % 3 ^ n` for the subtracted rider (s = 0) and `(-m') % 3 ^ n`,
written `(3 ^ n - m' % 3 ^ n) % 3 ^ n`, for the added rider (s = 1). -/
def target (s m' n : Nat) : Nat :=
  if s = 1 then (3 ^ n - m' % 3 ^ n) % 3 ^ n else m' % 3 ^ n

/-- THE LEVEL CONGRUENCE.  `ThinLevel s m' n u` is level n of the thin lock: 2 * u * e (n - 1) carries the
target residue of the rider modulo 3 ^ n. -/
def ThinLevel (s m' n u : Nat) : Prop := (2 * u * e (n - 1)) % 3 ^ n = target s m' n

/-- The target of the added rider (s = 1) is the negation of m' modulo 3 ^ n. -/
theorem target_one (m' n : Nat) : target 1 m' n = (3 ^ n - m' % 3 ^ n) % 3 ^ n := by
  unfold target
  rw [if_pos rfl]

/-- The target of the subtracted rider (s = 0) is m' modulo 3 ^ n. -/
theorem target_of_ne_one (s m' n : Nat) (hs : s ≠ 1) : target s m' n = m' % 3 ^ n := by
  unfold target
  rw [if_neg hs]

/-- The target residue is a residue: it is below 3 ^ n. -/
theorem target_lt (s m' n : Nat) : target s m' n < 3 ^ n := by
  unfold target
  split
  · exact Nat.mod_lt _ (three_pow_pos n)
  · exact Nat.mod_lt _ (three_pow_pos n)

/-- Level 0 carries no condition: the target at level 0 is 0. -/
theorem target_zero (s m' : Nat) : target s m' 0 = 0 := by
  unfold target
  split
  · simp
  · simp

/-- Level 0 carries no condition: every u satisfies the level-0 congruence. -/
theorem thinLevel_zero (s m' u : Nat) : ThinLevel s m' 0 u := by
  show (2 * u * e (0 - 1)) % 3 ^ 0 = target s m' 0
  rw [target_zero, Nat.pow_zero, Nat.mod_one]

/-- THE ADDED RIDER, DIVISIBILITY FORM.  For s = 1 the target plus m' is 0 modulo 3 ^ n: the level
congruence `X % 3 ^ n = target 1 m' n` is R6A's `3 ^ n ∣ X + m'` (with `target_of_add`). -/
theorem target_add (m' n : Nat) : (target 1 m' n + m') % 3 ^ n = 0 := by
  rw [target_one, Nat.add_mod, Nat.mod_mod, Nat.mod_add_mod,
    Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt m' (three_pow_pos n))), Nat.mod_self]

/-- THE ADDED RIDER, CONVERSE.  If X + m' is 0 modulo 3 ^ n, then X carries the target residue of the
added rider. -/
theorem target_of_add {X m' n : Nat} (h : (X + m') % 3 ^ n = 0) : X % 3 ^ n = target 1 m' n := by
  have hmd := Nat.mod_add_div m' (3 ^ n)
  have hsplit (Y : Nat) : Y + m' + (3 ^ n - m' % 3 ^ n) = Y + 3 ^ n * (m' / 3 ^ n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  calc X % 3 ^ n = (X + m' + (3 ^ n - m' % 3 ^ n)) % 3 ^ n := by
        rw [hsplit X, Nat.add_mul_mod_self_left]
    _ = ((X + m') % 3 ^ n + (3 ^ n - m' % 3 ^ n) % 3 ^ n) % 3 ^ n := Nat.add_mod _ _ _
    _ = target 1 m' n := by rw [h, Nat.zero_add, Nat.mod_mod, target_one]

/-- THE LEVELS ARE NESTED IN THE TARGET: the level-(n + 1) target of a rider reduces to its level-n
target. -/
theorem target_mod (s m' n : Nat) : target s m' (n + 1) % 3 ^ n = target s m' n := by
  by_cases hs : s = 1
  · subst hs
    have e1 : (target 1 m' (n + 1) + m') % 3 ^ n = 0 := by
      have h := Nat.mod_mod_of_dvd (target 1 m' (n + 1) + m')
        (Nat.pow_dvd_pow 3 (show n ≤ n + 1 by omega))
      rw [target_add m' (n + 1), Nat.zero_mod] at h
      exact h
    have h := add_cancel_mod (3 ^ n) (target 1 m' (n + 1)) (target 1 m' n) m' (three_pow_pos n)
      (by rw [e1, target_add m' n])
    rwa [Nat.mod_eq_of_lt (target_lt 1 m' n)] at h
  · rw [target_of_ne_one s m' (n + 1) hs, target_of_ne_one s m' n hs,
      Nat.mod_mod_of_dvd m' (Nat.pow_dvd_pow 3 (show n ≤ n + 1 by omega))]

/-- Level n for the added rider (s = 1) is R6A's divisibility clause 3 ^ n ∣ 2 * u * e (n - 1) + m'. -/
theorem level_one_iff (m' n u : Nat) :
    ThinLevel 1 m' n u ↔ (2 * u * e (n - 1) + m') % 3 ^ n = 0 := by
  unfold ThinLevel
  constructor
  · intro h
    rw [target_one] at h
    rw [Nat.add_mod, h, Nat.mod_add_mod,
      Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt m' (three_pow_pos n))), Nat.mod_self]
  · exact target_of_add

/-- Level n for the subtracted rider (s = 0) is R6A's congruence clause. -/
theorem level_zero_iff (m' n u : Nat) : ThinLevel 0 m' n u ↔ 2 * u * e (n - 1) % 3 ^ n = m' % 3 ^ n := by
  show (2 * u * e (n - 1)) % 3 ^ n = m' % 3 ^ n ↔ 2 * u * e (n - 1) % 3 ^ n = m' % 3 ^ n
  exact Iff.rfl

/-! ### Section 1 — arithmetic: residues, units, the tower stabilisation -/

/-- Every number is 0, 1 or 2 modulo 3. -/
theorem mod_three_cases (x : Nat) : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega

/-- A number not divisible by 3 is 1 or 2 modulo 3. -/
theorem mod_three_ne_zero (x : Nat) (h : x % 3 ≠ 0) : x % 3 = 1 ∨ x % 3 = 2 := by omega

/-- THE SPLIT OF A RESIDUE.  The residue of x modulo 3 ^ (n + 1) is its low half x % 3 ^ n plus 3 ^ n
times its top trit x / 3 ^ n % 3. -/
theorem mod_split (x n : Nat) : x % 3 ^ (n + 1) = 3 ^ n * (x / 3 ^ n % 3) + x % 3 ^ n := by
  have hr : x % 3 ^ n < 3 ^ n := Nat.mod_lt _ (three_pow_pos n)
  have hq3 : x / 3 ^ n % 3 < 3 := Nat.mod_lt _ (by decide)
  have hpow : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
  have hmul (q a : Nat) : 3 ^ n * (3 * q + a) = 3 ^ (n + 1) * q + 3 ^ n * a := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← hpow]
  have hq : x / 3 ^ n = 3 * (x / 3 ^ n / 3) + x / 3 ^ n % 3 := Nat.div_add_mod _ 3
  have h1 := hmul (x / 3 ^ n / 3) (x / 3 ^ n % 3)
  rw [← hq] at h1
  have hxr : 3 ^ n * (x / 3 ^ n) + x % 3 ^ n = x := Nat.mod_add_div x (3 ^ n)
  have hx : x = 3 ^ (n + 1) * (x / 3 ^ n / 3) + (3 ^ n * (x / 3 ^ n % 3) + x % 3 ^ n) := by omega
  have hlt : 3 ^ n * (x / 3 ^ n % 3) + x % 3 ^ n < 3 ^ (n + 1) := by
    rw [hpow]
    have hle := Nat.mul_le_mul_left (3 ^ n) (Nat.le_of_lt hq3)
    omega
  rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- A product depends on its second factor only modulo 3 ^ n. -/
theorem mul_mod_right (f u n : Nat) : (f * u) % 3 ^ n = (f * (u % 3 ^ n)) % 3 ^ n := by
  rw [Nat.mul_mod f u (3 ^ n), Nat.mul_mod f (u % 3 ^ n) (3 ^ n), Nat.mod_mod]

/-- CANCELLATION OF A UNIT, DIVISIBILITY FORM.  If a is not divisible by 3 and 3 ^ n divides a * b,
then 3 ^ n divides b. -/
theorem unit_dvd : ∀ (n a b : Nat), a % 3 ≠ 0 → 3 ^ n ∣ a * b → 3 ^ n ∣ b := by
  intro n
  induction n with
  | zero =>
      intro a b _ _
      rw [Nat.pow_zero]
      exact Nat.one_dvd b
  | succ n ih =>
      intro a b ha hdvd
      have h3 : (a * b) % 3 = 0 := by
        have h := Nat.mod_mod_of_dvd (a * b) (Nat.pow_dvd_pow 3 (show 1 ≤ n + 1 by omega))
        rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_mod] at h
        exact h.symm
      rw [Nat.mul_mod] at h3
      have hb : b % 3 = 0 := by
        rcases mod_three_cases b with h0 | h0 | h0
        · exact h0
        · rcases mod_three_ne_zero a ha with h1 | h1
          · rw [h1, h0] at h3; exact absurd h3 (by decide)
          · rw [h1, h0] at h3; exact absurd h3 (by decide)
        · rcases mod_three_ne_zero a ha with h1 | h1
          · rw [h1, h0] at h3; exact absurd h3 (by decide)
          · rw [h1, h0] at h3; exact absurd h3 (by decide)
      have hbq : b = 3 * (b / 3) := by
        have h := Nat.div_add_mod b 3
        omega
      have habq : a * b = 3 * (a * (b / 3)) := by rw [hbq]; nring
      have hpn : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ]; nring
      have hdvd2 := hdvd
      rw [hpn, habq] at hdvd2
      have hdvd' : 3 ^ n ∣ a * (b / 3) := Nat.dvd_of_mul_dvd_mul_left (by decide) hdvd2
      have hq := ih a (b / 3) ha hdvd'
      rw [hpn, hbq]
      exact Nat.mul_dvd_mul_left 3 hq

/-- CANCELLATION OF A UNIT, CONGRUENCE FORM.  If a is not divisible by 3 and a * x, a * y are
congruent modulo 3 ^ n, then x and y are congruent modulo 3 ^ n. -/
theorem unit_congr (n a x y : Nat) (ha : a % 3 ≠ 0) (h : (a * x) % 3 ^ n = (a * y) % 3 ^ n) :
    x % 3 ^ n = y % 3 ^ n := by
  rw [mul_mod_right a x n, mul_mod_right a y n] at h
  have key : ∀ x' y' : Nat, x' ≤ y' → x' < 3 ^ n → y' < 3 ^ n →
      (a * x') % 3 ^ n = (a * y') % 3 ^ n → x' = y' := by
    intro x' y' hxy hx' hy' hcongr
    have hle : a * x' ≤ a * y' := Nat.mul_le_mul_left a hxy
    have hsplit : a * y' = a * x' + a * (y' - x') := by
      rw [Nat.mul_sub]; omega
    have hdx : (a * x') % 3 ^ n + 3 ^ n * ((a * x') / 3 ^ n) = a * x' := Nat.mod_add_div _ _
    have hdy : (a * y') % 3 ^ n + 3 ^ n * ((a * y') / 3 ^ n) = a * y' := Nat.mod_add_div _ _
    rw [← hcongr] at hdy
    have hsub : a * y' - a * x' = 3 ^ n * ((a * y') / 3 ^ n) - 3 ^ n * ((a * x') / 3 ^ n) := by omega
    have hd : 3 ^ n ∣ a * (y' - x') := by
      rw [Nat.mul_sub, hsub]
      exact Nat.dvd_sub (Nat.dvd_of_mod_eq_zero (Nat.mul_mod_right _ _))
        (Nat.dvd_of_mod_eq_zero (Nat.mul_mod_right _ _))
    by_contra hne
    have hpos : 0 < y' - x' := by omega
    have hle2 := Nat.le_of_dvd hpos (unit_dvd n a (y' - x') ha hd)
    omega
  rcases Nat.le_total (x % 3 ^ n) (y % 3 ^ n) with hle | hle
  · exact key _ _ hle (Nat.mod_lt _ (three_pow_pos n)) (Nat.mod_lt _ (three_pow_pos n)) h
  · exact (key _ _ hle (Nat.mod_lt _ (three_pow_pos n)) (Nat.mod_lt _ (three_pow_pos n)) h.symm).symm

/-- CANCELLATION OF A COMMON SUMMAND.  If a + r and b + r are congruent modulo m (m > 0), then a and b
are congruent modulo m. -/
theorem add_cancel_mod (m a b r : Nat) (hm : 0 < m) (h : (a + r) % m = (b + r) % m) : a % m = b % m := by
  have hr : r % m ≤ m := Nat.le_of_lt (Nat.mod_lt r hm)
  have hz : (r % m + (m - r % m) % m) % m = 0 := by
    rw [Nat.add_comm, ← Nat.add_mod, Nat.sub_add_cancel hr, Nat.mod_self]
  have h2 : (a + r + (m - r % m)) % m = (b + r + (m - r % m)) % m := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  have h3 : a + r + (m - r % m) = a + (r + (m - r % m)) := by omega
  have h4 : b + r + (m - r % m) = b + (r + (m - r % m)) := by omega
  rw [h3, h4] at h2
  simp only [Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod] at h2
  exact h2

/-- THE TOWER STABILISATION.  For n ≥ 1 the cascade units e n and e (n - 1) are congruent modulo 3 ^ n:
the levels of the thin lock are nested. -/
theorem e_stab (n : Nat) (hn : 1 ≤ n) : e n % 3 ^ n = e (n - 1) % 3 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show e (m + 1) % 3 ^ (m + 1) = e m % 3 ^ (m + 1)
  rw [e_succ m, Nat.mul_mod]
  have h1 : 3 ^ (m + 1) % 3 ^ (m + 1) = 0 := Nat.mod_self _
  have h2 : 3 ^ (2 * m + 1) % 3 ^ (m + 1) = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 (show m + 1 ≤ 2 * m + 1 by omega))
  have h3 : 1 % 3 ^ (m + 1) = 1 := Nat.mod_eq_of_lt (R5B.three_pow_succ_gt_one m)
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, h1, h2, h3, Nat.zero_mul, Nat.zero_mod,
    Nat.add_zero, Nat.mul_one]

/-- Every natural number is below its own power of 3. -/
theorem lt_three_pow (u : Nat) : u < 3 ^ u := by
  induction u with
  | zero => decide
  | succ u ih =>
      rw [Nat.pow_succ]
      have h1 : 1 ≤ 3 ^ u := three_pow_pos u
      omega

/-! ### Section 2 — the rider core -/

/-- THE RIDER CORE (the 3-adic solution of the rider congruence, level by level).  `riderCore s m' n` is
the residue modulo 3 ^ n of the unique 3-adic integer u with 2 * u * Λ ≡ -m' (s = 1) resp. ≡ m' (s = 0),
where Λ is the tower limit of the cascade units e s.  Level 0 is 0; level n + 1 lifts level n by
3 ^ n times a trit t.  With A = 2 * riderCore s m' n * e n (the product of the level-n core with the next
cascade unit) and T = target s m' (n + 1), the trit is t = (2 * (T / 3 ^ n) + A / 3 ^ n) % 3: the unique
trit with 2 * t ≡ (T - A) / 3 ^ n (mod 3), since 2 * 2 ≡ 1 and -2 ≡ 1 (mod 3) (`lift_step`,
`lift_digit`). -/
def riderCore (s m' : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      riderCore s m' n +
        ((2 * (target s m' (n + 1) / 3 ^ n) + 2 * riderCore s m' n * e n / 3 ^ n) % 3) * 3 ^ n

/-- The lift recursion as an equation. -/
theorem riderCore_succ (s m' n : Nat) :
    riderCore s m' (n + 1) = riderCore s m' n +
      ((2 * (target s m' (n + 1) / 3 ^ n) + 2 * riderCore s m' n * e n / 3 ^ n) % 3) * 3 ^ n := rfl

/-- The rider core at level 0 is 0. -/
theorem riderCore_zero (s m' : Nat) : riderCore s m' 0 = 0 := rfl

/-- The level-n core is a residue: riderCore s m' n < 3 ^ n. -/
theorem riderCore_lt (s m' : Nat) : ∀ n, riderCore s m' n < 3 ^ n := by
  intro n
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
      rw [riderCore_succ]
      have hd : (2 * (target s m' (n + 1) / 3 ^ n) + 2 * riderCore s m' n * e n / 3 ^ n) % 3 < 3 :=
        Nat.mod_lt _ (by decide)
      have hpow : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
      rw [hpow]
      have hmul : ((2 * (target s m' (n + 1) / 3 ^ n) + 2 * riderCore s m' n * e n / 3 ^ n) % 3) * 3 ^ n
          ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (Nat.le_of_lt hd)
      omega

/-- THE COHERENCE OF THE RIDER CORE.  The level-(n + 1) core reduces to the level-n core modulo 3 ^ n. -/
theorem riderCore_coherent (s m' n : Nat) : riderCore s m' (n + 1) % 3 ^ n = riderCore s m' n := by
  rw [riderCore_succ, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (riderCore_lt s m' n)]

/-- THE LIFT STEP.  Let A be a product 2 * u * e n and T a target below 3 ^ (n + 1) that agrees with A
modulo 3 ^ n.  If the trit t satisfies (A / 3 ^ n + 2 * t) % 3 = T / 3 ^ n % 3, then A + 2 * t * 3 ^ n
carries T modulo 3 ^ (n + 1). -/
theorem lift_step (n A T t : Nat) (hT : T < 3 ^ (n + 1)) (hA : A % 3 ^ n = T % 3 ^ n)
    (ht : (A / 3 ^ n + 2 * t) % 3 = T / 3 ^ n % 3) :
    (A + 2 * t * 3 ^ n) % 3 ^ (n + 1) = T := by
  rw [mod_split (A + 2 * t * 3 ^ n) n, Nat.add_mul_mod_self_right, hA,
    Nat.add_mul_div_left _ _ (three_pow_pos n), ht, ← mod_split T n, Nat.mod_eq_of_lt hT]

/-- THE LIFT DIGIT.  The trit t = (2 * (T / 3 ^ n) + A / 3 ^ n) % 3 satisfies the congruence of
`lift_step`. -/
theorem lift_digit (A T n : Nat) :
    (A / 3 ^ n + 2 * ((2 * (T / 3 ^ n) + A / 3 ^ n) % 3)) % 3 = T / 3 ^ n % 3 := by
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  omega

/-- THE SPECIFICATION OF THE RIDER CORE.  The level-n core solves the level-n congruence. -/
theorem riderCore_spec (s m' : Nat) : ∀ n, ThinLevel s m' n (riderCore s m' n) := by
  intro n
  induction n with
  | zero => exact thinLevel_zero s m' (riderCore s m' 0)
  | succ n ih =>
      have hT : target s m' (n + 1) < 3 ^ (n + 1) := target_lt s m' (n + 1)
      -- the level-(n + 1) target agrees with the product of the level-n core and e n, modulo 3 ^ n
      have hA : (2 * riderCore s m' n * e n) % 3 ^ n = target s m' (n + 1) % 3 ^ n := by
        rw [target_mod s m' n]
        by_cases hn : 1 ≤ n
        · have ih' := ih
          unfold ThinLevel at ih'
          simp only [Nat.mul_mod, Nat.mod_mod] at ih' ⊢
          rw [e_stab n hn]
          exact ih'
        · have hn0 : n = 0 := by omega
          subst hn0
          exact thinLevel_zero s m' (2 * riderCore s m' 0 * e 0)
      -- the product of the lifted core with e n, modulo 3 ^ (n + 1)
      have hek : ∃ k, e n = 1 + 3 * k := by
        have hdm := Nat.div_add_mod (e n) 3
        have h3 := e_mod_three n
        omega
      obtain ⟨k, hk⟩ := hek
      have hval : 2 * (riderCore s m' n +
            ((2 * (target s m' (n + 1) / 3 ^ n) + 2 * riderCore s m' n * e n / 3 ^ n) % 3) * 3 ^ n) * e n
          = 2 * riderCore s m' n * e n
            + 2 * ((2 * (target s m' (n + 1) / 3 ^ n) + 2 * riderCore s m' n * e n / 3 ^ n) % 3) * 3 ^ n
            + 3 ^ (n + 1) * (2 * ((2 * (target s m' (n + 1) / 3 ^ n) + 2 * riderCore s m' n * e n / 3 ^ n) % 3) * k) := by
        rw [hk, show 3 ^ (n + 1) = 3 ^ n * 3 from Nat.pow_succ 3 n]
        nring
      show (2 * riderCore s m' (n + 1) * e n) % 3 ^ (n + 1) = target s m' (n + 1)
      rw [riderCore_succ, hval, Nat.add_mul_mod_self_left]
      exact lift_step n (2 * riderCore s m' n * e n) (target s m' (n + 1))
        ((2 * (target s m' (n + 1) / 3 ^ n) + 2 * riderCore s m' n * e n / 3 ^ n) % 3) hT hA
        (lift_digit (2 * riderCore s m' n * e n) (target s m' (n + 1)) n)

/-- THE LEVEL CONGRUENCE IS THE RIDER CORE.  A number u solves the level-n congruence exactly when it is
congruent to the level-n core modulo 3 ^ n (no hypothesis on u). -/
theorem level_iff_core (s m' n u : Nat) : ThinLevel s m' n u ↔ u % 3 ^ n = riderCore s m' n := by
  constructor
  · intro h
    have hcore := riderCore_spec s m' n
    unfold ThinLevel at h hcore
    have hu : 2 * e (n - 1) * u = 2 * u * e (n - 1) := by nring
    have hc : 2 * e (n - 1) * riderCore s m' n = 2 * riderCore s m' n * e (n - 1) := by nring
    have hunit : 2 * e (n - 1) % 3 ≠ 0 := by
      rw [Nat.mul_mod, e_mod_three]; decide
    have hcgr : (2 * e (n - 1) * u) % 3 ^ n = (2 * e (n - 1) * riderCore s m' n) % 3 ^ n := by
      rw [hu, hc, h, ← hcore]
    rw [unit_congr n (2 * e (n - 1)) u (riderCore s m' n) hunit hcgr, Nat.mod_eq_of_lt (riderCore_lt s m' n)]
  · intro h
    unfold ThinLevel
    rw [← h]
    exact riderCore_spec s m' n

/-- EXISTENCE AND UNIQUENESS PER LEVEL.  For every level n, every sign s and every rider m' there is
exactly one u below 3 ^ n that solves the level-n congruence: the level-n rider core.  (No hypothesis on
m' is needed: the unit of the level is 2 * e (n - 1), not the rider.) -/
theorem thin_unique_mod (n s m' : Nat) : ∃! u, u < 3 ^ n ∧ ThinLevel s m' n u := by
  refine ⟨riderCore s m' n, riderCore_lt s m' n, riderCore_spec s m' n, ?_⟩
  rintro u ⟨_, hlev⟩
  exact (level_iff_core s m' n u).mp hlev

/-- THE COHERENCE AT EVERY DISTANCE.  The level-(m + n) core reduces to the level-m core modulo 3 ^ m. -/
theorem riderCore_mod (s m' m : Nat) : ∀ n, riderCore s m' (m + n) % 3 ^ m = riderCore s m' m := by
  intro n
  induction n with
  | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt (riderCore_lt s m' m)]
  | succ n ih =>
      have h1 : riderCore s m' (m + (n + 1)) % 3 ^ (m + n) = riderCore s m' (m + n) := by
        rw [show m + (n + 1) = (m + n) + 1 by omega]
        exact riderCore_coherent s m' (m + n)
      have h2 : riderCore s m' (m + (n + 1)) % 3 ^ (m + n) % 3 ^ m = riderCore s m' (m + n) % 3 ^ m := by
        rw [h1]; exact ih
      have h3 := Nat.mod_mod_of_dvd (riderCore s m' (m + (n + 1)))
        (Nat.pow_dvd_pow 3 (show m ≤ m + n by omega))
      omega

/-! ### Section 3 — the thin lock is the rider core -/

/-- THE THIN LOCK IS THE RIDER CORE.  For a sign s ∈ {0, 1}, R6A's thin lock holds for u exactly when u is
congruent to the rider core at every level.  No hypothesis on u is needed: the right side says that the
3-adic rider core is the natural number u. -/
theorem thin_iff_all_levels (s m' u : Nat) (hs : s = 0 ∨ s = 1) :
    R6A.Thin s m' u ↔ ∀ n, u % 3 ^ n = riderCore s m' n := by
  constructor
  · intro hthin n
    by_cases hn : n = 0
    · subst hn
      rw [riderCore_zero, Nat.pow_zero, Nat.mod_one]
    · have hlev : ThinLevel s m' n u := by
        rcases hthin n (by omega) with ⟨h1, hdvd⟩ | ⟨h0, hcongr⟩
        · rw [h1]; exact (level_one_iff m' n u).mpr (Nat.mod_eq_zero_of_dvd hdvd)
        · rw [h0]; exact (level_zero_iff m' n u).mpr hcongr
      exact (level_iff_core s m' n u).mp hlev
  · intro h i hi
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have hlev : ThinLevel s m' (n + 1) u := (level_iff_core s m' (n + 1) u).mpr (h (n + 1))
    rcases hs with h0 | h1
    · refine Or.inr ⟨h0, ?_⟩
      rw [h0] at hlev
      exact (level_zero_iff m' (n + 1) u).mp hlev
    · refine Or.inl ⟨h1, ?_⟩
      rw [h1] at hlev
      exact Nat.dvd_of_mod_eq_zero ((level_one_iff m' (n + 1) u).mp hlev)

/-- THE THIN CORE IS UNIQUE.  Two natural numbers satisfying the thin lock for the same rider coincide. -/
theorem thin_unique (s m' u v : Nat) (hu : R6A.Thin s m' u) (hv : R6A.Thin s m' v) : u = v := by
  have hs : s = 0 ∨ s = 1 := by
    rcases Nat.lt_or_ge s 2 with h | h
    · omega
    · rcases hu 1 (by omega) with ⟨h1, _⟩ | ⟨h0, _⟩ <;> omega
  have h1 := (thin_iff_all_levels s m' u hs).mp hu (u + v)
  have h2 := (thin_iff_all_levels s m' v hs).mp hv (u + v)
  have hpu : u < 3 ^ (u + v) := by
    have h := lt_three_pow u
    have hle := Nat.pow_le_pow_left (show 1 ≤ 3 by decide) (show u ≤ u + v by omega)
    omega
  have hpv : v < 3 ^ (u + v) := by
    have h := lt_three_pow v
    have hle := Nat.pow_le_pow_left (show 1 ≤ 3 by decide) (show v ≤ u + v by omega)
    omega
  rw [Nat.mod_eq_of_lt hpu] at h1
  rw [Nat.mod_eq_of_lt hpv] at h2
  exact h1.trans h2.symm

/-! ### Section 4 — the two citation lanes in terms of the rider cores -/

/-- Every non-pinned rider has a sign in {0, 1}. -/
theorem sixRider_sign (s m' : Nat) (h : R6A.SixRider s m') : s = 0 ∨ s = 1 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl h

/-- Every pinned rider has a sign in {0, 1}. -/
theorem pinnedRider_sign (s m' : Nat) (h : R6A.PinnedRider s m') : s = 0 ∨ s = 1 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inr h
  · exact Or.inr h

/-- THE SIX-EXCLUSION LANE IN TERMS OF THE RIDER CORES.  If a covered representation `(c, k, j)` of `m`
has a natural core `j * 4 ^ c` that agrees with the rider core of one of the four non-pinned riders at
every level, then `m` is not a shadow.  Equivalent to `R6A.SixExclusionLane` (`six_exclusion_lane_iff`). -/
def SixExclusionLane' : Prop :=
  ∀ m c k j : Nat, R6A.CoveredAnchor m c k j → ∀ s m' : Nat, R6A.SixRider s m' →
    (∀ n, (j * 4 ^ c) % 3 ^ n = riderCore s m' n) → ¬ R4D.Shadow m

/-- THE PARITY-STAIRCASE LANE IN TERMS OF THE RIDER CORES.  If a covered representation `(c, k, j)` of `m`
has a natural core `j * 4 ^ c` that agrees with the rider core of one of the two pinned riders at every
level, then `m` is not a shadow.  Equivalent to `R6A.ParityStaircaseLane`
(`parity_staircase_lane_iff`). -/
def ParityStaircaseLane' : Prop :=
  ∀ m c k j : Nat, R6A.CoveredAnchor m c k j → ∀ s m' : Nat, R6A.PinnedRider s m' →
    (∀ n, (j * 4 ^ c) % 3 ^ n = riderCore s m' n) → ¬ R4D.Shadow m

/-- THE RESTATEMENT IS FAITHFUL (six exclusion): the rider-core form of the lane is equivalent to the
thin-lock form of r6a_selector.lean. -/
theorem six_exclusion_lane_iff : SixExclusionLane' ↔ R6A.SixExclusionLane := by
  constructor
  · intro H m c k j hcov s m' hr hthin
    exact H m c k j hcov s m' hr
      ((thin_iff_all_levels s m' (j * 4 ^ c) (sixRider_sign s m' hr)).mp hthin)
  · intro H m c k j hcov s m' hr hagrees
    exact H m c k j hcov s m' hr
      ((thin_iff_all_levels s m' (j * 4 ^ c) (sixRider_sign s m' hr)).mpr hagrees)

/-- THE RESTATEMENT IS FAITHFUL (parity staircase): the rider-core form of the lane is equivalent to the
thin-lock form of r6a_selector.lean. -/
theorem parity_staircase_lane_iff : ParityStaircaseLane' ↔ R6A.ParityStaircaseLane := by
  constructor
  · intro H m c k j hcov s m' hr hthin
    exact H m c k j hcov s m' hr
      ((thin_iff_all_levels s m' (j * 4 ^ c) (pinnedRider_sign s m' hr)).mp hthin)
  · intro H m c k j hcov s m' hr hagrees
    exact H m c k j hcov s m' hr
      ((thin_iff_all_levels s m' (j * 4 ^ c) (pinnedRider_sign s m' hr)).mpr hagrees)

/-! ### Section 5 — receipts and the structure of the rider core -/

/-- The level-1 core is twice the level-1 target, modulo 3 (e 0 = 1). -/
theorem riderCore_one (s m' : Nat) : riderCore s m' 1 = 2 * target s m' 1 % 3 := by
  have h := riderCore_succ s m' 0
  rw [riderCore_zero] at h
  simp only [Nat.pow_zero, Nat.div_one, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_one,
    Nat.zero_add] at h
  exact h

/-- THE LOWEST TRIT OF THE RIDER CORE.  For n ≥ 1 the core at level n is congruent to the level-1 core
modulo 3. -/
theorem riderCore_mod_three (s m' n : Nat) (hn : 1 ≤ n) : riderCore s m' n % 3 = riderCore s m' 1 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = 1 + n' := ⟨n - 1, by omega⟩
  exact riderCore_mod s m' 1 n'

/-- THE SIX LEVEL-1 CORES (kernel-evaluated): +1 ↦ 2, +7 ↦ 2, -5 ↦ 2, +5 ↦ 1, -7 ↦ 1, -1 ↦ 1. -/
theorem riderCore_mod_three_receipts :
    riderCore 0 1 1 = 2 ∧ riderCore 0 7 1 = 2 ∧ riderCore 1 5 1 = 2 ∧
    riderCore 0 5 1 = 1 ∧ riderCore 1 7 1 = 1 ∧ riderCore 1 1 1 = 1 := by decide

/-- The level-1 target of a rider that is not divisible by 3 is a unit modulo 3. -/
theorem target_mod_three (s m' : Nat) (hm : m' % 3 ≠ 0) : target s m' 1 % 3 ≠ 0 := by
  by_cases hs : s = 1
  · subst hs
    rw [target_one, Nat.pow_one]
    omega
  · rw [target_of_ne_one s m' 1 hs, Nat.pow_one]
    omega

/-- THE RIDER CORE IS A UNIT.  If the rider m' is not divisible by 3, the rider core is not divisible by 3
at every level n ≥ 1. -/
theorem riderCore_unit (s m' n : Nat) (hn : 1 ≤ n) (hm : m' % 3 ≠ 0) : riderCore s m' n % 3 ≠ 0 := by
  rw [riderCore_mod_three s m' n hn, riderCore_one, Nat.mul_mod]
  have ht : target s m' 1 % 3 = 1 ∨ target s m' 1 % 3 = 2 := by
    have h := target_mod_three s m' hm
    have hlt : target s m' 1 % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  omega

/-- THE ZERO RIDER.  The core of the rider 0 is 0 at every level. -/
theorem riderCore_zero_rider (s n : Nat) : riderCore s 0 n = 0 := by
  have hlev := riderCore_spec s 0 n
  unfold ThinLevel at hlev
  have hz : target s 0 n = 0 := by
    by_cases hs : s = 1
    · subst hs
      rw [target_one, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
    · rw [target_of_ne_one s 0 n hs, Nat.zero_mod]
  rw [hz] at hlev
  have hdvd : 3 ^ n ∣ 2 * riderCore s 0 n * e (n - 1) := Nat.dvd_of_mod_eq_zero hlev
  have hdvd' : 3 ^ n ∣ riderCore s 0 n :=
    unit_dvd n (2 * e (n - 1)) (riderCore s 0 n) (by rw [Nat.mul_mod, e_mod_three]; decide) hdvd
  rcases Nat.eq_zero_or_pos (riderCore s 0 n) with h | h
  · exact h
  · exact absurd (Nat.le_of_dvd h hdvd') (by have hlt := riderCore_lt s 0 n; omega)

/-- THE TARGET IS ADDITIVE.  The sum of the targets of m₁ and m₂ is the target of m₁ + m₂ modulo 3 ^ n. -/
theorem target_add' (s m₁ m₂ n : Nat) :
    (target s m₁ n + target s m₂ n) % 3 ^ n = target s (m₁ + m₂) n := by
  by_cases hs : s = 1
  · subst hs
    have hval : target 1 m₁ n + target 1 m₂ n + (m₁ + m₂)
        = (target 1 m₁ n + m₁) + (target 1 m₂ n + m₂) := by omega
    have key : (target 1 m₁ n + target 1 m₂ n + (m₁ + m₂)) % 3 ^ n = 0 := by
      rw [hval, Nat.add_mod, target_add m₁ n, target_add m₂ n, Nat.zero_add, Nat.zero_mod]
    have h := add_cancel_mod (3 ^ n) (target 1 m₁ n + target 1 m₂ n) (target 1 (m₁ + m₂) n) (m₁ + m₂)
      (three_pow_pos n) (by rw [key, target_add (m₁ + m₂) n])
    rwa [Nat.mod_eq_of_lt (target_lt 1 (m₁ + m₂) n)] at h
  · rw [target_of_ne_one s m₁ n hs, target_of_ne_one s m₂ n hs, target_of_ne_one s (m₁ + m₂) n hs,
      ← Nat.add_mod]

/-- The sum of two level products, modulo 3 ^ n. -/
theorem level_add (s m₁ m₂ u v n : Nat) :
    (2 * (u + v) * e (n - 1)) % 3 ^ n
      = ((2 * u * e (n - 1)) % 3 ^ n + (2 * v * e (n - 1)) % 3 ^ n) % 3 ^ n := by
    have hval : 2 * (u + v) * e (n - 1) = 2 * u * e (n - 1) + 2 * v * e (n - 1) := by nring
    rw [hval, Nat.add_mod]

/-- THE RIDER CORE IS ADDITIVE IN THE RIDER.  The sum of the level-n cores of m₁ and m₂ is the level-n
core of m₁ + m₂, modulo 3 ^ n (for either sign). -/
theorem riderCore_add (s m₁ m₂ n : Nat) :
    (riderCore s m₁ n + riderCore s m₂ n) % 3 ^ n = riderCore s (m₁ + m₂) n := by
  have h₁ := riderCore_spec s m₁ n
  have h₂ := riderCore_spec s m₂ n
  unfold ThinLevel at h₁ h₂
  have hsum : (2 * (riderCore s m₁ n + riderCore s m₂ n) * e (n - 1)) % 3 ^ n = target s (m₁ + m₂) n := by
    rw [level_add, h₁, h₂, target_add']
  exact (level_iff_core s (m₁ + m₂) n (riderCore s m₁ n + riderCore s m₂ n)).mpr hsum

/-- THE RIDER CORE IS HOMOGENEOUS IN THE RIDER.  k times the level-n core of m' is the level-n core of
k * m', modulo 3 ^ n. -/
theorem riderCore_smul (s m' n : Nat) : ∀ k : Nat, (k * riderCore s m' n) % 3 ^ n = riderCore s (k * m') n := by
  intro k
  induction k with
  | zero => rw [Nat.zero_mul, riderCore_zero_rider, Nat.zero_mod]
  | succ k ih =>
      have hval : (k + 1) * riderCore s m' n = k * riderCore s m' n + riderCore s m' n := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hval, Nat.add_mul, Nat.one_mul, Nat.add_mod, ih, ← Nat.add_mod, riderCore_add]

/-- THE SIGN FLIP.  The cores of the riders +m' and -m' add up to 0 modulo 3 ^ n. -/
theorem riderCore_neg (m' n : Nat) : (riderCore 0 m' n + riderCore 1 m' n) % 3 ^ n = 0 := by
  have h₀ := riderCore_spec 0 m' n
  have h₁ := riderCore_spec 1 m' n
  unfold ThinLevel at h₀ h₁
  have hsum : (2 * (riderCore 0 m' n + riderCore 1 m' n) * e (n - 1)) % 3 ^ n = 0 := by
    rw [level_add, h₀, h₁, target_of_ne_one 0 m' n (by decide), Nat.add_comm,
      ← Nat.mod_eq_of_lt (target_lt 1 m' n), ← Nat.add_mod, target_add]
  have hdvd : 3 ^ n ∣ 2 * (riderCore 0 m' n + riderCore 1 m' n) * e (n - 1) :=
    Nat.dvd_of_mod_eq_zero hsum
  have hdvd' : 3 ^ n ∣ riderCore 0 m' n + riderCore 1 m' n :=
    unit_dvd n (2 * e (n - 1)) (riderCore 0 m' n + riderCore 1 m' n)
      (by rw [Nat.mul_mod, e_mod_three]; decide) hdvd
  exact Nat.mod_eq_zero_of_dvd hdvd'

/-! ### Audit: axioms of the main theorems of this file -/

#print axioms target_one
#print axioms target_of_ne_one
#print axioms target_lt
#print axioms target_zero
#print axioms thinLevel_zero
#print axioms target_add
#print axioms target_of_add
#print axioms target_mod
#print axioms level_one_iff
#print axioms level_zero_iff
#print axioms mod_three_cases
#print axioms mod_three_ne_zero
#print axioms mod_split
#print axioms mul_mod_right
#print axioms unit_dvd
#print axioms unit_congr
#print axioms add_cancel_mod
#print axioms e_stab
#print axioms lt_three_pow
#print axioms riderCore_succ
#print axioms riderCore_zero
#print axioms riderCore_lt
#print axioms riderCore_coherent
#print axioms lift_step
#print axioms lift_digit
#print axioms riderCore_spec
#print axioms level_iff_core
#print axioms thin_unique_mod
#print axioms riderCore_mod
#print axioms thin_iff_all_levels
#print axioms thin_unique
#print axioms sixRider_sign
#print axioms pinnedRider_sign
#print axioms six_exclusion_lane_iff
#print axioms parity_staircase_lane_iff
#print axioms riderCore_one
#print axioms riderCore_mod_three
#print axioms riderCore_mod_three_receipts
#print axioms target_mod_three
#print axioms riderCore_unit
#print axioms riderCore_zero_rider
#print axioms target_add'
#print axioms level_add
#print axioms riderCore_add
#print axioms riderCore_smul
#print axioms riderCore_neg

end R10B
