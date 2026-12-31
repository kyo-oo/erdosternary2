/-
r9c_separation.lean — SELECTOR ROUND r9c — THE SEPARATION ATTACK AND THE PERFECT BINARY TREE OF THE
MONOLITH IN CORE LEAN (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `r1d_statement`, `r4c2_modpow`, `r4d_element`, `r7a_generator`,
all of them earlier lane modules).  No placeholders, no new axioms, no kernel-bypass tactics and no
`exponentiation.threshold` option: the default (256) stays in force throughout the file.  The kernel
never forms a power 4 ^ K; the tables are evaluated through the modular tools of `r4c2_modpow.lean`
(`R4C2.quietMod`, binary modular exponentiation) and by `decide` on closed list constants only.

This file ports `GSTShadowSeparationAttack.lean`, `GSTShadowPerfectTree.lean` and the receipt
`GSTShadowGapReceipt.THE_REMAINING_CONTENT` of the monolith (which imports Mathlib) to the lane.  The
definitions of the monolith are copied verbatim on natural numbers; its `digit3 x p` is the lane's
`d p x = x / 3 ^ p % 3` (argument order swapped).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.

Part 0 — the quotient word:
  * `cleanQuot m := (4 ^ m - 1) / 3`, `pow4_eq_succ_three_mul_cleanQuot`,
    `digit3_pow4_succ` (row q + 1 of 4 ^ m is row q of the quotient word), `digit3_pow4_zero`,
    `geomSum`, `pow4_eq_succ_three_mul_geomSum`, `cleanQuot_eq_geomSum`.
Part 1 — the clean-word reduction:
  * `EternallyShadowed` (the monolith's definition), `eternally_shadowed_iff_no_digit_two`,
    `Quiet x := ∀ p, d p x ≤ 1`, `eternally_shadowed_iff_clean_quotient`,
    `shadow_iff_quiet_clean_quotient` (the lane's `R4D.Shadow` form),
    `separation_iff_clean_word_equation`, `crown_of_clean_word_equation`,
    `comparator_iff_even_digit_two`, `THE_REMAINING_CONTENT`, `RemainingContent`,
    `remaining_content_iff_gate`, `gate_iff_clean_word_equation`.
Part 2 — the window laws:
  * `mod_pow_split`, `digit3_lt_three`, `clean_window_bottom_half`, `dirty_digit_top_escape`,
    `eternally_shadowed_iff_bottom_half`, `separated_of_dirty_digit`,
    `separated_of_leading_digit_two`.

Every statement was checked with exact integer arithmetic (`../scripts/r9c_check.py`).
-/

import r1d_statement
import r4c2_modpow
import r4d_element
import r7a_generator

-- The receipts evaluate the modular test on residue classes (the recursion depth and the heartbeat
-- budget of the elaborator are raised for them; the kernel has no such limits).  No
-- `exponentiation.threshold` is set anywhere in this file.
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace R9C

/-! ### Part 0 — the quotient word -/

/-- The quotient word of an exponent: `z = (4^m − 1)/3` (the monolith's `cleanQuot`). -/
def cleanQuot (m : Nat) : Nat := (4 ^ m - 1) / 3

/-- Every power of four splits as one plus three times its quotient word:
`4 ^ m = 3 * cleanQuot m + 1`. -/
theorem pow4_eq_succ_three_mul_cleanQuot (m : Nat) : 4 ^ m = 3 * cleanQuot m + 1 := by
  have h1 : 4 ^ m % 3 = 1 := pow4_mod_three m
  have hdm : 3 * (4 ^ m / 3) + 4 ^ m % 3 = 4 ^ m := Nat.div_add_mod (4 ^ m) 3
  rw [h1] at hdm
  unfold cleanQuot
  omega

/-- Row `q + 1` of `4 ^ m` is row `q` of the quotient word (the monolith's `digit3_pow4_succ`). -/
theorem digit3_pow4_succ (m q : Nat) : d (q + 1) (4 ^ m) = d q (cleanQuot m) := by
  rw [pow4_eq_succ_three_mul_cleanQuot m]
  exact R7A.digit_shift_up (cleanQuot m) 1 q (by decide)

/-- Row zero of every power of four is one (the monolith's `digit3_pow4_zero`). -/
theorem digit3_pow4_zero (m : Nat) : d 0 (4 ^ m) = 1 := digit_zero_pow4 m

/-- The quotient word as a geometric sum: `1 + 4 + ⋯ + 4^{m−1}` — in binary the alternating word
`1010…101` with `m` ones (the monolith's `geomSum`). -/
def geomSum : Nat → Nat
  | 0 => 0
  | m + 1 => geomSum m + 4 ^ m

/-- The power of four splits as one plus three times the geometric sum. -/
theorem pow4_eq_succ_three_mul_geomSum (m : Nat) : 4 ^ m = 3 * geomSum m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hstep : geomSum (m + 1) = geomSum m + 4 ^ m := rfl
      have hpow : 4 ^ (m + 1) = 4 ^ m * 4 := Nat.pow_succ 4 m
      rw [hstep, hpow]
      omega

/-- The quotient word is the geometric sum (the monolith's `cleanQuot_eq_geomSum`). -/
theorem cleanQuot_eq_geomSum (m : Nat) : cleanQuot m = geomSum m := by
  have h1 := pow4_eq_succ_three_mul_cleanQuot m
  have h2 := pow4_eq_succ_three_mul_geomSum m
  omega

/-! ### Part 1 — the clean-word reduction -/

/-- An exponent is **eternally shadowed** when its window is clean at every scale — no ternary digit
two anywhere in `4 ^ m` (the monolith's `GSTShadowGapReceipt.EternallyShadowed`, verbatim). -/
def EternallyShadowed (m : Nat) : Prop :=
  ∀ L p : Nat, p < L + 1 → d p (4 ^ m) ≠ 2

/-- All ternary digits of x lie in {0, 1}. -/
def Quiet (x : Nat) : Prop := ∀ p : Nat, d p x ≤ 1

/-- A number is quiet exactly when none of its digits is two. -/
theorem quiet_iff_not_two (x : Nat) : Quiet x ↔ (∀ p : Nat, d p x ≠ 2) := by
  constructor
  · intro h p hp
    have hle := h p
    omega
  · intro h p
    have hlt := digit_lt p x
    have hne := h p
    omega

/-- An exponent is eternally shadowed exactly when no digit of its power is two (the monolith's
`eternally_shadowed_iff_no_digit_two`). -/
theorem eternally_shadowed_iff_no_digit_two (m : Nat) :
    EternallyShadowed m ↔ (∀ p : Nat, d p (4 ^ m) ≠ 2) := by
  constructor
  · intro h p
    have h' : ∀ L p : Nat, p < L + 1 → d p (4 ^ m) ≠ 2 := h
    exact h' p p (by omega)
  · intro h
    show ∀ L p : Nat, p < L + 1 → d p (4 ^ m) ≠ 2
    intro L p _
    exact h p

/-- **THE CLEAN-WORD REDUCTION.**  An exponent is eternally shadowed exactly when its quotient word
`z = (4^m − 1)/3` is a clean word: no ternary digit equals two (the monolith's
`eternally_shadowed_iff_clean_quotient`). -/
theorem eternally_shadowed_iff_clean_quotient (m : Nat) :
    EternallyShadowed m ↔ (∀ q : Nat, d q (cleanQuot m) ≠ 2) := by
  rw [eternally_shadowed_iff_no_digit_two]
  constructor
  · intro h q
    have hq := h (q + 1)
    rw [digit3_pow4_succ] at hq
    exact hq
  · intro h p
    cases p with
    | zero => rw [digit3_pow4_zero]; decide
    | succ q =>
        have hq := h q
        rw [← digit3_pow4_succ] at hq
        exact hq

/-- THE SHADOW FORM OF THE CLEAN-WORD REDUCTION.  In the vocabulary of the lane: `m` is a shadow
(`R4D.Shadow m`: no ternary digit of `4 ^ m` is two) exactly when its quotient word is quiet. -/
theorem shadow_iff_quiet_clean_quotient (m : Nat) : R4D.Shadow m ↔ Quiet (cleanQuot m) :=
  (eternally_shadowed_iff_no_digit_two m).symm.trans
    ((eternally_shadowed_iff_clean_quotient m).trans (quiet_iff_not_two (cleanQuot m)).symm)

/-- **THE SEPARATION, CANONICALIZED.**  No exponent `m ≥ 5` is eternally shadowed exactly when every
exponent `m ≥ 5` owns a dirty row in its quotient word (the monolith's
`separation_iff_clean_word_equation`). -/
theorem separation_iff_clean_word_equation :
    (∀ m : Nat, 5 ≤ m → ¬ EternallyShadowed m) ↔
    (∀ m : Nat, 5 ≤ m → ∃ q : Nat, d q (cleanQuot m) = 2) := by
  constructor
  · intro h m hm
    apply Classical.byContradiction
    intro hc
    apply h m hm
    apply (eternally_shadowed_iff_clean_quotient m).mpr
    intro q hq
    exact hc ⟨q, hq⟩
  · intro h m hm hsh
    obtain ⟨q, hq⟩ := h m hm
    exact (eternally_shadowed_iff_clean_quotient m).mp hsh q hq

/-- The bare even digit-two statement implies the comparator statement: the odd rows `n ≥ 9` are loud
(`R1D.odd_loud`) and the even rows are the powers of four. -/
theorem comparator_of_even_digit_two (h : ∀ m : Nat, 5 ≤ m → ∃ p : Nat, d p (4 ^ m) = 2) :
    ∀ n : Nat, 9 ≤ n → R1D.noTernaryTwo (2 ^ n) = false := by
  intro n hn
  by_cases hodd : n % 2 = 1
  · exact R1D.odd_loud n hodd
  · have heven : n % 2 = 0 := by omega
    have hk : 5 ≤ n / 2 := by omega
    have hfalse := (R1D.noTernaryTwo_false_iff (4 ^ (n / 2))).mpr (h (n / 2) hk)
    rw [R1D.two_pow_even n heven]
    exact hfalse

/-- The comparator statement implies the bare even digit-two statement: `2 ^ (2 * m) = 4 ^ m`. -/
theorem even_digit_two_of_comparator (h : ∀ n : Nat, 9 ≤ n → R1D.noTernaryTwo (2 ^ n) = false) :
    ∀ m : Nat, 5 ≤ m → ∃ p : Nat, d p (4 ^ m) = 2 := by
  intro m hm
  have hn := h (2 * m) (by omega)
  rw [R1D.two_pow_two_mul m] at hn
  exact (R1D.noTernaryTwo_false_iff (4 ^ m)).mp hn

/-- **THE EQUIVALENCE** of the monolith: the comparator statement and the bare even digit-two
statement are one object. -/
theorem comparator_iff_even_digit_two :
    (∀ n : Nat, 9 ≤ n → R1D.noTernaryTwo (2 ^ n) = false) ↔
    (∀ m : Nat, 5 ≤ m → ∃ p : Nat, d p (4 ^ m) = 2) :=
  ⟨even_digit_two_of_comparator, comparator_of_even_digit_two⟩

/-- **THE REMAINING CONTENT** (the monolith's `GSTShadowGapReceipt.THE_REMAINING_CONTENT`): the
comparator statement is equivalent to the statement that no exponent `m ≥ 5` is eternally shadowed. -/
theorem THE_REMAINING_CONTENT :
    (∀ n : Nat, 9 ≤ n → R1D.noTernaryTwo (2 ^ n) = false) ↔
    (∀ m : Nat, 5 ≤ m → ¬ EternallyShadowed m) := by
  rw [comparator_iff_even_digit_two]
  constructor
  · intro h m hm hshadow
    obtain ⟨p, hp⟩ := h m hm
    exact (eternally_shadowed_iff_no_digit_two m).mp hshadow p hp
  · intro h m hm
    apply Classical.byContradiction
    intro hc
    exact h m hm ((eternally_shadowed_iff_no_digit_two m).mpr (fun p hp => hc ⟨p, hp⟩))

/-- The remaining content as a proposition. -/
def RemainingContent : Prop := ∀ m : Nat, 5 ≤ m → ¬ EternallyShadowed m

/-- THE REMAINING CONTENT IS THE GATE.  No exponent `m ≥ 5` is eternally shadowed exactly when no
exponent `K ≥ 5` is quiet (`R1D.Gate`). -/
theorem remaining_content_iff_gate : RemainingContent ↔ R1D.Gate := by
  constructor
  · intro h K hK hq
    exact h K hK ((eternally_shadowed_iff_no_digit_two K).mpr hq)
  · intro h m hm hsh
    exact h m hm ((eternally_shadowed_iff_no_digit_two m).mp hsh)

/-- THE GATE IN CLEAN-WORD FORM.  The gate holds exactly when every exponent `m ≥ 5` owns a dirty row
in its quotient word. -/
theorem gate_iff_clean_word_equation :
    R1D.Gate ↔ (∀ m : Nat, 5 ≤ m → ∃ q : Nat, d q (cleanQuot m) = 2) :=
  remaining_content_iff_gate.symm.trans separation_iff_clean_word_equation

/-- The clean-word equation, wired into the crown: solving it for all `m ≥ 5` delivers the
comparator's unconditional stamp (the monolith's `crown_of_clean_word_equation`). -/
theorem crown_of_clean_word_equation
    (h : ∀ m : Nat, 5 ≤ m → ∃ q : Nat, d q (cleanQuot m) = 2) :
    ∀ n : Nat, 9 ≤ n → R1D.noTernaryTwo (2 ^ n) = false :=
  THE_REMAINING_CONTENT.mpr (separation_iff_clean_word_equation.mpr h)

/-! ### Part 2 — the window laws -/

/-- The successor law of the powers of three. -/
theorem three_pow_succ_mul (k : Nat) : 3 ^ (k + 1) = 3 * 3 ^ k :=
  (Nat.pow_succ 3 k).trans (Nat.mul_comm _ _)

/-- Every power of three is odd. -/
theorem three_pow_odd (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hpow := three_pow_succ_mul k
      have hmod : (3 * 3 ^ k) % 2 = (3 % 2 * (3 ^ k % 2)) % 2 := Nat.mul_mod 3 (3 ^ k) 2
      omega

/-- Half of a power of three is exact: `2 * ((3^k − 1)/2) = 3^k − 1`. -/
theorem three_pow_half (k : Nat) : 2 * ((3 ^ k - 1) / 2) = 3 ^ k - 1 := by
  have hodd : 3 ^ k % 2 = 1 := three_pow_odd k
  omega

/-- **THE WINDOW SPLIT** (the monolith's `mod_pow_split`): the window at scale `k + 1` is the window
at scale `k` plus `3 ^ k` times row `k`. -/
theorem mod_pow_split (n k : Nat) : n % 3 ^ (k + 1) = n % 3 ^ k + 3 ^ k * d k n := by
  have h1 : (n / 3 ^ k) / 3 = n / 3 ^ (k + 1) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← three_pow_succ_mul]
  have h2 : n / 3 ^ k = 3 * (n / 3 ^ (k + 1)) + (n / 3 ^ k) % 3 := by
    have hdm := Nat.div_add_mod (n / 3 ^ k) 3
    rw [h1] at hdm
    exact hdm.symm
  have h3 : 3 ^ k * (n / 3 ^ k) + n % 3 ^ k = n := Nat.div_add_mod n (3 ^ k)
  have h4 : 3 ^ (k + 1) * (n / 3 ^ (k + 1)) + n % 3 ^ (k + 1) = n :=
    Nat.div_add_mod n (3 ^ (k + 1))
  have hsplit2 : 3 ^ k * (n / 3 ^ k)
      = 3 ^ k * (3 * (n / 3 ^ (k + 1))) + 3 ^ k * ((n / 3 ^ k) % 3) := by
    have hc : 3 ^ k * (n / 3 ^ k) = 3 ^ k * (3 * (n / 3 ^ (k + 1)) + (n / 3 ^ k) % 3) :=
      congrArg (fun x : Nat => 3 ^ k * x) h2
    rw [Nat.mul_add] at hc
    exact hc
  have hassoc : 3 ^ k * (3 * (n / 3 ^ (k + 1))) = 3 ^ (k + 1) * (n / 3 ^ (k + 1)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ k) 3, ← three_pow_succ_mul]
  rw [hsplit2, hassoc] at h3
  have hd : d k n = (n / 3 ^ k) % 3 := rfl
  rw [hd]
  omega

/-- Every digit is below three (the monolith's `digit3_lt_three`). -/
theorem digit3_lt_three (n p : Nat) : d p n < 3 := digit_lt p n

/-- A clean window lies in the bottom half: if all rows below `k` avoid the digit two, the window
value is at most `(3^k − 1)/2` (the monolith's `clean_window_bottom_half`). -/
theorem clean_window_bottom_half (n k : Nat)
    (hclean : ∀ p : Nat, p < k → d p n ≠ 2) :
    n % 3 ^ k ≤ (3 ^ k - 1) / 2 := by
  induction k with
  | zero =>
      rw [Nat.pow_zero]
      omega
  | succ k ih =>
      have ih' : n % 3 ^ k ≤ (3 ^ k - 1) / 2 := ih (fun p hp => hclean p (by omega))
      have hd : d k n ≤ 1 := by
        have hne := hclean k (by omega)
        have hlt := digit_lt k n
        omega
      have hsplit := mod_pow_split n k
      have hC := three_pow_half k
      have hD := three_pow_half (k + 1)
      have hE := three_pow_succ_mul k
      rcases Nat.lt_or_ge (d k n) 1 with hlt1 | hge1
      · have hd0 : d k n = 0 := by omega
        have hz : 3 ^ k * d k n = 0 := by
          calc 3 ^ k * d k n = 3 ^ k * 0 := by rw [hd0]
            _ = 0 := Nat.mul_zero _
        omega
      · have hd1 : d k n = 1 := by omega
        have ho : 3 ^ k * d k n = 3 ^ k := by
          calc 3 ^ k * d k n = 3 ^ k * 1 := by rw [hd1]
            _ = 3 ^ k := Nat.mul_one _
        omega

/-- A dirty row forces its window to escape the bottom half (the monolith's
`dirty_digit_top_escape`). -/
theorem dirty_digit_top_escape (n p : Nat) (hdirty : d p n = 2) :
    (3 ^ (p + 1) - 1) / 2 < n % 3 ^ (p + 1) := by
  have hsplit := mod_pow_split n p
  rw [hdirty] at hsplit
  have hC := three_pow_half (p + 1)
  have hE := three_pow_succ_mul p
  omega

/-- **THE BOTTOM-HALF LAW** (the monolith's `eternally_shadowed_iff_bottom_half`).  An exponent is
eternally shadowed exactly when every window of its power lands in the bottom half:
`4 ^ m % 3 ^ k ≤ (3 ^ k − 1)/2` for every scale `k`. -/
theorem eternally_shadowed_iff_bottom_half (m : Nat) :
    EternallyShadowed m ↔
    (∀ k : Nat, 4 ^ m % 3 ^ k ≤ (3 ^ k - 1) / 2) := by
  constructor
  · intro hsh k
    have hdigits := (eternally_shadowed_iff_no_digit_two m).mp hsh
    exact clean_window_bottom_half (4 ^ m) k (fun p _ => hdigits p)
  · intro hbottom
    refine (eternally_shadowed_iff_no_digit_two m).mpr ?_
    intro p hpdirty
    have hesc := dirty_digit_top_escape (4 ^ m) p hpdirty
    have hbot := hbottom (p + 1)
    omega

/-- **ESCAPE CERTIFICATE 1 — a single dirty digit.**  Any exponent whose power has a ternary digit
two is separated (the monolith's `separated_of_dirty_digit`). -/
theorem separated_of_dirty_digit (m p : Nat) (hdirty : d p (4 ^ m) = 2) :
    ¬ EternallyShadowed m := by
  intro hsh
  have hesc := dirty_digit_top_escape (4 ^ m) p hdirty
  have hbot := (eternally_shadowed_iff_bottom_half m).mp hsh (p + 1)
  omega

/-- **ESCAPE CERTIFICATE 2 — a leading ternary digit two.**  If the top window of `4 ^ m` sits
above the half line (`2 * 3 ^ ℓ ≤ 4 ^ m < 3 ^ (ℓ + 1)`), the exponent is separated — a global
condition on the whole expansion (the monolith's `separated_of_leading_digit_two`). -/
theorem separated_of_leading_digit_two (m ℓ : Nat)
    (hhi : 4 ^ m < 3 ^ (ℓ + 1)) (hlead : 2 * 3 ^ ℓ ≤ 4 ^ m) :
    ¬ EternallyShadowed m := by
  intro hsh
  have hbot := (eternally_shadowed_iff_bottom_half m).mp hsh (ℓ + 1)
  have hmod : 4 ^ m % 3 ^ (ℓ + 1) = 4 ^ m := Nat.mod_eq_of_lt hhi
  rw [hmod] at hbot
  have hC := three_pow_half (ℓ + 1)
  have hE := three_pow_succ_mul ℓ
  have hpos := three_pow_pos ℓ
  omega

/-! ### Audit: axioms of the main theorems -/

#print axioms pow4_eq_succ_three_mul_cleanQuot
#print axioms digit3_pow4_succ
#print axioms digit3_pow4_zero
#print axioms cleanQuot_eq_geomSum
#print axioms eternally_shadowed_iff_no_digit_two
#print axioms eternally_shadowed_iff_clean_quotient
#print axioms shadow_iff_quiet_clean_quotient
#print axioms separation_iff_clean_word_equation
#print axioms comparator_iff_even_digit_two
#print axioms THE_REMAINING_CONTENT
#print axioms remaining_content_iff_gate
#print axioms gate_iff_clean_word_equation
#print axioms crown_of_clean_word_equation
#print axioms mod_pow_split
#print axioms clean_window_bottom_half
#print axioms dirty_digit_top_escape
#print axioms eternally_shadowed_iff_bottom_half
#print axioms separated_of_dirty_digit
#print axioms separated_of_leading_digit_two

end R9C
