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
Part 3 — the perfect tree:
  * `pow4_three_pow_unit`, `shadow_child_rows`, `shadow_child_top`, `survivorClasses`,
    `survivorClasses_complete`, `survivorClasses_clean`, `killed_class_early_digit_two`,
    `shadow_two_children`, `shadow_perfect_binary_tree`.
Part 4 — the tables of the monolith (levels 5, 6, 7), evaluated by modular arithmetic:
  * `winClean`, `winClean_iff`, `winClean_modPow`;
  * `survivorTable6`, `survivor6`, `survivor_table6_receipt`, `survivor6_count_receipt`,
    `killed6_count_receipt`, `survivor6_iff_survivorClasses` (the table is `surv 7`),
    `separation_level_six`, `level_six_reach`;
  * `survivorTable7`, `survivor7`, `survivor_table7_receipt`, `survivor7_count_receipt`,
    `killed7_count_receipt`, `survivor7_iff_survivorClasses` (the table is `surv 8`),
    `survivor7_iff_level8` (the table is `R4D.level8` as a set), `separation_level_seven`,
    `level_seven_reach`;
  * the level-five table of the separation attack: `survivorTable5`, `survivor5` and its receipts.

Form of the receipts.  The monolith decides `∀ r < 729, winClean (powMod 4 r (3 ^ 7)) 7 = survivor6 r`
in the kernel.  The lane forbids `decide` on `∀ k < N` for N > 501, so the kernel evaluations of this
file are closed list constants — `(List.range 729).filter (fun r => R4C2.quietMod 7 r) =
survivorTable6` and the membership filters of the tables — evaluated through modular exponentiation
(`survivor_table6_filter`, `survivor_table6_contains`, and the same at levels 5 and 7); the pointwise
statements of the monolith are derived from them (`survivor_table6_receipt`, ...).  The level-seven
filter is the receipt `R4C2.range_filter_mod` of the lane.  No `decide` ranges over a quantifier
`∀ k < N`.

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

/-! ### Part 3 — the perfect tree -/

/-- **THE LTE UNIT LAW, WINDOW FORM.** `4 ^ (3 ^ L) ≡ 1 + 3 ^ (L + 1) (mod 3 ^ (L + 2))`: the digit
of `4 ^ (3 ^ L)` at row `L + 1` is one, at every scale (the monolith's `pow4_three_pow_unit`).  From
the exact splitting `4 ^ (3 ^ L) = 1 + 3 ^ (L + 1) * e L` of spine.lean and the unit law `e L ≡ 1
(mod 3)`. -/
theorem pow4_three_pow_unit (L : Nat) : 4 ^ (3 ^ L) % 3 ^ (L + 2) = 1 + 3 ^ (L + 1) := by
  have hpow : 3 ^ (L + 2) = 3 * 3 ^ (L + 1) := three_pow_succ_mul (L + 1)
  have hlt : 1 + 3 ^ (L + 1) < 3 ^ (L + 2) := by
    have hp := three_pow_pos (L + 1)
    omega
  have hq : e L = 3 * (e L / 3) + 1 := by
    have hd := Nat.div_add_mod (e L) 3
    have hu := e_mod_three L
    omega
  have hinner : 1 + 3 ^ (L + 1) * (3 * (e L / 3) + 1)
      = 1 + 3 ^ (L + 1) + 3 ^ (L + 2) * (e L / 3) := by
    rw [hpow]
    nring
  have h := pow4_3s_eq L
  rw [h, hq, hinner, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- **THE ROWS LAW** (the monolith's `shadow_child_rows`).  The child `r + t * 3 ^ L` agrees with the
parent `r` on every row `p ≤ L`. -/
theorem shadow_child_rows (L r t : Nat) (_ht : t < 3) (p : Nat) (hp : p ≤ L) :
    d p (4 ^ (r + t * 3 ^ L)) = d p (4 ^ r) :=
  digits_lift L r t hp

/-- **THE TOP-ROW LAW** (the monolith's `shadow_child_top`; the odometer law of quiet_tree.lean).  The
child's row `L + 1` digit is the parent's row `L + 1` digit plus the lift `t`, modulo three. -/
theorem shadow_child_top (L r t : Nat) (_ht : t < 3) :
    d (L + 1) (4 ^ (r + t * 3 ^ L)) = (d (L + 1) (4 ^ r) + t) % 3 :=
  odometer L r t

/-- The surviving classes at level `L`: the discrete logs of the clean words (the monolith's
`survivorClasses`; the lane's `R7A.shadowList`). -/
def survivorClasses (L : Nat) : List Nat := (R7A.cleanList L).map (R7A.shadowLog L)

/-- The surviving classes of level `L` are exactly the members of level `L + 1` of the survivor tree
of the lane. -/
theorem mem_survivorClasses_iff (L r : Nat) : r ∈ survivorClasses L ↔ r ∈ surv (L + 1) :=
  R7A.shadowList_mem_iff L r

/-- Completeness of the survivor classes: every class below `3 ^ L` whose window is clean is a
surviving class (the monolith's `survivorClasses_complete`). -/
theorem survivorClasses_complete (L r : Nat) (hr : r < 3 ^ L)
    (hclean : ∀ p : Nat, p < L + 1 → d p (4 ^ r) ≠ 2) : r ∈ survivorClasses L :=
  (mem_survivorClasses_iff L r).mpr ((surv_mem L r).mpr ⟨hr, hclean⟩)

/-- Membership in the survivor classes certifies the clean window (the monolith's
`survivorClasses_clean`). -/
theorem survivorClasses_clean (L r : Nat) (_hr : r < 3 ^ L)
    (hmem : r ∈ survivorClasses L) : ∀ p : Nat, p < L + 1 → d p (4 ^ r) ≠ 2 :=
  ((surv_mem L r).mp ((mem_survivorClasses_iff L r).mp hmem)).2

/-- **THE KILLED-CLASSES THEOREM** (the monolith's `killed_class_early_digit_two`).  For every level
`L`: any exponent whose class modulo `3 ^ L` is not one of the `2 ^ L` surviving classes owns a
ternary digit two within the first `L + 1` rows. -/
theorem killed_class_early_digit_two (L m : Nat)
    (hkill : ¬ ((m % 3 ^ L) ∈ survivorClasses L)) :
    ∃ p : Nat, p < L + 1 ∧ d p (4 ^ m) = 2 := by
  have h3L : 0 < 3 ^ L := three_pow_pos L
  have hr : m % 3 ^ L < 3 ^ L := Nat.mod_lt _ h3L
  have htrans : ∀ p : Nat, p < L + 1 →
      d p (4 ^ m) = d p (4 ^ (m % 3 ^ L)) := by
    intro p hp
    have hcls : 4 ^ m % 3 ^ (L + 1) = 4 ^ (m % 3 ^ L) % 3 ^ (L + 1) :=
      R7A.pow4_mod_window_class L m
    calc d p (4 ^ m) = d p (4 ^ m % 3 ^ (L + 1)) := (R7A.digit_mod_window (4 ^ m) (L + 1) p hp).symm
      _ = d p (4 ^ (m % 3 ^ L) % 3 ^ (L + 1)) := by rw [hcls]
      _ = d p (4 ^ (m % 3 ^ L)) := R7A.digit_mod_window _ (L + 1) p hp
  apply Classical.byContradiction
  intro hno
  apply hkill
  refine survivorClasses_complete L (m % 3 ^ L) hr ?_
  intro p hp hdirty
  rw [← htrans p hp] at hdirty
  exact hno ⟨p, hp, hdirty⟩

/-- **THE PERFECT BINARY TREE, LOCAL LAW** (the monolith's `shadow_two_children`).  Every surviving
class at any level has exactly two surviving children at the next level: the children are the two
lifts `t` whose row `L + 1` digit `(d + t) % 3` avoids the digit two, where `d` is the parent's
row `L + 1` digit. -/
theorem shadow_two_children (L r : Nat)
    (hclean : ∀ p : Nat, p < L + 1 → d p (4 ^ r) ≠ 2) :
    ∃ a b : Nat, a < 3 ∧ b < 3 ∧ a ≠ b ∧
      (∀ p : Nat, p < L + 2 → d p (4 ^ (r + a * 3 ^ L)) ≠ 2) ∧
      (∀ p : Nat, p < L + 2 → d p (4 ^ (r + b * 3 ^ L)) ≠ 2) ∧
      (∀ t : Nat, t < 3 →
        (∀ p : Nat, p < L + 2 → d p (4 ^ (r + t * 3 ^ L)) ≠ 2) → t = a ∨ t = b) := by
  -- a lift t survives the window L + 2 exactly when its top digit (c + t) % 3 avoids 2
  have hsurv : ∀ t : Nat, t < 3 →
      ((∀ p : Nat, p < L + 2 → d p (4 ^ (r + t * 3 ^ L)) ≠ 2)
        ↔ (d (L + 1) (4 ^ r) + t) % 3 ≠ 2) := by
    intro t ht
    constructor
    · intro hall
      have hrow := hall (L + 1) (by omega)
      rw [shadow_child_top L r t ht] at hrow
      exact hrow
    · intro htop p hp
      rcases (show p < L + 1 ∨ p = L + 1 by omega) with hple | hpe
      · rw [shadow_child_rows L r t ht p (by omega)]
        exact hclean p (by omega)
      · rw [hpe, shadow_child_top L r t ht]
        exact htop
  have hc3 := digit_lt (L + 1) (4 ^ r)
  -- the two children of a class whose top digit is c
  have key : ∀ c : Nat, c < 3 → ∃ a b : Nat, a < 3 ∧ b < 3 ∧ a ≠ b ∧ (c + a) % 3 ≠ 2 ∧
      (c + b) % 3 ≠ 2 ∧
      ∀ t : Nat, t < 3 → (c + t) % 3 ≠ 2 → t = a ∨ t = b := by
    intro c hc
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with h0 | h1 | h2
    · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega, fun t ht h => by omega⟩
    · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega, fun t ht h => by omega⟩
    · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega, fun t ht h => by omega⟩
  obtain ⟨a, b, ha, hb, hne, hca, hcb, hall⟩ := key _ hc3
  exact ⟨a, b, ha, hb, hne, (hsurv a ha).mpr hca, (hsurv b hb).mpr hcb,
    fun t ht hs => hall t ht ((hsurv t ht).mp hs)⟩

/-- **THE PERFECT BINARY TREE** (the monolith's `shadow_perfect_binary_tree`).  Every surviving class
`r` at every level has exactly two surviving children among its three lifts — and every survivor of
the next level above `r` is one of those two children.  The survivor tree is the perfect binary tree:
`2 ^ L` nodes at level `L`, each node with exactly two children, doubling forever. -/
theorem shadow_perfect_binary_tree (L r : Nat) (hr : r < 3 ^ L)
    (hclean : ∀ p : Nat, p < L + 1 → d p (4 ^ r) ≠ 2) :
    ∃ a b : Nat, a < 3 ∧ b < 3 ∧ a ≠ b ∧
      (r + a * 3 ^ L) ∈ survivorClasses (L + 1) ∧ (r + b * 3 ^ L) ∈ survivorClasses (L + 1) ∧
      ∀ r' : Nat, r' < 3 ^ (L + 1) → r' % 3 ^ L = r →
        r' ∈ survivorClasses (L + 1) → r' = r + a * 3 ^ L ∨ r' = r + b * 3 ^ L := by
  obtain ⟨a, b, ha, hb, hne, hca, hcb, hall⟩ := shadow_two_children L r hclean
  have hpow : 3 ^ (L + 1) = 3 * 3 ^ L := three_pow_succ_mul L
  have hchild (t : Nat) (ht : t < 3) : r + t * 3 ^ L < 3 ^ (L + 1) := by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · omega
    · omega
    · omega
  refine ⟨a, b, ha, hb, hne, ?_, ?_, ?_⟩
  · exact survivorClasses_complete (L + 1) (r + a * 3 ^ L) (hchild a ha) hca
  · exact survivorClasses_complete (L + 1) (r + b * 3 ^ L) (hchild b hb) hcb
  · intro r' hr' hmod hmem
    have hc : ∀ p : Nat, p < L + 2 → d p (4 ^ r') ≠ 2 := fun p hp =>
      survivorClasses_clean (L + 1) r' hr' hmem p (by omega)
    -- r' is the lift of r by the digit t = r' / 3 ^ L < 3
    have hdm : 3 ^ L * (r' / 3 ^ L) + r' % 3 ^ L = r' := Nat.div_add_mod r' (3 ^ L)
    have htl : r' / 3 ^ L < 3 := by
      rcases Nat.lt_or_ge (r' / 3 ^ L) 3 with h | h
      · exact h
      · exfalso
        have hle : 3 ^ L * 3 ≤ 3 ^ L * (r' / 3 ^ L) := Nat.mul_le_mul_left _ h
        omega
    have hsplit : ∃ t : Nat, t < 3 ∧ r' = r + t * 3 ^ L := by
      refine ⟨r' / 3 ^ L, htl, ?_⟩
      rw [Nat.mul_comm (r' / 3 ^ L) (3 ^ L)]
      rw [hmod] at hdm
      omega
    obtain ⟨t, ht, rfl⟩ := hsplit
    have hab := hall t ht hc
    rcases hab with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-! ### Part 4 — the tables of the monolith, evaluated by modular arithmetic -/

/-- Decidable cleanliness scan of the low `B` rows of a window value (the monolith's `winClean`). -/
def winClean : Nat → Nat → Bool
  | _, 0 => true
  | w, B + 1 => if w % 3 = 2 then false else winClean (w / 3) B

/-- Defining equation of the scan at length zero. -/
theorem winClean_zero (w : Nat) : winClean w 0 = true := rfl

/-- Defining equation of the scan at length `B + 1`. -/
theorem winClean_succ (w B : Nat) :
    winClean w (B + 1) = if w % 3 = 2 then false else winClean (w / 3) B := rfl

/-- The scan answers true exactly when the low `B` rows of the window value avoid the digit two (the
monolith's `winClean_iff`). -/
theorem winClean_iff (w B : Nat) : winClean w B = true ↔ ∀ p : Nat, p < B → d p w ≠ 2 := by
  induction B generalizing w with
  | zero =>
      constructor
      · intro _ p hp
        exact absurd hp (by omega)
      · intro _
        rfl
  | succ B ih =>
      have h0 : d 0 w = w % 3 := R1D.d_zero w
      have hsh : ∀ p : Nat, d (p + 1) w = d p (w / 3) := fun p => R1D.d_succ p w
      rw [winClean_succ]
      by_cases hw : w % 3 = 2
      · rw [if_pos hw]
        constructor
        · intro hfalse
          exact Bool.noConfusion hfalse
        · intro hall
          have hd0 := hall 0 (by omega)
          rw [h0, hw] at hd0
          exact absurd rfl hd0
      · rw [if_neg hw]
        constructor
        · intro hall p hp
          cases p with
          | zero => rw [h0]; omega
          | succ q =>
              rw [hsh q]
              exact ih (w / 3) |>.mp hall q (by omega)
        · intro hall
          refine ih (w / 3) |>.mpr ?_
          intro p hp
          rw [← hsh p]
          exact hall (p + 1) (by omega)

/-- Two Booleans with the same truth value are equal. -/
theorem bool_eq_of_iff {b c : Bool} (h : b = true ↔ c = true) : b = c := by
  cases b with
  | true =>
      have hct := h.mp rfl
      rw [hct]
  | false =>
      cases c with
      | true => exact Bool.noConfusion (h.mpr rfl)
      | false => rfl

/-- THE WINDOW SCAN OF A MODULAR RESIDUE IS THE MODULAR TEST.  For every class `r` and every window
length `B`, `winClean (modPow 4 r (3 ^ B)) B = quietMod B r`. -/
theorem winClean_modPow (r B : Nat) : winClean (R4C2.modPow 4 r (3 ^ B)) B = R4C2.quietMod B r := by
  apply bool_eq_of_iff
  rw [winClean_iff, R4C2.quietMod_iff]
  constructor
  · intro h p hp
    have hd := h p hp
    rw [R4C2.modPow_eval, R7A.digit_mod_window (4 ^ r) B p hp] at hd
    exact hd
  · intro h p hp
    rw [R4C2.modPow_eval, R7A.digit_mod_window (4 ^ r) B p hp]
    exact h p hp

/-- FROM A CLOSED FILTER RECEIPT, THE POINTWISE MEMBERSHIP.  If the range `N` filtered by the test `f`
is the list `l`, then for `r < N` the test `f r` passes exactly on the members of `l`. -/
theorem filter_receipt_iff {N : Nat} {f : Nat → Bool} {l : List Nat}
    (h : (List.range N).filter f = l) (r : Nat) (hr : r < N) : f r = true ↔ r ∈ l := by
  constructor
  · intro hf
    have hmem : r ∈ (List.range N).filter f := List.mem_filter.mpr ⟨List.mem_range.mpr hr, hf⟩
    rw [h] at hmem
    exact hmem
  · intro hmem
    have hmem' : r ∈ (List.range N).filter f := by rw [h]; exact hmem
    exact (List.mem_filter.mp hmem').2

/-- The 64 surviving exponent classes modulo `729 = 3 ^ 6`, in order (the monolith's table). -/
def survivorTable6 : List Nat :=
  [0, 1, 4, 10, 12, 13, 28, 36, 40, 63, 82, 93, 94, 108, 109, 120, 121,
   166, 189, 193, 198, 199, 210, 237, 243, 244, 247, 274, 280, 283, 306,
   318, 324, 325, 336, 363, 364, 372, 387, 415, 432, 436, 441, 442, 444,
   496, 498, 499, 514, 517, 522, 523, 561, 567, 580, 594, 595, 615, 630,
   652, 658, 687, 696, 723]

/-- Decidable membership in the level-six survivor table. -/
def survivor6 (r : Nat) : Bool := survivorTable6.contains r

/-- THE LEVEL-SIX FILTER BY MODULAR ARITHMETIC (kernel evaluation of the closed constant).  Over the
729 residue classes modulo `3 ^ 6 = 729` the modular test `R4C2.quietMod 7` (seven modular digits per
class, exponents below 729, moduli up to `3 ^ 7 = 2187`) keeps exactly the 64 entries of
`survivorTable6`, in order. -/
theorem survivor_table6_filter : (List.range 729).filter (fun r => R4C2.quietMod 7 r) = survivorTable6 := by
  decide

/-- The table membership as a filter (kernel evaluation of the closed constant). -/
theorem survivor_table6_contains : (List.range 729).filter (fun r => survivor6 r) = survivorTable6 := by
  decide

/-- For a class below 729 the table membership answers true exactly on the table. -/
theorem survivor6_iff_mem (r : Nat) (hr : r < 729) : survivor6 r = true ↔ r ∈ survivorTable6 :=
  filter_receipt_iff survivor_table6_contains r hr

/-- For a class below 729 the modular test passes exactly on the table. -/
theorem quietMod7_iff_mem (r : Nat) (hr : r < 729) : R4C2.quietMod 7 r = true ↔ r ∈ survivorTable6 :=
  filter_receipt_iff survivor_table6_filter r hr

/-- **THE LEVEL-SIX KERNEL RECEIPT** (the monolith's `survivor_table6_receipt`).  For every class
below `729`, the seven-row window of `4 ^ r` (computed by modular exponentiation) is clean exactly on
the exhibited 64-class table. -/
theorem survivor_table6_receipt (r : Nat) (hr : r < 729) :
    winClean (R4C2.modPow 4 r (3 ^ 7)) 7 = survivor6 r :=
  bool_eq_of_iff (by
    rw [winClean_modPow r 7]
    exact (quietMod7_iff_mem r hr).trans (survivor6_iff_mem r hr).symm)

/-- **THE LEVEL-SIX SURVIVOR COUNT** (the monolith's `survivor6_count_receipt`): exactly `64` classes
below `729` have a clean seven-row window. -/
theorem survivor6_count_receipt : (List.range 729).countP (fun r => survivor6 r) = 64 := by rfl

/-- **THE LEVEL-SIX KILLED COUNT** (the monolith's `killed6_count_receipt`): exactly `665` of the `729`
classes modulo `729` fail the seven-row window. -/
theorem killed6_count_receipt : (List.range 729).countP (fun r => !survivor6 r) = 665 := by rfl

/-- The Bool table agrees with the survivor classes at level six (the monolith's
`survivor6_iff_survivorClasses`): for a class below 729, the table answers true exactly when the class
is one of the 64 surviving classes of level 6, that is, a member of `surv 7`. -/
theorem survivor6_iff_survivorClasses (r : Nat) (hr : r < 729) :
    survivor6 r = true ↔ r ∈ survivorClasses 6 := by
  have h36 : (3 : Nat) ^ 6 = 729 := by decide
  constructor
  · intro h6
    have hmem := (survivor6_iff_mem r hr).mp h6
    have hc : quietN 7 r := (R4C2.quietMod_iff 7 r).mp ((quietMod7_iff_mem r hr).mpr hmem)
    exact (mem_survivorClasses_iff 6 r).mpr ((surv_mem 6 r).mpr ⟨by rw [h36]; exact hr, hc⟩)
  · intro hmem
    have hc : quietN 7 r := ((surv_mem 6 r).mp ((mem_survivorClasses_iff 6 r).mp hmem)).2
    have hmem : r ∈ survivorTable6 := (quietMod7_iff_mem r hr).mp ((R4C2.quietMod_iff 7 r).mpr hc)
    exact (survivor6_iff_mem r hr).mpr hmem

/-- **THE LEVEL-SIX SEPARATION** (the monolith's `separation_level_six`).  Any exponent whose class
modulo `729` is one of the 665 killed classes owns a ternary digit two within the first seven rows. -/
theorem separation_level_six (m : Nat) (hkill : survivor6 (m % 729) = false) :
    ∃ p : Nat, p < 7 ∧ d p (4 ^ m) = 2 := by
  have hr : m % 729 < 729 := Nat.mod_lt _ (by decide)
  have hne : ¬ (m % 729 ∈ survivorClasses 6) := by
    intro hmem
    have h6 : survivor6 (m % 729) = true := (survivor6_iff_survivorClasses _ hr).mpr hmem
    rw [h6] at hkill
    exact Bool.noConfusion hkill
  have hgen := killed_class_early_digit_two 6 m (by
    rw [show (3 : Nat) ^ 6 = 729 from by decide]
    exact hne)
  obtain ⟨p, hp, hdigit⟩ := hgen
  exact ⟨p, by omega, hdigit⟩

/-- **THE LEVEL-SIX REACH** (the monolith's `level_six_reach`).  Every exponent either sits in one of
the 64 surviving classes modulo `729` or is separated with an early digit two. -/
theorem level_six_reach (m : Nat) :
    survivor6 (m % 729) = true ∨
    ∃ p : Nat, p < 7 ∧ d p (4 ^ m) = 2 := by
  cases hb : survivor6 (m % 729) with
  | true => exact Or.inl rfl
  | false => exact Or.inr (separation_level_six m hb)

/-- The 128 surviving exponent classes modulo `2187 = 3 ^ 7`, in order (the monolith's table). -/
def survivorTable7 : List Nat :=
  [0, 1, 4, 12, 13, 36, 40, 63, 82, 93, 94, 109, 120, 121, 166, 189, 193,
   237, 244, 247, 280, 283, 318, 324, 325, 364, 387, 432, 436, 441, 496,
   514, 522, 523, 567, 580, 594, 595, 615, 630, 687, 696, 729, 730, 733,
   739, 741, 757, 792, 822, 823, 837, 838, 849, 850, 922, 927, 928, 939,
   966, 972, 973, 976, 1003, 1009, 1035, 1047, 1065, 1092, 1093, 1101,
   1144, 1161, 1165, 1171, 1173, 1225, 1227, 1228, 1243, 1246, 1251,
   1252, 1290, 1296, 1359, 1381, 1387, 1452, 1468, 1471, 1486, 1494,
   1498, 1540, 1566, 1624, 1647, 1656, 1657, 1668, 1701, 1732, 1741,
   1764, 1782, 1783, 1794, 1821, 1830, 1845, 1873, 1899, 1900, 1902,
   1956, 1957, 1975, 2019, 2038, 2052, 2053, 2073, 2110, 2116, 2145,
   2154, 2181]

/-- Decidable membership in the level-seven survivor table. -/
def survivor7 (r : Nat) : Bool := survivorTable7.contains r

/-- THE LEVEL-SEVEN FILTER BY MODULAR ARITHMETIC.  Over the 2187 residue classes modulo `3 ^ 7 = 2187`
the modular test `R4C2.quietMod 8` keeps exactly the 128 entries of `survivorTable7`: the receipt
`R4C2.range_filter_mod` evaluates the filter to the ascending table `R4C2.level8Up`, which is this
table. -/
theorem survivor_table7_filter :
    (List.range 2187).filter (fun r => R4C2.quietMod 8 r) = survivorTable7 :=
  R4C2.range_filter_mod.trans rfl

/-- The table membership as a filter (kernel evaluation of the closed constant). -/
theorem survivor_table7_contains : (List.range 2187).filter (fun r => survivor7 r) = survivorTable7 := by
  decide

/-- For a class below 2187 the table membership answers true exactly on the table. -/
theorem survivor7_iff_mem (r : Nat) (hr : r < 2187) : survivor7 r = true ↔ r ∈ survivorTable7 :=
  filter_receipt_iff survivor_table7_contains r hr

/-- For a class below 2187 the modular test passes exactly on the table. -/
theorem quietMod8_iff_mem (r : Nat) (hr : r < 2187) : R4C2.quietMod 8 r = true ↔ r ∈ survivorTable7 :=
  filter_receipt_iff survivor_table7_filter r hr

/-- **THE LEVEL-SEVEN KERNEL RECEIPT** (the monolith's `survivor_table7_receipt`).  For every class
below `2187`, the eight-row window of `4 ^ r` (computed by modular exponentiation) is clean exactly on
the exhibited 128-class table. -/
theorem survivor_table7_receipt (r : Nat) (hr : r < 2187) :
    winClean (R4C2.modPow 4 r (3 ^ 8)) 8 = survivor7 r :=
  bool_eq_of_iff (by
    rw [winClean_modPow r 8]
    exact (quietMod8_iff_mem r hr).trans (survivor7_iff_mem r hr).symm)

/-- The ascending table of `r4c2_modpow.lean` is the level-8 table of `r4d_element.lean` as a set:
for a class below 2187, membership in `R4C2.level8Up` is membership in `R4D.level8` (both are the
classes below `3 ^ 7` whose power of four is quiet below column 8). -/
theorem level8Up_iff_level8 (r : Nat) (hr : r < 2187) : r ∈ R4C2.level8Up ↔ r ∈ R4D.level8 := by
  have h37 : (3 : Nat) ^ 7 = 2187 := by decide
  constructor
  · intro h
    have hq : quietN 8 r := (R4C2.quietMod_iff 8 r).mp ((R4C2.mem_level8Up_iff r hr).mp h)
    rw [← R4D.surv8_eq]
    exact (surv_mem 7 r).mpr ⟨by rw [h37]; exact hr, hq⟩
  · intro h
    have hq : quietN 8 r := ((surv_mem 7 r).mp (by rw [R4D.surv8_eq]; exact h)).2
    exact (R4C2.mem_level8Up_iff r hr).mpr ((R4C2.quietMod_iff 8 r).mpr hq)

/-- THE LEVEL-SEVEN TABLE IS THE LEVEL-8 TABLE OF THE LANE.  For a class below 2187 the table
answers true exactly when the class is a member of `R4D.level8` (the two tables are the same set of
128 classes). -/
theorem survivor7_iff_level8 (r : Nat) (hr : r < 2187) : survivor7 r = true ↔ r ∈ R4D.level8 := by
  rw [survivor7_iff_mem r hr]
  constructor
  · intro hmem
    have hq : R4C2.quietMod 8 r = true := (quietMod8_iff_mem r hr).mpr hmem
    exact (level8Up_iff_level8 r hr).mp ((R4C2.mem_level8Up_iff r hr).mpr hq)
  · intro h
    have hq : R4C2.quietMod 8 r = true :=
      (R4C2.mem_level8Up_iff r hr).mp ((level8Up_iff_level8 r hr).mpr h)
    exact (quietMod8_iff_mem r hr).mp hq

/-- The Bool table agrees with the survivor classes at level seven (the monolith's
`survivor7_iff_survivorClasses`): for a class below 2187, the table answers true exactly when the class
is one of the 128 surviving classes of level 7, that is, a member of `surv 8`. -/
theorem survivor7_iff_survivorClasses (r : Nat) (hr : r < 2187) :
    survivor7 r = true ↔ r ∈ survivorClasses 7 := by
  have h37 : (3 : Nat) ^ 7 = 2187 := by decide
  constructor
  · intro h7
    have hmem := (survivor7_iff_mem r hr).mp h7
    have hc : quietN 8 r := (R4C2.quietMod_iff 8 r).mp ((quietMod8_iff_mem r hr).mpr hmem)
    exact (mem_survivorClasses_iff 7 r).mpr ((surv_mem 7 r).mpr ⟨by rw [h37]; exact hr, hc⟩)
  · intro hmem
    have hc : quietN 8 r := ((surv_mem 7 r).mp ((mem_survivorClasses_iff 7 r).mp hmem)).2
    have hmem : r ∈ survivorTable7 := (quietMod8_iff_mem r hr).mp ((R4C2.quietMod_iff 8 r).mpr hc)
    exact (survivor7_iff_mem r hr).mpr hmem

/-- **THE LEVEL-SEVEN SURVIVOR COUNT** (the monolith's `survivor7_count_receipt`): exactly `128`
classes below `2187` have a clean eight-row window. -/
theorem survivor7_count_receipt : (List.range 2187).countP (fun r => survivor7 r) = 128 := by rfl

/-- **THE LEVEL-SEVEN KILLED COUNT** (the monolith's `killed7_count_receipt`): exactly `2059` of the
`2187` classes modulo `2187` fail the eight-row window. -/
theorem killed7_count_receipt : (List.range 2187).countP (fun r => !survivor7 r) = 2059 := by rfl

/-- **THE LEVEL-SEVEN SEPARATION** (the monolith's `separation_level_seven`).  Any exponent whose
class modulo `2187` is one of the 2059 killed classes owns a ternary digit two within the first eight
rows. -/
theorem separation_level_seven (m : Nat) (hkill : survivor7 (m % 2187) = false) :
    ∃ p : Nat, p < 8 ∧ d p (4 ^ m) = 2 := by
  have hr : m % 2187 < 2187 := Nat.mod_lt _ (by decide)
  have hne : ¬ (m % 2187 ∈ survivorClasses 7) := by
    intro hmem
    have h7 : survivor7 (m % 2187) = true := (survivor7_iff_survivorClasses _ hr).mpr hmem
    rw [h7] at hkill
    exact Bool.noConfusion hkill
  have hgen := killed_class_early_digit_two 7 m (by
    rw [show (3 : Nat) ^ 7 = 2187 from by decide]
    exact hne)
  obtain ⟨p, hp, hdigit⟩ := hgen
  exact ⟨p, by omega, hdigit⟩

/-- **THE LEVEL-SEVEN REACH** (the monolith's `level_seven_reach`).  Every exponent either sits in one
of the 128 surviving classes modulo `2187` or is separated with an early digit two. -/
theorem level_seven_reach (m : Nat) :
    survivor7 (m % 2187) = true ∨
    ∃ p : Nat, p < 8 ∧ d p (4 ^ m) = 2 := by
  cases hb : survivor7 (m % 2187) with
  | true => exact Or.inl rfl
  | false => exact Or.inr (separation_level_seven m hb)

/-- The 32 surviving exponent classes modulo `243 = 3 ^ 5`, in order (the monolith's table of the
separation attack). -/
def survivorTable5 : List Nat :=
  [0, 1, 4, 10, 12, 13, 28, 31, 36, 37, 40, 63, 75, 81, 82, 93, 94, 108, 109,
   120, 121, 129, 144, 166, 172, 189, 193, 198, 199, 201, 210, 237]

/-- Decidable membership in the level-five survivor table. -/
def survivor5 (r : Nat) : Bool := survivorTable5.contains r

/-- THE LEVEL-FIVE FILTER BY MODULAR ARITHMETIC (kernel evaluation of the closed constant; 243
classes, six modular digits each, moduli up to `3 ^ 6 = 729`). -/
theorem survivor_table5_filter : (List.range 243).filter (fun r => R4C2.quietMod 6 r) = survivorTable5 := by
  decide

/-- The table membership as a filter (kernel evaluation of the closed constant). -/
theorem survivor_table5_contains : (List.range 243).filter (fun r => survivor5 r) = survivorTable5 := by
  decide

/-- For a class below 243 the table membership answers true exactly on the table. -/
theorem survivor5_iff_mem (r : Nat) (hr : r < 243) : survivor5 r = true ↔ r ∈ survivorTable5 :=
  filter_receipt_iff survivor_table5_contains r hr

/-- For a class below 243 the modular test passes exactly on the table. -/
theorem quietMod6_iff_mem (r : Nat) (hr : r < 243) : R4C2.quietMod 6 r = true ↔ r ∈ survivorTable5 :=
  filter_receipt_iff survivor_table5_filter r hr

/-- **THE LEVEL-FIVE KERNEL RECEIPT** (the monolith's `survivor_table5_receipt`).  For every class
below `243`, the six-row window of `4 ^ r` (computed by modular exponentiation) is clean exactly on
the exhibited 32-class table. -/
theorem survivor_table5_receipt (r : Nat) (hr : r < 243) :
    winClean (R4C2.modPow 4 r (3 ^ 6)) 6 = survivor5 r :=
  bool_eq_of_iff (by
    rw [winClean_modPow r 6]
    exact (quietMod6_iff_mem r hr).trans (survivor5_iff_mem r hr).symm)

/-- **THE LEVEL-FIVE SURVIVOR COUNT** (the monolith's `survivor5_count_receipt`): exactly `32` classes
below `243` have a clean six-row window. -/
theorem survivor5_count_receipt : (List.range 243).countP (fun r => survivor5 r) = 32 := by rfl

/-- **THE LEVEL-FIVE KILLED COUNT** (the monolith's `killed5_count_receipt`): exactly `211` of the `243`
classes modulo `243` fail the six-row window. -/
theorem killed5_count_receipt : (List.range 243).countP (fun r => !survivor5 r) = 211 := by rfl

/-- The Bool table agrees with the survivor classes at level five (the monolith's
`survivor5_iff_survivorClasses`): for a class below 243, the table answers true exactly when the class
is one of the 32 surviving classes of level 5, that is, a member of `surv 6`. -/
theorem survivor5_iff_survivorClasses (r : Nat) (hr : r < 243) :
    survivor5 r = true ↔ r ∈ survivorClasses 5 := by
  have h35 : (3 : Nat) ^ 5 = 243 := by decide
  constructor
  · intro h5
    have hmem := (survivor5_iff_mem r hr).mp h5
    have hc : quietN 6 r := (R4C2.quietMod_iff 6 r).mp ((quietMod6_iff_mem r hr).mpr hmem)
    exact (mem_survivorClasses_iff 5 r).mpr ((surv_mem 5 r).mpr ⟨by rw [h35]; exact hr, hc⟩)
  · intro hmem
    have hc : quietN 6 r := ((surv_mem 5 r).mp ((mem_survivorClasses_iff 5 r).mp hmem)).2
    have hmem : r ∈ survivorTable5 := (quietMod6_iff_mem r hr).mp ((R4C2.quietMod_iff 6 r).mpr hc)
    exact (survivor5_iff_mem r hr).mpr hmem

/-- **THE LEVEL-FIVE SEPARATION** (the monolith's `separation_level_five`).  Any exponent whose class
modulo `243` is one of the 211 killed classes owns a ternary digit two within the first six rows. -/
theorem separation_level_five (m : Nat) (hkill : survivor5 (m % 243) = false) :
    ∃ p : Nat, p < 6 ∧ d p (4 ^ m) = 2 := by
  have hr : m % 243 < 243 := Nat.mod_lt _ (by decide)
  have hne : ¬ (m % 243 ∈ survivorClasses 5) := by
    intro hmem
    have h5 : survivor5 (m % 243) = true := (survivor5_iff_survivorClasses _ hr).mpr hmem
    rw [h5] at hkill
    exact Bool.noConfusion hkill
  have hgen := killed_class_early_digit_two 5 m (by
    rw [show (3 : Nat) ^ 5 = 243 from by decide]
    exact hne)
  obtain ⟨p, hp, hdigit⟩ := hgen
  exact ⟨p, by omega, hdigit⟩

/-- **THE LEVEL-FIVE REACH** (the monolith's `level_five_reach`).  Every exponent either sits in one of
the 32 surviving classes modulo `243` or is separated with an early digit two. -/
theorem level_five_reach (m : Nat) :
    survivor5 (m % 243) = true ∨
    ∃ p : Nat, p < 6 ∧ d p (4 ^ m) = 2 := by
  cases hb : survivor5 (m % 243) with
  | true => exact Or.inl rfl
  | false => exact Or.inr (separation_level_five m hb)

/-! ### Audit: axioms of the main theorems -/

#print axioms pow4_three_pow_unit
#print axioms shadow_child_rows
#print axioms shadow_child_top
#print axioms mem_survivorClasses_iff
#print axioms survivorClasses_complete
#print axioms survivorClasses_clean
#print axioms killed_class_early_digit_two
#print axioms shadow_two_children
#print axioms shadow_perfect_binary_tree
#print axioms winClean_iff
#print axioms winClean_modPow
#print axioms filter_receipt_iff
#print axioms survivor_table5_filter
#print axioms survivor_table5_receipt
#print axioms survivor5_count_receipt
#print axioms killed5_count_receipt
#print axioms survivor5_iff_survivorClasses
#print axioms separation_level_five
#print axioms level_five_reach
#print axioms survivor_table6_filter
#print axioms survivor_table6_receipt
#print axioms survivor6_count_receipt
#print axioms killed6_count_receipt
#print axioms survivor6_iff_survivorClasses
#print axioms separation_level_six
#print axioms level_six_reach
#print axioms survivor_table7_filter
#print axioms survivor_table7_receipt
#print axioms survivor7_count_receipt
#print axioms killed7_count_receipt
#print axioms survivor7_iff_survivorClasses
#print axioms survivor7_iff_level8
#print axioms separation_level_seven
#print axioms level_seven_reach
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
