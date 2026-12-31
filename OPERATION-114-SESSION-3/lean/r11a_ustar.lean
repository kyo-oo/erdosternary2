/-
r11a_ustar.lean — SELECTOR ROUND r11a — THE u* SPINE OF THE MONOLITH IN CORE LEAN (Operation 114,
session 3).

Lean 4.33.0-rc2 core only (imports `spine` and `quiet_tree`, the two lane modules that sort before
this file: `r11a_ustar.lean` precedes `r1a_roof.lean` in the alphabetical order of the lane, so no
round file can be imported here).  No placeholders, no new axioms, no kernel-bypass tactics, no
`exponentiation.threshold` option.  Kernel evaluation (`decide`) only on closed constants with
exponents below the default threshold (`uStarMod 1 .. 5`, `ustar 1 .. 3`, `ustarInv 1 .. 3`).

This file ports `GSTUSTARSpine.lean` (Section 1: the digit stream; Section 2: the u*-multiple read)
and the inverse machinery of `GSTUSTARSocket.lean` §1 (`ustar`, `ustar_coherent`, `modInv`,
`ustarInv`, `ustar_head_receipts`) to the lane.  Every proof body of the monolith is a placeholder;
here every statement is proved.  The parts of the spine that cite the lane modules of the earlier
rounds (the dictionary with `lteCoeff`, the anchor decomposition with its relation to R6A, the
Cantor sets and the survivor classes) are in `rA11a_ustar_socket.lean`, which imports this file.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed (the monolith's `digit3 x p`).
The monolith's `lteCoeff s` is the cascade unit `e s = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)` of spine.lean
(there is no index shift; the dictionary with `R8C.lteCoeff` is in the socket file).  The
definitions below are written with `e`.

Part 1 — the digit stream:
  * `uStarDigit n = d n (e n)` (the monolith's `digit3 (lteCoeff n) n`), `uStarDigit_lt`;
  * `e_step_mod` (e (s + 1) ≡ e s mod 3 ^ (s + 1), the cube lift), `e_congr_mod`, `e_congr_pow`,
    `e_congr_ge` (the coherence of the cascade at every modulus);
  * `digits_stabilize` (digit n of e L is uStarDigit n for every n ≤ L);
  * `uStarMod n = e n % 3 ^ n` (the monolith's `lteCoeff n % 3 ^ n`), `uStarMod_lt`,
    `uStarMod_digits`, `uStarMod_coherent`, `uStarMod_eq` (uStarMod n = e (n − 1) % 3 ^ n for
    n ≥ 1), `uStarMod_unit`, the receipts `uStarMod_receipts`.
Part 2 — the u*-multiple read:
  * `uStarMulDigit n i = d i (n * e i)` (the monolith's `digit3 (n * lteCoeff i) i`),
    `uStarMulDigit_level` (level independence), `uStarMulDigit_mod` (the read through the
    truncation), `uStarMulDigit_head`, `uStarMulDigit_zero`.
Part 3 — the socket's inverse machinery:
  * `ustarL`, `ustar` (= uStarMod for s ≥ 1), `ustar_coherent`, `ustar_mod_three`;
  * `invSearch`, `modInv`, `modInv_spec`, `mul_inv_unique`, `unit_inverse_step`,
    `unit_inverse_exists`, `mul_inv_cancel`, `ustarInv`, `ustarInv_spec`,
    `ustar_head_receipts`.

Exact-arithmetic cross-check: `../scripts/r11a_check.py` (the u* statements on all n ≤ 12, the
anchor and socket statements on all 5 ≤ m < 20000; every statement MATCH, 0 MISMATCH).
-/

import spine
import quiet_tree

set_option maxHeartbeats 4000000

namespace R11A

/-! ### Part 1 — the digit stream: u* from the stabilised cascade coefficients -/

/-- **u* DIGIT n** (the monolith's `uStarDigit`): digit `n` of the level-`n` cascade coefficient. -/
def uStarDigit (n : Nat) : Nat := d n (e n)

/-- Every u* digit is a ternary digit. -/
theorem uStarDigit_lt (n : Nat) : uStarDigit n < 3 := digit_lt n (e n)

/-- THE STEP LAW.  The cube lift preserves the cascade unit modulo its own modulus:
`e (s + 1) ≡ e s [MOD 3 ^ (s + 1)]`. -/
theorem e_step_mod (s : Nat) : e (s + 1) % 3 ^ (s + 1) = e s % 3 ^ (s + 1) := by
  have hpow : 3 ^ (2 * s + 1) = 3 ^ (s + 1) * 3 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  rw [e_succ, hpow]
  have h : e s * (1 + 3 ^ (s + 1) * e s + 3 ^ (s + 1) * 3 ^ s * e s * e s)
      = e s + 3 ^ (s + 1) * (e s * e s + 3 ^ s * (e s * e s * e s)) := by nring
  rw [h, Nat.add_mul_mod_self_left]

/-- THE COHERENCE OF THE CASCADE.  For `s ≤ L` the coefficients `e L` and `e s` agree modulo
`3 ^ (s + 1)`. -/
theorem e_congr_mod (s : Nat) : ∀ L : Nat, s ≤ L → e L % 3 ^ (s + 1) = e s % 3 ^ (s + 1) := by
  intro L
  induction L with
  | zero =>
    intro h
    have hs : s = 0 := by omega
    subst hs
    rfl
  | succ L ih =>
    intro h
    by_cases hs : s = L + 1
    · subst hs; rfl
    · have hsL : s ≤ L := by omega
      have hdvd : 3 ^ (s + 1) ∣ 3 ^ (L + 1) := Nat.pow_dvd_pow 3 (by omega)
      calc e (L + 1) % 3 ^ (s + 1)
          = (e (L + 1) % 3 ^ (L + 1)) % 3 ^ (s + 1) := (Nat.mod_mod_of_dvd _ hdvd).symm
        _ = (e L % 3 ^ (L + 1)) % 3 ^ (s + 1) := by rw [e_step_mod L]
        _ = e L % 3 ^ (s + 1) := Nat.mod_mod_of_dvd _ hdvd
        _ = e s % 3 ^ (s + 1) := ih hsL

/-- THE COHERENCE AT THE MODULUS `3 ^ s`.  For `s ≤ L` the coefficients `e L` and `e s` agree
modulo `3 ^ s`. -/
theorem e_congr_pow (s : Nat) : ∀ L : Nat, s ≤ L → e L % 3 ^ s = e s % 3 ^ s := by
  cases s with
  | zero => intro L _; simp only [Nat.pow_zero, Nat.mod_one]
  | succ s =>
    intro L h
    exact (e_congr_mod s L (by omega)).trans (e_step_mod s).symm

/-- THE COHERENCE ONE LEVEL DOWN.  For `1 ≤ s` and `s − 1 ≤ L` the coefficient `e L` agrees with
`e (s − 1)` modulo `3 ^ s`: every rung from depth `s − 1` on fixes the precision-`s` value of u*. -/
theorem e_congr_ge (s L : Nat) (hs : 1 ≤ s) (hL : s - 1 ≤ L) : e L % 3 ^ s = e (s - 1) % 3 ^ s := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  exact e_congr_mod t L hL

/-- THE STABILISED READ.  Digit `n` of `e L` is `uStarDigit n` for every `n ≤ L`. -/
theorem digits_stabilize (L : Nat) : ∀ n : Nat, n ≤ L → d n (e L) = uStarDigit n := by
  intro n hn
  unfold uStarDigit
  exact digit_eq_of_mod (k := n + 1) (p := n) (Nat.le_refl _) (e_congr_mod n L hn)

/-- **u* MOD `3 ^ n`, EXPLICIT** (the monolith's `uStarMod`): the low `n` digits of the level-`n`
cascade coefficient, as a natural number. -/
def uStarMod (n : Nat) : Nat := e n % 3 ^ n

/-- The truncation is a level-`n` object: `uStarMod n < 3 ^ n`. -/
theorem uStarMod_lt (n : Nat) : uStarMod n < 3 ^ n := Nat.mod_lt _ (three_pow_pos n)

/-- The truncation carries the first `n` stream digits. -/
theorem uStarMod_digits (n : Nat) : ∀ i : Nat, i < n → d i (uStarMod n) = uStarDigit i := by
  intro i hi
  unfold uStarMod
  rw [digit_eq_of_mod (k := n) (p := i) (by omega) (Nat.mod_mod (e n) (3 ^ n))]
  exact digits_stabilize n i (by omega)

/-- THE STREAM COHERENCE.  The truncations form one inverse system:
`uStarMod (n + 1) % 3 ^ n = uStarMod n`. -/
theorem uStarMod_coherent (n : Nat) : uStarMod (n + 1) % 3 ^ n = uStarMod n := by
  unfold uStarMod
  have hdvd : 3 ^ n ∣ 3 ^ (n + 1) := Nat.pow_dvd_pow 3 (by omega)
  calc (e (n + 1) % 3 ^ (n + 1)) % 3 ^ n = e (n + 1) % 3 ^ n := Nat.mod_mod_of_dvd _ hdvd
    _ = e n % 3 ^ n := e_congr_pow n (n + 1) (by omega)

/-- THE INDEX RELATION with the socket.  For `n ≥ 1` the truncation `uStarMod n` is the residue of
the coefficient one level down: `uStarMod n = e (n − 1) % 3 ^ n` (the monolith's `ustar n`). -/
theorem uStarMod_eq (n : Nat) (hn : 1 ≤ n) : uStarMod n = e (n - 1) % 3 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact e_step_mod m

/-- The truncation is a unit: `uStarMod n % 3 = 1` for `n ≥ 1`. -/
theorem uStarMod_unit (n : Nat) (hn : 1 ≤ n) : uStarMod n % 3 = 1 := by
  rw [uStarMod_eq n hn]
  have hdvd : (3 : Nat) ∣ 3 ^ n := by
    have h : (3 : Nat) ^ 1 ∣ 3 ^ n := Nat.pow_dvd_pow 3 (by omega)
    exact h
  rw [Nat.mod_mod_of_dvd (e (n - 1)) hdvd, e_mod_three]

/-- RECEIPTS (the monolith's `uStarMod 4 = 16`, `uStarMod 5 = 178`), evaluated in the kernel on
exponents below the default threshold; the receipts at levels 6 and 7 are in the socket file,
through the modular arithmetic of the lane. -/
theorem uStarMod_receipts :
    uStarMod 1 = 1 ∧ uStarMod 2 = 7 ∧ uStarMod 3 = 16 ∧ uStarMod 4 = 16 ∧ uStarMod 5 = 178 := by
  decide

/-! ### Part 2 — the u*-multiple read: digits of n * u* -/

/-- Reducing only the second factor of a product does not change the residue of the product. -/
theorem mul_mod_right_cancel (x y m : Nat) : (x * (y % m)) % m = (x * y) % m := by
  rw [Nat.mul_mod x (y % m) m, Nat.mod_mod, ← Nat.mul_mod]

/-- **DIGIT `i` OF THE u*-MULTIPLE `n * u*`** (the monolith's `uStarMulDigit`): digit `i` of the
level-`i` read `n * e i`. -/
def uStarMulDigit (n i : Nat) : Nat := d i (n * e i)

/-- Every u*-multiple digit is a ternary digit. -/
theorem uStarMulDigit_lt (n i : Nat) : uStarMulDigit n i < 3 := digit_lt i (n * e i)

/-- **LEVEL INDEPENDENCE.**  Every level `L ≥ i` reads the same digit of `n * u*`:
digit `i` of `n * e L` is `uStarMulDigit n i`. -/
theorem uStarMulDigit_level (n i L : Nat) (h : i ≤ L) : d i (n * e L) = uStarMulDigit n i := by
  unfold uStarMulDigit
  refine digit_eq_of_mod (k := i + 1) (p := i) (Nat.le_refl _) ?_
  rw [← mul_mod_right_cancel n (e L) (3 ^ (i + 1)), e_congr_mod i L h]
  exact mul_mod_right_cancel n (e i) (3 ^ (i + 1))

/-- THE READ THROUGH THE TRUNCATION.  Digit `i` of `n * u*` is digit `i` of
`(n * uStarMod (i + 1)) % 3 ^ (i + 1)`: only `u* mod 3 ^ (i + 1)` enters. -/
theorem uStarMulDigit_mod (n i : Nat) :
    uStarMulDigit n i = d i ((n * uStarMod (i + 1)) % 3 ^ (i + 1)) := by
  unfold uStarMulDigit uStarMod
  refine digit_eq_of_mod (k := i + 1) (p := i) (Nat.le_refl _) ?_
  calc (n * e i) % 3 ^ (i + 1)
      = (n * (e i % 3 ^ (i + 1))) % 3 ^ (i + 1) := (mul_mod_right_cancel n (e i) (3 ^ (i + 1))).symm
    _ = (n * (e (i + 1) % 3 ^ (i + 1))) % 3 ^ (i + 1) := by rw [e_step_mod i]
    _ = ((n * (e (i + 1) % 3 ^ (i + 1))) % 3 ^ (i + 1)) % 3 ^ (i + 1) := (Nat.mod_mod _ _).symm

/-- The digit 0 of the u*-multiple is the residue of `n` (u* ≡ 1 mod 3). -/
theorem uStarMulDigit_head (n : Nat) : uStarMulDigit n 0 = n % 3 := by
  unfold uStarMulDigit d
  rw [Nat.pow_zero, Nat.div_one, show e 0 = 1 from rfl, Nat.mul_one]

/-- The zero multiple reads zero. -/
theorem uStarMulDigit_zero (i : Nat) : uStarMulDigit 0 i = 0 := by
  unfold uStarMulDigit d
  simp

/-! ### Part 3 — the socket's inverse machinery: ustar, the modular inverse and its spec -/

/-- The ladder rung of the socket (the monolith's `ustarL`): the cascade unit `e L`
(the monolith's `lteCoeff L`). -/
def ustarL (L : Nat) : Nat := e L

/-- THE PRECISION-`s` VALUE OF u* (the monolith's `ustar`): the coherent read of the ladder at
scale `s ≥ 1`, `ustar s = e (s − 1) % 3 ^ s`. -/
def ustar (s : Nat) : Nat := ustarL (s - 1) % 3 ^ s

/-- `ustar s` is the truncation `uStarMod s` for `s ≥ 1`. -/
theorem ustar_eq_uStarMod (s : Nat) (hs : 1 ≤ s) : ustar s = uStarMod s := by
  unfold ustar ustarL uStarMod
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  exact (e_step_mod t).symm

/-- THE LADDER IS COHERENT (the monolith's `ustar_coherent`): every rung from depth `s − 1` on
fixes the precision-`s` value of u*. -/
theorem ustar_coherent (s L : Nat) (hs : 1 ≤ s) (hL : s - 1 ≤ L) : ustarL L % 3 ^ s = ustar s := by
  unfold ustar ustarL
  exact e_congr_ge s L hs hL

/-- ustar is a unit: `ustar s % 3 = 1` for `s ≥ 1`. -/
theorem ustar_mod_three (s : Nat) (hs : 1 ≤ s) : ustar s % 3 = 1 := by
  rw [ustar_eq_uStarMod s hs]
  exact uStarMod_unit s hs

/-- THE SEARCH behind the modular inverse: `invSearch u B k` is the largest `x < k` with
`u * x % B = 1`, and `1` if there is none. -/
def invSearch (u B : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => if u * k % B = 1 then k else invSearch u B k

/-- The defining equation of the search. -/
theorem invSearch_succ (u B k : Nat) :
    invSearch u B (k + 1) = if u * k % B = 1 then k else invSearch u B k := rfl

/-- THE MODULAR INVERSE (the monolith's `modInv`): the largest `x < B` with `u * x % B = 1`, and
`1` if there is none.  The monolith searches `List.range B` with `find?`, which returns the least
such `x`; when an inverse exists below `B` it is unique modulo `B` (`mul_inv_unique`), so both
definitions agree on the units they are applied to. -/
def modInv (u B : Nat) : Nat := invSearch u B B

/-- An inverse below `B` is unique: two inverses of `u` modulo `B` coincide modulo `B`. -/
theorem mul_inv_unique (u B x y : Nat) (hx : u * x % B = 1) (hy : u * y % B = 1) :
    x % B = y % B := by
  have hux : x * u % B = 1 := by rw [Nat.mul_comm x u]; exact hx
  have h1 : x * (u * y) % B = x % B := by
    calc x * (u * y) % B = (x * (u * y % B)) % B := (mul_mod_right_cancel x (u * y) B).symm
      _ = x % B := by rw [hy]; simp
  have h2 : x * (u * y) % B = y % B := by
    calc x * (u * y) % B = (x * u * y) % B := congrArg (fun z => z % B) (by nring)
      _ = (x * u % B * (y % B)) % B := Nat.mul_mod (x * u) y B
      _ = (1 * (y % B)) % B := by rw [hux]
      _ = y % B := by simp
  exact h1.symm.trans h2

/-- THE SPEC OF THE SEARCH.  If some `x < k` inverts `u` modulo `B`, the search finds an inverse
below `k`. -/
theorem invSearch_spec (u B : Nat) : ∀ k : Nat, (∃ x : Nat, x < k ∧ u * x % B = 1) →
    invSearch u B k < k ∧ u * invSearch u B k % B = 1 := by
  intro k
  induction k with
  | zero => rintro ⟨x, hx, _⟩; omega
  | succ k ih =>
    intro h
    by_cases hk : u * k % B = 1
    · rw [invSearch_succ, if_pos hk]
      exact ⟨Nat.lt_succ_self k, hk⟩
    · rw [invSearch_succ, if_neg hk]
      obtain ⟨x, hx, hux⟩ := h
      have hxk : x < k := by
        rcases Nat.lt_or_ge x k with h | hc
        · exact h
        · exfalso
          have hxe : x = k := by omega
          rw [hxe] at hux
          exact hk hux
      obtain ⟨h1, h2⟩ := ih ⟨x, hxk, hux⟩
      exact ⟨by omega, h2⟩

/-- THE SPEC OF THE MODULAR INVERSE.  If `u` has an inverse below `B`, `modInv u B` is an inverse
below `B`. -/
theorem modInv_spec (u B : Nat) (h : ∃ x : Nat, x < B ∧ u * x % B = 1) :
    modInv u B < B ∧ u * modInv u B % B = 1 := invSearch_spec u B B h

/-- For every `t` there is a digit `s < 3` that completes `t` to a multiple of 3. -/
theorem exists_add_mult_three (t : Nat) : ∃ s : Nat, s < 3 ∧ (t + s) % 3 = 0 := by
  have ht : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by
    have hlt : t % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  rcases ht with h | h | h
  · refine ⟨0, by decide, ?_⟩
    rw [Nat.add_zero]
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_iff_mod_eq_zero).mpr h)
  · refine ⟨2, by decide, ?_⟩
    rw [Nat.add_mod, h]
  · refine ⟨1, by decide, ?_⟩
    rw [Nat.add_mod, h]

/-- THE HENSEL STEP.  An inverse `x` of a unit `u ≡ 1 [MOD 3]` below `3 ^ d` lifts to an inverse
below `3 ^ (d + 1)`: `y = x + 3 ^ d * s` with `s` completing the defect `t` of `u * x` to a
multiple of 3. -/
theorem unit_inverse_step (u x d : Nat) (hu : u % 3 = 1) (hx : x < 3 ^ d)
    (hux : u * x % 3 ^ d = 1) : ∃ y : Nat, y < 3 ^ (d + 1) ∧ u * y % 3 ^ (d + 1) = 1 := by
  obtain ⟨t, ht⟩ : ∃ t, u * x = 3 ^ d * t + 1 := ⟨u * x / 3 ^ d, by
    have hdm := Nat.div_add_mod (u * x) (3 ^ d)
    omega⟩
  obtain ⟨s, hs3, hs⟩ : ∃ s : Nat, s < 3 ∧ (t + s) % 3 = 0 := exists_add_mult_three t
  have hu1 : 1 ≤ u := by omega
  have hd : 3 ∣ u - 1 := ⟨u / 3, by have := Nat.div_add_mod u 3; omega⟩
  have hprod : (u - 1) * s + s = u * s := by
    rw [Nat.sub_mul, Nat.one_mul]
    exact Nat.sub_add_cancel
      (Nat.le_trans (Nat.le_mul_of_pos_right s hu1) (Nat.le_of_eq (Nat.mul_comm s u)))
  have hs' : 3 ∣ t + s := (Nat.dvd_iff_mod_eq_zero).mpr hs
  have hdvd : 3 ∣ t + u * s := by
    have heq : t + u * s = (t + s) + (u - 1) * s := by omega
    rw [heq]
    exact Nat.dvd_add hs' (Nat.dvd_mul_right_of_dvd hd s)
  obtain ⟨w, hw⟩ := hdvd
  refine ⟨x + 3 ^ d * s, ?_, ?_⟩
  · have hp : 3 ^ (d + 1) = 3 ^ d * 3 := Nat.pow_succ 3 d
    have hmul : 3 ^ d * s ≤ 3 ^ d * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  · have hp : 3 ^ (d + 1) = 3 ^ d * 3 := Nat.pow_succ 3 d
    have hcalc : u * (x + 3 ^ d * s) = 3 ^ d * (t + u * s) + 1 := by
      rw [Nat.mul_add, ht]
      nring
    have hrew : 3 ^ d * (t + u * s) + 1 = 1 + 3 ^ d * 3 * w := by
      calc 3 ^ d * (t + u * s) + 1 = 3 ^ d * (3 * w) + 1 := by rw [hw]
        _ = 1 + 3 ^ d * 3 * w := by nring
    have h1M : 1 < 3 ^ d * 3 := by
      have hpos := three_pow_pos d
      omega
    rw [hcalc, hp, hrew, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt h1M

/-- A UNIT MODULO 3 HAS AN INVERSE MODULO EVERY POWER OF 3 (one Hensel step per level). -/
theorem unit_inverse_exists (u : Nat) (hu : u % 3 = 1) :
    ∀ d : Nat, 1 ≤ d → ∃ x : Nat, x < 3 ^ d ∧ u * x % 3 ^ d = 1 := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d ih =>
    intro _
    by_cases hd : 1 ≤ d
    · obtain ⟨x, hx, hux⟩ := ih hd
      exact unit_inverse_step u x d hu hx hux
    · have hd0 : d = 0 := by omega
      subst hd0
      refine ⟨1, by decide, ?_⟩
      rw [Nat.mul_one, Nat.pow_one]
      exact hu

/-- Cancelling a unit against its inverse: if `u * inv ≡ 1 [MOD M]` then `u * (inv * a) ≡ a [MOD M]`. -/
theorem mul_inv_cancel (u inv M a : Nat) (h : u * inv % M = 1) : u * (inv * a) % M = a % M := by
  calc u * (inv * a) % M = (u * inv * a) % M := congrArg (fun x => x % M) (by nring)
    _ = (u * inv % M * (a % M)) % M := Nat.mul_mod (u * inv) a M
    _ = (1 * (a % M)) % M := by rw [h]
    _ = a % M := by simp

/-- THE UNIT INVERSE (the monolith's `ustarInv`): `u*⁻¹` modulo `3 ^ d`. -/
def ustarInv (d : Nat) : Nat := modInv (ustar d) (3 ^ d)

/-- THE INVERSE SPEC.  For `d ≥ 1`, `ustarInv d` is below `3 ^ d` and inverts `ustar d` modulo
`3 ^ d`. -/
theorem ustarInv_spec (d : Nat) (hd : 1 ≤ d) :
    ustarInv d < 3 ^ d ∧ ustar d * ustarInv d % 3 ^ d = 1 :=
  modInv_spec (ustar d) (3 ^ d) (unit_inverse_exists (ustar d) (ustar_mod_three d hd) d hd)

/-- HEAD RECEIPTS (the monolith's `ustar_head_receipts`): `u* ≡ 1, 7, 16 [MOD 3, 9, 27]`,
`u*⁻¹ ≡ 1, 4, 22 [MOD 3, 9, 27]`, and the inverse def is exact at every precision `d ≥ 1`. -/
theorem ustar_head_receipts :
    ustar 1 = 1 ∧ ustar 2 = 7 ∧ ustar 3 = 16 ∧
      ustarInv 1 = 1 ∧ ustarInv 2 = 4 ∧ ustarInv 3 = 22 ∧
      (∀ d : Nat, 1 ≤ d → ustar d % 3 = 1 ∧ ustar d * ustarInv d % 3 ^ d = 1 ∧ ustarInv d < 3 ^ d) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro d hd
  obtain ⟨h1, h2⟩ := ustarInv_spec d hd
  exact ⟨ustar_mod_three d hd, h2, h1⟩

end R11A

/-! ### Audit: axioms of the theorems of this file -/

#print axioms R11A.uStarDigit_lt
#print axioms R11A.e_step_mod
#print axioms R11A.e_congr_mod
#print axioms R11A.e_congr_pow
#print axioms R11A.e_congr_ge
#print axioms R11A.digits_stabilize
#print axioms R11A.uStarMod_lt
#print axioms R11A.uStarMod_digits
#print axioms R11A.uStarMod_coherent
#print axioms R11A.uStarMod_eq
#print axioms R11A.uStarMod_unit
#print axioms R11A.uStarMod_receipts
#print axioms R11A.mul_mod_right_cancel
#print axioms R11A.uStarMulDigit_lt
#print axioms R11A.uStarMulDigit_level
#print axioms R11A.uStarMulDigit_mod
#print axioms R11A.uStarMulDigit_head
#print axioms R11A.uStarMulDigit_zero
#print axioms R11A.ustar_eq_uStarMod
#print axioms R11A.ustar_coherent
#print axioms R11A.ustar_mod_three
#print axioms R11A.invSearch_succ
#print axioms R11A.mul_inv_unique
#print axioms R11A.invSearch_spec
#print axioms R11A.modInv_spec
#print axioms R11A.exists_add_mult_three
#print axioms R11A.unit_inverse_step
#print axioms R11A.unit_inverse_exists
#print axioms R11A.mul_inv_cancel
#print axioms R11A.ustarInv_spec
#print axioms R11A.ustar_head_receipts
