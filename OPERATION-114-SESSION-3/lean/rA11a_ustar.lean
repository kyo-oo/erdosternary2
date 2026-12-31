/-
rA11a_ustar.lean — SELECTOR ROUND r11a — THE u* SPINE OF THE MONOLITH IN CORE LEAN (Operation 114,
session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r5b_order`, `r6a_selector`,
`r7a_generator`, `r8c_omegatail`, `r9c_separation`, all of them earlier lane modules: the file name
`rA11a_ustar.lean` sorts after every round module of the lane, whereas `r11a_ustar.lean` sorts
before `r1a_roof.lean`).  No placeholders, no new axioms, no kernel-bypass tactics, no
`exponentiation.threshold` option.  Kernel evaluation (`decide`) only on closed constants with
exponents below the default threshold (`uStarMod 1 .. 5`, `ustar 1 .. 3`, `ustarInv 1 .. 3`,
`MsetList 1 = surv 2`, the counterexample of the refuted identification); the receipts
`uStarMod 6 = 664` and `uStarMod 7 = 664` are read through the modular arithmetic of the lane
(`R8C.e_mod_modPow`), so the kernel never forms a power with an exponent at or above the threshold.

This file ports `GSTUSTARSpine.lean` (Section 1: the digit stream; Section 2: the u*-multiple read;
Section 3: the anchor decomposition) and the static part of `GSTUSTARSocket.lean` (§1: `ustar`,
`ustar_coherent`, `modInv`, `ustarInv`, `ustar_head_receipts`; §2: `CantorSet`, `Mset`, `InStrata`,
`Mset_ncard`) to the lane.  Every proof body of the monolith is a placeholder; here every statement
is proved.  Sets are avoided: membership `c ∈ ({0, 1, 4} : Set Nat)` is written `c = 0 ∨ c = 1 ∨ c = 4`.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed (the monolith's `digit3 x p`).
The monolith's `lteCoeff s` is the cascade unit `e s = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)` of spine.lean
(`R8C.lteCoeff_eq`, there is no index shift).  The definitions below are written with `e`; each one
carries a dictionary theorem in the form of the monolith.

Part 1 — the digit stream:
  * `uStarDigit n = d n (e n)` (the monolith's `digit3 (lteCoeff n) n`), `uStarDigit_lt`;
  * `e_step_mod` (e (s + 1) ≡ e s mod 3 ^ (s + 1), the cube lift), `e_congr_mod`, `e_congr_pow`,
    `e_congr_ge` (the coherence of the cascade at every modulus);
  * `digits_stabilize` / `lteCoeff_digits_stabilize` (digit n of e L is uStarDigit n for every n ≤ L);
  * `uStarMod n = e n % 3 ^ n` (the monolith's `lteCoeff n % 3 ^ n`), `uStarMod_lt`,
    `uStarMod_digits`, `uStarMod_coherent`, `uStarMod_eq` (uStarMod n = e (n − 1) % 3 ^ n for n ≥ 1),
    `uStarMod_unit`, the receipts `uStarMod_receipts`, `uStarMod_receipts_seven`.
Part 2 — the u*-multiple read:
  * `uStarMulDigit n i = d i (n * e i)` (the monolith's `digit3 (n * lteCoeff i) i`),
    `uStarMulDigit_level` (level independence), `uStarMulDigit_mod` (the read through the
    truncation), `uStarMulDigit_head`, `uStarMulDigit_zero`.
Part 3 — the socket's inverse machinery:
  * `ustarL`, `ustar` (= uStarMod for s ≥ 1), `ustar_coherent`, `ustar_mod_three`;
  * `invSearch`, `modInv`, `modInv_spec`, `mul_inv_unique`, `unit_inverse_step`,
    `unit_inverse_exists`, `mul_inv_cancel`, `ustarInv`, `ustarInv_spec`,
    `ustar_head_receipts`.
Part 4 — the dictionary with the monolith (`R8C.digit3`, `R8C.lteCoeff`).
Part 5 — the anchor decomposition:
  * `deg`, `deg_receipts`, `deg_eq` (the function `R6A.deg`), `deg_spec`;
  * `CoveredAnchor`, `covered_iff` (the relation `R6A.CoveredAnchor`);
  * `v3_one_of_four` (the seam law: `v3 (m − 1) = 1` whenever `5 ≤ v3 (m − 4)`), `covered_tie_eq`;
  * `anchorOf`, `anchorOf_eq` (the selector `R6A.anchorOf`), `anchorOf_spec`,
    `anchorOf_deepest_covered`, `covered_anchor_decomposition`, `covered_anchor_unique`.
Part 6 — the static socket:
  * `CantorSet` (the predicate of the monolith; its list is `R7A.cleanList`), `MsetList`, `Mset`,
    `mem_MsetList_iff_image`, `MsetList_length`, `MsetList_nodup` (the census |M_d| = 2 ^ d
    without repetitions), `digit_mul_ustar`, `mem_MsetList_iff` (the clean-stream
    characterisation), `InStrata`, `in_strata_iff_clean`;
  * the relation with the survivor classes: `mem_surv_iff`, `mset_one_eq_surv_two`,
    `refuted_mem_Mset_iff_surv`, `shadow_core_in_strata`.
Part 7 — the head contact of the two trees: `pow4_mod_nine`, `head_contact`.

REFUTED FORM (exact arithmetic, smallest counterexample d = 2, j = 1).  "j % 3 ^ d ∈ Mset d ↔
j % 3 ^ d ∈ surv (d + 1)" is false from d = 2 on: `MsetList 2 = [0, 4, 3, 7]` and
`surv 3 = [0, 1, 3, 4]`; 1 is a survivor class of level 3 but not a member of M_2, and 7 is a
member of M_2 but not a survivor class.  The two sets have 2 ^ d members each and agree at
d ≤ 1 (`mset_one_eq_surv_two`).  The exact relation is that both are pullbacks of the same Cantor
list (`mem_MsetList_iff_image`, `mem_surv_iff`): M_d under the linear map `c ↦ u*⁻¹ c`, the
survivor classes under the clean quotient `r ↦ (4 ^ r − 1) / 3`.  `refuted_mem_Mset_iff_surv` is
the kernel evaluation of the counterexample.

Exact-arithmetic cross-check: `../scripts/r11a_check.py` (the u* statements on all n ≤ 12, the
anchor and socket statements on all 5 ≤ m < 20000, the strata on all levels d ≤ 8;
620132 MATCH, 0 MISMATCH).
-/

import spine
import quiet_tree
import r5b_order
import r6a_selector
import r7a_generator
import r8c_omegatail
import r9c_separation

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


/-! ### Part 4 — the dictionary with the monolith (`R8C.digit3`, `R8C.lteCoeff`) -/

/-- DICTIONARY (digit).  The monolith's `digit3 (lteCoeff n) n` is `uStarDigit n`. -/
theorem uStarDigit_monolith (n : Nat) : R8C.digit3 (R8C.lteCoeff n) n = uStarDigit n := by
  rw [R8C.lteCoeff_eq]
  rfl

/-- THE STABILISED READ, in the form of the monolith (the monolith's
`lteCoeff_digits_stabilize`): digit `n` of `lteCoeff L` is `uStarDigit n` for every `n ≤ L`. -/
theorem lteCoeff_digits_stabilize (L : Nat) :
    ∀ n : Nat, n ≤ L → R8C.digit3 (R8C.lteCoeff L) n = uStarDigit n := by
  intro n hn
  rw [R8C.lteCoeff_eq]
  exact digits_stabilize L n hn

/-- DICTIONARY (truncation).  The monolith's `lteCoeff n % 3 ^ n` is `uStarMod n`. -/
theorem uStarMod_monolith (n : Nat) : R8C.lteCoeff n % 3 ^ n = uStarMod n := by
  rw [R8C.lteCoeff_eq]
  rfl

/-- DICTIONARY (multiple read).  The monolith's `digit3 (n * lteCoeff i) i` is `uStarMulDigit n i`. -/
theorem uStarMulDigit_monolith (n i : Nat) : R8C.digit3 (n * R8C.lteCoeff i) i = uStarMulDigit n i := by
  rw [R8C.lteCoeff_eq]
  rfl

/-- DICTIONARY (ladder).  The monolith's `ustarL L = lteCoeff L` is the cascade unit `e L`. -/
theorem ustarL_eq (L : Nat) : ustarL L = R8C.lteCoeff L := (R8C.lteCoeff_eq L).symm

/-- THE MONOLITH'S LEVEL INDEPENDENCE, in its form: for `i ≤ L`, digit `i` of
`n * lteCoeff L` is `uStarMulDigit n i`. -/
theorem uStarMulDigit_level_monolith (n i L : Nat) (h : i ≤ L) :
    R8C.digit3 (n * R8C.lteCoeff L) i = uStarMulDigit n i := by
  rw [R8C.lteCoeff_eq]
  exact uStarMulDigit_level n i L h

/-- RECEIPTS at levels 6 and 7 (the monolith's `uStarMod 7 = 664`, `u* ≡ 664 [MOD 2187]`),
evaluated in the kernel through the modular arithmetic of the lane (`R8C.e_mod_modPow`). -/
theorem uStarMod_receipts_seven : uStarMod 6 = 664 ∧ uStarMod 7 = 664 := by
  rw [show uStarMod 7 = R8C.cutModB (3 ^ 7) 7 7 from R8C.e_mod_modPow 7 7 (by decide),
    show uStarMod 6 = R8C.cutModB (3 ^ 6) 6 6 from R8C.e_mod_modPow 6 6 (by decide)]
  decide

/-! ### Part 5 — the anchor decomposition: every m ≥ 5 is c + 3 ^ k * j -/

/-- THE PAID SCALE of an anchor `c` (the monolith's `deg`): the least `d` with `4 ^ c < 3 ^ (d + 1)`
on the anchor set — `deg 0 = 0`, `deg 1 = 1`, `deg 4 = 5`.  The catch-all arm is read only at
`c = 4`. -/
def deg : Nat → Nat
  | 0 => 0
  | 1 => 1
  | _ => 5

/-- The three scale receipts: `deg 0 = 0`, `deg 1 = 1` and `deg 4 = 5`. -/
theorem deg_receipts : deg 0 = 0 ∧ deg 1 = 1 ∧ deg 4 = 5 := ⟨rfl, rfl, rfl⟩

/-- `deg` is the function `R6A.deg` of the lane (at every natural number). -/
theorem deg_eq (c : Nat) : deg c = R6A.deg c := by
  cases c with
  | zero => rfl
  | succ c =>
    cases c with
    | zero => rfl
    | succ c => rfl

/-- THE `deg` SPEC.  On the anchor set, `deg c` is exactly the least scale above `4 ^ c`:
`4 ^ c < 3 ^ (deg c + 1)`, and `4 ^ c < 3 ^ (d + 1)` forces `deg c ≤ d`. -/
theorem deg_spec (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 4) :
    4 ^ c < 3 ^ (deg c + 1) ∧ ∀ d : Nat, 4 ^ c < 3 ^ (d + 1) → deg c ≤ d := by
  rcases hc with rfl | rfl | rfl
  · exact ⟨by decide, fun d _ => Nat.zero_le d⟩
  · refine ⟨by decide, ?_⟩
    intro d hd
    cases d with
    | zero => exact absurd hd (by decide)
    | succ d => exact Nat.le_add_left 1 d
  · refine ⟨by decide, ?_⟩
    intro d hd
    by_cases hd5 : 5 ≤ d
    · exact hd5
    · exfalso
      have hle : 3 ^ (d + 1) ≤ 3 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show (3 : Nat) ^ 5 = 243 from rfl] at hle
      have h4 : (4 : Nat) ^ 4 = 256 := rfl
      omega

/-- THE COVERED ANCHOR RELATION (the monolith's clauses of the decomposition): `m = c + 3 ^ k * j`
with an anchor `c ∈ {0, 1, 4}`, the exact scale `k = v3 (m − c)`, the paid scale reached
(`deg c ≤ k`) and `3 ∤ j`. -/
def CoveredAnchor (m c k j : Nat) : Prop :=
  m = c + 3 ^ k * j ∧ (c = 0 ∨ c = 1 ∨ c = 4) ∧ k = v3 (m - c) ∧ deg c ≤ k ∧ j % 3 ≠ 0

/-- `CoveredAnchor` is the relation `R6A.CoveredAnchor` of the lane. -/
theorem covered_iff (m c k j : Nat) : CoveredAnchor m c k j ↔ R6A.CoveredAnchor m c k j := by
  unfold CoveredAnchor R6A.CoveredAnchor
  rw [deg_eq]

/-- If `3 ∣ m − c` then `m` and `c` have the same residue modulo 3. -/
theorem mod_three_of_dvd (m c : Nat) (hmc : c ≤ m) (h : 3 ∣ m - c) : m % 3 = c % 3 := by
  have hm : m = (m - c) + c := by omega
  rw [hm, Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.zero_add, Nat.mod_mod]

/-- A positive valuation makes `3` divide the number. -/
theorem dvd_three_of_v3 (x : Nat) (hx : 0 < x) (h : 1 ≤ v3 x) : 3 ∣ x := by
  obtain ⟨hx1, -⟩ := v3_spec x hx
  have hd : (3 : Nat) ^ 1 ∣ 3 ^ v3 x := Nat.pow_dvd_pow 3 (by omega)
  have h3 : (3 : Nat) ^ 1 ∣ x := Nat.dvd_trans hd ⟨_, hx1⟩
  rwa [Nat.pow_one] at h3

/-- THE c = 1 STRATUM.  If `3 ∣ m − 1` then `m ≡ 1 [MOD 3]` and `v3 m = 0`. -/
theorem v3_m_zero_of_one (m : Nat) (hm : 1 ≤ m) (h : 3 ∣ m - 1) : v3 m = 0 := by
  have hd : 3 ∣ m - 1 := h
  have hmod : m % 3 = 1 := by
    rw [mod_three_of_dvd m 1 (by omega) hd] <;> decide
  exact v3_eq_zero_of_not_dvd hm
    (fun hdvd => by rw [Nat.mod_eq_zero_of_dvd hdvd] at hmod; exact absurd hmod (by decide))

/-- THE SEAM LAW.  If `5 ≤ v3 (m − 4)` (the c = 4 anchor is covered), then `v3 (m − 1) = 1`:
`m − 1 = (m − 4) + 3` with `3 ^ 5 ∣ m − 4`. -/
theorem v3_one_of_four (m : Nat) (hm : 5 ≤ m) (h : 5 ≤ v3 (m - 4)) : v3 (m - 1) = 1 := by
  have hpos : 0 < m - 4 := by omega
  obtain ⟨hx, -⟩ := v3_spec (m - 4) hpos
  have hd5 : (3 : Nat) ^ 5 ∣ m - 4 := Nat.dvd_trans (Nat.pow_dvd_pow 3 h) ⟨_, hx⟩
  obtain ⟨t, ht⟩ := hd5
  rw [show (3 : Nat) ^ 5 = 243 from rfl] at ht
  have hm1 : m - 1 = 3 * (81 * t + 1) := by omega
  have h1 : (3 : Nat) ^ 1 ∣ m - 1 := by
    refine ⟨81 * t + 1, ?_⟩
    rw [Nat.pow_one]
    omega
  have h2 : ¬ (3 : Nat) ^ 2 ∣ m - 1 := by
    rintro ⟨s, hs⟩
    rw [show (3 : Nat) ^ 2 = 9 from rfl] at hs
    have hA : (81 * t + 1) * 3 = 3 * (81 * t + 1) := by nring
    have hB : 3 * s * 3 = 9 * s := by nring
    have heq : (81 * t + 1) * 3 = 3 * s * 3 := by omega
    have hkey : 81 * t + 1 = 3 * s := Nat.eq_of_mul_eq_mul_right (by decide) heq
    have hmod1 : (81 * t + 1) % 3 = 1 :=
      calc (81 * t + 1) % 3 = (81 * t % 3 + 1 % 3) % 3 := Nat.add_mod (81 * t) 1 3
        _ = (0 + 1 % 3) % 3 := by
            rw [Nat.mod_eq_zero_of_dvd (show 3 ∣ 81 * t from ⟨27 * t, by nring⟩)]
        _ = 1 := by decide
    have hmod3 : 3 * s % 3 = 0 := Nat.mul_mod_right 3 s
    rw [hkey] at hmod1
    omega
  exact R5B.v3_of_dvd_not_dvd (by omega) h1 h2

/-- THE TIE LAW.  Two covered anchors with the same valuation of `m − c` coincide: at valuation 0
only `c = 0` is covered; at a positive valuation the anchors agree with `m` modulo 3, so the only
candidates are equal or `{1, 4}`, and the latter needs `v3 (m − 1) = v3 (m − 4) ≥ 5`, which the
seam law excludes. -/
theorem covered_tie_eq (m c c' : Nat) (hm : 5 ≤ m) (hc : c = 0 ∨ c = 1 ∨ c = 4)
    (hc' : c' = 0 ∨ c' = 1 ∨ c' = 4) (hkc : deg c ≤ v3 (m - c)) (hkc' : deg c' ≤ v3 (m - c'))
    (ht : v3 (m - c) = v3 (m - c')) : c = c' := by
  have hdegs : deg 0 = 0 ∧ deg 1 = 1 ∧ deg 4 = 5 := ⟨rfl, rfl, rfl⟩
  rcases Nat.eq_zero_or_pos (v3 (m - c)) with h0 | h1
  · have h0' : v3 (m - c') = 0 := by omega
    rw [h0] at hkc
    rw [h0'] at hkc'
    rcases hc with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;> omega
  · have hcm : c ≤ m := by rcases hc with rfl | rfl | rfl <;> omega
    have hcm' : c' ≤ m := by rcases hc' with rfl | rfl | rfl <;> omega
    have hd : 3 ∣ m - c := dvd_three_of_v3 (m - c) (by omega) h1
    have hd' : 3 ∣ m - c' := dvd_three_of_v3 (m - c') (by omega) (by omega)
    have hmod : c % 3 = c' % 3 := by
      rw [← mod_three_of_dvd m c hcm hd, ← mod_three_of_dvd m c' hcm' hd']
    rcases hc with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl
    · rfl
    · omega
    · omega
    · omega
    · rfl
    · exfalso
      have hseam := v3_one_of_four m hm (by omega)
      omega
    · omega
    · exfalso
      have hseam := v3_one_of_four m hm (by omega)
      omega
    · rfl

/-- THE COMPUTABLE ANCHOR (the monolith's `anchorOf`): `c = 4` when `v3 (m − 4)` reaches `deg 4`,
else `c = 1` when `v3 (m − 1)` reaches `deg 1`, else `c = 0`. -/
def anchorOf (m : Nat) : Nat :=
  if deg 4 ≤ v3 (m - 4) then 4
  else if deg 1 ≤ v3 (m - 1) then 1
  else 0

/-- `anchorOf` is the selector `R6A.anchorOf` of the lane. -/
theorem anchorOf_eq (m : Nat) : anchorOf m = R6A.anchorOf m := by
  unfold anchorOf R6A.anchorOf
  rw [deg_eq 4, deg_eq 1]

/-- THE SELECTOR SPEC.  `anchorOf m` is an anchor, clears its `deg`, and exhibits the
decomposition's `j` with `3 ∤ j`. -/
theorem anchorOf_spec (m : Nat) (hm : 5 ≤ m) :
    (anchorOf m = 0 ∨ anchorOf m = 1 ∨ anchorOf m = 4) ∧ deg (anchorOf m) ≤ v3 (m - anchorOf m) ∧
      ∃ j : Nat, m = anchorOf m + 3 ^ (v3 (m - anchorOf m)) * j ∧ j % 3 ≠ 0 := by
  obtain ⟨hmem, hcov⟩ := R6A.anchorOf_spec m hm
  rw [← anchorOf_eq m] at hmem hcov
  obtain ⟨-, -, -, hdeg, hj⟩ := (covered_iff m _ _ _).mp hcov
  exact ⟨hmem, hdeg, _, hcov.1, hj⟩

/-- THE SELECTOR IS THE DEEPEST COVERED ANCHOR.  `anchorOf m` lands in the anchor set, clears its
`deg`, and dominates every covered rival: `v3 (m − c') ≤ v3 (m − anchorOf m)` for every covered
anchor `c'`. -/
theorem anchorOf_deepest_covered (m : Nat) (hm : 5 ≤ m) :
    (anchorOf m = 0 ∨ anchorOf m = 1 ∨ anchorOf m = 4) ∧
      deg (anchorOf m) ≤ v3 (m - anchorOf m) ∧
      ∀ c' : Nat, (c' = 0 ∨ c' = 1 ∨ c' = 4) → deg c' ≤ v3 (m - c') →
        v3 (m - c') ≤ v3 (m - anchorOf m) := by
  have hdegs : deg 0 = 0 ∧ deg 1 = 1 ∧ deg 4 = 5 := ⟨rfl, rfl, rfl⟩
  by_cases h4 : deg 4 ≤ v3 (m - 4)
  · have ha : anchorOf m = 4 := by unfold anchorOf; rw [if_pos h4]
    have h14 : v3 (m - 1) = 1 := v3_one_of_four m hm h4
    have h0 : v3 (m - 0) = 0 :=
      v3_m_zero_of_one m (by omega) (dvd_three_of_v3 (m - 1) (by omega) (by omega))
    rw [ha]
    refine ⟨Or.inr (Or.inr rfl), h4, ?_⟩
    intro c' hc' hcov'
    rcases hc' with rfl | rfl | rfl
    · omega
    · omega
    · omega
  · by_cases h1 : deg 1 ≤ v3 (m - 1)
    · have ha : anchorOf m = 1 := by unfold anchorOf; rw [if_neg h4, if_pos h1]
      have h0 : v3 (m - 0) = 0 :=
        v3_m_zero_of_one m (by omega) (dvd_three_of_v3 (m - 1) (by omega) h1)
      rw [ha]
      refine ⟨Or.inr (Or.inl rfl), h1, ?_⟩
      intro c' hc' hcov'
      rcases hc' with rfl | rfl | rfl
      · omega
      · omega
      · exact absurd hcov' h4
    · have ha : anchorOf m = 0 := by unfold anchorOf; rw [if_neg h4, if_neg h1]
      rw [ha]
      refine ⟨Or.inl rfl, Nat.zero_le _, ?_⟩
      intro c' hc' hcov'
      rcases hc' with rfl | rfl | rfl
      · omega
      · exact absurd hcov' h1
      · exfalso
        have h14 := v3_one_of_four m hm hcov'
        apply h1
        show (1 : Nat) ≤ v3 (m - 1)
        omega

/-- THE COVERED ANCHOR DECOMPOSITION (the monolith's statement).  Every `m ≥ 5` writes
`m = c + 3 ^ k * j` with the anchor chosen by the three-way covered priority — `c = 4` when
`deg 4 ≤ v3 (m − 4)`, else `c = 1` when `deg 1 ≤ v3 (m − 1)`, else `c = 0` — with
`k = v3 (m − c) ≥ deg c` and `3 ∤ j`. -/
theorem covered_anchor_decomposition (m : Nat) (hm : 5 ≤ m) :
    ∃ c k j : Nat, (c = 0 ∨ c = 1 ∨ c = 4) ∧ m = c + 3 ^ k * j ∧
      k = v3 (m - c) ∧ deg c ≤ k ∧ j % 3 ≠ 0 ∧
      ((deg 4 ≤ v3 (m - 4) ∧ c = 4) ∨
       (v3 (m - 4) < deg 4 ∧ deg 1 ≤ v3 (m - 1) ∧ c = 1) ∨
       (v3 (m - 4) < deg 4 ∧ v3 (m - 1) < deg 1 ∧ c = 0)) := by
  obtain ⟨hmem, hcov, j, hj, hj3⟩ := anchorOf_spec m hm
  refine ⟨anchorOf m, v3 (m - anchorOf m), j, hmem, hj, rfl, hcov, hj3, ?_⟩
  by_cases h4 : deg 4 ≤ v3 (m - 4)
  · refine Or.inl ⟨h4, ?_⟩
    unfold anchorOf
    rw [if_pos h4]
  · by_cases h1 : deg 1 ≤ v3 (m - 1)
    · refine Or.inr (Or.inl ⟨by omega, h1, ?_⟩)
      unfold anchorOf
      rw [if_neg h4, if_pos h1]
    · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
      unfold anchorOf
      rw [if_neg h4, if_neg h1]

/-- THE DEEPEST COVERED ANCHOR PREDICATE: `c` is an anchor, it is covered (`deg c ≤ v3 (m − c)`)
and it dominates every covered anchor. -/
def IsDeepestCovered (m c : Nat) : Prop :=
  (c = 0 ∨ c = 1 ∨ c = 4) ∧ deg c ≤ v3 (m - c) ∧
    ∀ c' : Nat, (c' = 0 ∨ c' = 1 ∨ c' = 4) → deg c' ≤ v3 (m - c') → v3 (m - c') ≤ v3 (m - c)

/-- THE COVERED ANCHOR, UNIQUE (the monolith's `∃! c, ...`, written as existence and uniqueness;
core Lean has no `∃!` notation).  The deepest paid point among `{0, 1, 4}` is single, read on the
covered strata: the maximum of `v3 (m − c)` over the covered anchors `deg c ≤ v3 (m − c)` is
attained exactly once. -/
theorem covered_anchor_unique (m : Nat) (hm : 5 ≤ m) :
    ∃ c : Nat, IsDeepestCovered m c ∧ ∀ c' : Nat, IsDeepestCovered m c' → c' = c := by
  have hA : IsDeepestCovered m (anchorOf m) := anchorOf_deepest_covered m hm
  refine ⟨anchorOf m, hA, ?_⟩
  rintro c ⟨hc, hcov, hmax⟩
  have h1 := hA.2.2 c hc hcov
  have h2 := hmax (anchorOf m) hA.1 hA.2.1
  exact covered_tie_eq m c (anchorOf m) hm hc hA.1 hcov hA.2.1 (by omega)

/-! ### Part 6 — the static socket: the Cantor list, the shifted set and the strata -/

/-- The Cantor predicate at level `d` (the monolith's `CantorSet d`): below `3 ^ d` with every
digit `0 .. d − 1` at most 1. -/
def CantorSet (n x : Nat) : Prop := x < 3 ^ n ∧ ∀ p : Nat, p < n → d p x ≤ 1

/-- The Cantor predicate is the clean list of the lane. -/
theorem cantorSet_iff (d x : Nat) : CantorSet d x ↔ x ∈ R7A.cleanList d := by
  unfold CantorSet
  rw [R7A.cleanList_mem_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun q hq => by have := h2 q hq; omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun q hq => by have hne := h2 q hq; have hlt := digit_lt q x; omega⟩

/-- The shifted Cantor list at level `d` (the monolith's `Mset d` as a list):
`M_d = u*⁻¹ · Cantor_d` modulo `3 ^ d`. -/
def MsetList (d : Nat) : List Nat :=
  (R7A.cleanList d).map (fun c => (ustarInv d * c) % 3 ^ d)

/-- Membership in the shifted Cantor set (the monolith's `Mset d`). -/
def Mset (d j : Nat) : Prop := j ∈ MsetList d

/-- `Mset d` is membership in the list `MsetList d`. -/
theorem Mset_eq (d j : Nat) : Mset d j ↔ j ∈ MsetList d := Iff.rfl

/-- THE IMAGE FORM of membership (the monolith's definition of `Mset`): `j ∈ Mset d` iff `j` is
the residue of `ustarInv d * c` for a Cantor number `c`. -/
theorem mem_MsetList_iff_image (d j : Nat) :
    j ∈ MsetList d ↔ ∃ c : Nat, CantorSet d c ∧ j = (ustarInv d * c) % 3 ^ d := by
  unfold MsetList
  constructor
  · intro h
    obtain ⟨c, hc, hj⟩ := List.mem_map.mp h
    have hj' : (ustarInv d * c) % 3 ^ d = j := hj
    exact ⟨c, (cantorSet_iff d c).mpr hc, hj'.symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact List.mem_map.mpr ⟨c, (cantorSet_iff d c).mp hc, rfl⟩

/-- THE CENSUS: `Mset d` has `2 ^ d` members. -/
theorem MsetList_length (d : Nat) : (MsetList d).length = 2 ^ d := by
  unfold MsetList
  rw [List.length_map, R7A.cleanList_length]

theorem MsetList_zero : MsetList 0 = [0] := by decide

/-- THE CENSUS WITHOUT REPETITIONS: `Mset d` has `2 ^ d` distinct members (the shift by the unit
`u*⁻¹` is injective modulo `3 ^ d`). -/
theorem MsetList_nodup (d : Nat) : (MsetList d).Nodup := by
  cases d with
  | zero => rw [MsetList_zero] <;> decide
  | succ d =>
    unfold MsetList
    refine nodup_map_of_inj _ _ (R7A.cleanList_nodup (d + 1)) ?_
    intro a ha b hb hab
    have hab' : (ustarInv (d + 1) * a) % 3 ^ (d + 1) = (ustarInv (d + 1) * b) % 3 ^ (d + 1) := hab
    obtain ⟨haM, -⟩ := R7A.cleanList_bound (d + 1) a ha
    obtain ⟨hbM, -⟩ := R7A.cleanList_bound (d + 1) b hb
    have hinv := (ustarInv_spec (d + 1) (by omega)).2
    have key : ustar (d + 1) * (ustarInv (d + 1) * a) % 3 ^ (d + 1)
        = ustar (d + 1) * (ustarInv (d + 1) * b) % 3 ^ (d + 1) := by
      rw [← mul_mod_right_cancel (ustar (d + 1)) (ustarInv (d + 1) * a) (3 ^ (d + 1)), hab',
        mul_mod_right_cancel (ustar (d + 1)) (ustarInv (d + 1) * b) (3 ^ (d + 1))]
    rw [mul_inv_cancel _ _ _ _ hinv, mul_inv_cancel _ _ _ _ hinv,
      Nat.mod_eq_of_lt haM, Nat.mod_eq_of_lt hbM] at key
    exact key

/-- DIGIT `i` OF `ustar d * j`.  For `i < d` (with `d ≥ 1`) it is the u*-multiple digit
`uStarMulDigit j i`: only `u* mod 3 ^ (i + 1)` enters (the monolith's `udigit`). -/
theorem digit_mul_ustar (n i j : Nat) (hn : 1 ≤ n) (hi : i < n) :
    d i (ustar n * j) = uStarMulDigit j i := by
  have hmod : ustar n % 3 ^ (i + 1) = e i % 3 ^ (i + 1) := by
    unfold ustar ustarL
    have hdvd : 3 ^ (i + 1) ∣ 3 ^ n := Nat.pow_dvd_pow 3 (by omega)
    rw [Nat.mod_mod_of_dvd (e (n - 1)) hdvd]
    exact e_congr_mod i (n - 1) (by omega)
  unfold uStarMulDigit
  refine digit_eq_of_mod (k := i + 1) (p := i) (Nat.le_refl _) ?_
  rw [Nat.mul_mod, Nat.mul_mod, hmod]
  exact congrArg (fun x => x % 3 ^ (i + 1)) (by nring)

/-- THE CLEAN-STREAM CHARACTERISATION OF `Mset d` (with `d ≥ 1`): the residue of `j` modulo
`3 ^ d` lies in `Mset d` iff every digit `i < d` of the u*-multiple `j * u*` is a Cantor digit. -/
theorem mem_MsetList_iff (n : Nat) (hn : 1 ≤ n) (j : Nat) :
    j % 3 ^ n ∈ MsetList n ↔ ∀ i : Nat, i < n → uStarMulDigit j i ≤ 1 := by
  constructor
  · intro hmem
    unfold MsetList at hmem
    obtain ⟨c, hc, hjc⟩ := List.mem_map.mp hmem
    have hjc' : (ustarInv n * c) % 3 ^ n = j % 3 ^ n := hjc
    have hcb := R7A.cleanList_bound n c hc
    have h1 : ustar n * (j % 3 ^ n) % 3 ^ n = c := by
      rw [← hjc', mul_mod_right_cancel, mul_inv_cancel _ _ _ _ (ustarInv_spec n hn).2,
        Nat.mod_eq_of_lt hcb.1]
    intro i hi
    have h2 : d i (ustar n * j) = d i c := by
      refine digit_eq_of_mod (k := n) (p := i) (by omega) ?_
      rw [← mul_mod_right_cancel (ustar n) j (3 ^ n), h1, Nat.mod_eq_of_lt hcb.1]
    rw [← digit_mul_ustar n i j hn hi, h2]
    have hne := hcb.2 i hi
    have hlt := digit_lt i c
    omega
  · intro h
    refine List.mem_map.mpr ⟨ustar n * j % 3 ^ n, ?_, ?_⟩
    · refine (R7A.cleanList_mem_iff n _).mpr ⟨Nat.mod_lt _ (three_pow_pos n), ?_⟩
      intro q hq
      rw [digit_eq_of_mod (k := n) (p := q) (by omega) (Nat.mod_mod (ustar n * j) (3 ^ n)),
        digit_mul_ustar n q j hn hq]
      have hle := h q hq
      have hlt := digit_lt q (uStarMulDigit j q)
      omega
    · show (ustarInv n * (ustar n * j % 3 ^ n)) % 3 ^ n = j % 3 ^ n
      have hinv := (ustarInv_spec n hn).2
      have hcomm : ustarInv n * (ustar n * j) % 3 ^ n = ustar n * (ustarInv n * j) % 3 ^ n := by
        calc ustarInv n * (ustar n * j) % 3 ^ n = (ustarInv n * ustar n * j) % 3 ^ n :=
            congrArg (fun x => x % 3 ^ n) (by nring)
          _ = (ustar n * ustarInv n * j) % 3 ^ n := by rw [Nat.mul_comm (ustarInv n) (ustar n)]
          _ = ustar n * (ustarInv n * j) % 3 ^ n := congrArg (fun x => x % 3 ^ n) (by nring)
      have key : ustarInv n * (ustar n * j) % 3 ^ n = j % 3 ^ n := by
        rw [hcomm]
        exact mul_inv_cancel _ _ _ _ hinv
      rw [mul_mod_right_cancel, key]

/-- The strata ride (the monolith's `InStrata`): every level-`w` residue of `j` lies in `Mset w`. -/
def InStrata (j : Nat) : Prop := ∀ w : Nat, j % 3 ^ w ∈ MsetList w

/-- THE STRATA RIDE IS THE CLEAN STREAM (the monolith's `in_strata_iff_clean`): `j` rides iff no
digit of `j * u*` is 2. -/
theorem in_strata_iff_clean (j : Nat) : InStrata j ↔ ∀ w : Nat, uStarMulDigit j w ≠ 2 := by
  constructor
  · intro h w
    have hle := (mem_MsetList_iff (w + 1) (by omega) j).mp (h (w + 1)) w (by omega)
    have hlt := uStarMulDigit_lt j w
    omega
  · intro h w
    by_cases hw : 1 ≤ w
    · exact (mem_MsetList_iff w hw j).mpr
        (fun i hi => by have hne := h i; have hlt := uStarMulDigit_lt j i; omega)
    · have h0 : w = 0 := by omega
      subst h0
      rw [MsetList_zero, List.mem_singleton, Nat.pow_zero, Nat.mod_one]

/-- THE SURVIVOR CLASSES ARE A PULLBACK OF THE SAME CANTOR LIST.  For `r < 3 ^ d`: `r` survives
level `d + 1` iff its clean quotient `(4 ^ r − 1) / 3` is a Cantor number at level `d`
(the rows 1 .. d of `4 ^ r` are the digits 0 .. d − 1 of the quotient). -/
theorem mem_surv_iff (n r : Nat) (hr : r < 3 ^ n) :
    r ∈ surv (n + 1) ↔ CantorSet n ((4 ^ r - 1) / 3 % 3 ^ n) := by
  have hmod : ∀ p : Nat, p < n → d p ((4 ^ r - 1) / 3 % 3 ^ n) = d p ((4 ^ r - 1) / 3) := by
    intro p hp
    exact digit_eq_of_mod (k := n) (p := p) (by omega) (Nat.mod_mod ((4 ^ r - 1) / 3) (3 ^ n))
  have hrow : ∀ p : Nat, d (p + 1) (4 ^ r) = d p ((4 ^ r - 1) / 3) := fun p => R9C.digit3_pow4_succ r p
  unfold CantorSet
  constructor
  · intro hs
    have hq : quietN (n + 1) r := ((surv_mem n r).mp hs).2
    refine ⟨Nat.mod_lt _ (three_pow_pos n), ?_⟩
    intro p hp
    have hne : d (p + 1) (4 ^ r) ≠ 2 := hq (p + 1) (by omega)
    rw [hrow p, ← hmod p hp] at hne
    have hlt := digit_lt p ((4 ^ r - 1) / 3 % 3 ^ n)
    omega
  · rintro ⟨-, hc⟩
    refine (surv_mem n r).mpr ⟨hr, ?_⟩
    intro q hq
    cases q with
    | zero => rw [digit_zero_pow4] <;> decide
    | succ p =>
        have hle := hc p (by omega)
        have hlt := digit_lt p ((4 ^ r - 1) / 3 % 3 ^ n)
        rw [hrow p, ← hmod p (by omega)]
        omega

/-- THE LEVEL-1 AGREEMENT: `Mset 1` is the survivor list of level 2, `[0, 1]`. -/
theorem mset_one_eq_surv_two : MsetList 1 = surv 2 := by decide

/-- REFUTED IDENTIFICATION.  "`j % 3 ^ d ∈ Mset d ↔ j % 3 ^ d ∈ surv (d + 1)` for every `d, j`" is
false: at `d = 2` the class `1` survives level 3 (`4 ^ 1 = 11₃`) but `1 ∉ Mset 2 = [0, 4, 3, 7]`
(`u* · 1 ≡ 7 [MOD 9]`), the smallest counterexample. -/
theorem refuted_mem_Mset_iff_surv :
    ¬ (∀ (d j : Nat), j % 3 ^ d ∈ MsetList d ↔ j % 3 ^ d ∈ surv (d + 1)) := by
  intro h
  have h2 := h 2 1
  have hl : ¬ ((1 : Nat) % 3 ^ 2 ∈ MsetList 2) := by decide
  have hr : (1 : Nat) % 3 ^ 2 ∈ surv 3 := by decide
  exact hl (h2.mpr hr)

/-- THE BRIDGE FROM THE SPINE TO THE STRATA.  If `m = c + 3 ^ k * j` is a covered anchor
decomposition and the rows `k + 1 .. 2 k + 1` of `4 ^ m` carry no digit 2, then the core
`j * 4 ^ c` rides the strata at level `k + 1` (rows `k + 1 .. 2 k + 1` of `4 ^ m` are the digits
`0 .. k` of `j * 4 ^ c * u*`, `theorem_I'` of the lane). -/
theorem shadow_core_in_strata (m c k j : Nat) (hcov : CoveredAnchor m c k j)
    (hwin : ∀ i : Nat, i ≤ k → d (k + 1 + i) (4 ^ m) ≠ 2) :
    j * 4 ^ c % 3 ^ (k + 1) ∈ MsetList (k + 1) := by
  obtain ⟨heq, hanch, -, hdeg, -⟩ := hcov
  have hdegs := (deg_spec c hanch).1
  have hlt : 4 ^ c < 3 ^ (k + 1) := by
    have hle : 3 ^ (deg c + 1) ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [mem_MsetList_iff (k + 1) (by omega) (j * 4 ^ c)]
  intro i hi
  have hik : i ≤ k := by omega
  have hrow := theorem_I' c j k i hlt hik
  rw [heq] at hwin
  have hlev : d i (4 ^ c * j * e k) = uStarMulDigit (4 ^ c * j) i :=
    uStarMulDigit_level (4 ^ c * j) i k hik
  have hne : uStarMulDigit (4 ^ c * j) i ≠ 2 := by
    rw [← hlev, ← hrow]
    exact hwin i hik
  rw [Nat.mul_comm (j : Nat) (4 ^ c)]
  have hlt3 := uStarMulDigit_lt (4 ^ c * j) i
  omega

/-- THE BRIDGE FOR A SHADOW.  If `m` is a shadow with the covered anchor decomposition
`m = c + 3 ^ k * j`, the core `j * 4 ^ c` rides the strata at level `k + 1`. -/
theorem shadow_core_in_strata_of_shadow (m c k j : Nat) (hcov : CoveredAnchor m c k j)
    (hsh : R4D.Shadow m) : j * 4 ^ c % 3 ^ (k + 1) ∈ MsetList (k + 1) :=
  shadow_core_in_strata m c k j hcov (fun i _ => hsh _)

/-! ### Part 7 — the head contact of the two trees -/

/-- 4 ^ m modulo 9 depends only on `m` modulo 3: `4 ^ m % 9 = 1 + 3 * (m % 3)`. -/
theorem pow4_mod_nine (m : Nat) : 4 ^ m % 9 = 1 + 3 * (m % 3) := by
  have h1 : m % 3 + 3 * (m / 3) = m := by
    have := Nat.div_add_mod m 3
    omega
  have h2 := R5B.four_pow_mod_period_mul (m % 3) 1 (m / 3)
  rw [Nat.pow_one, h1, show (3 : Nat) ^ (1 + 1) = 9 from rfl] at h2
  rw [h2]
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
    have := Nat.mod_lt m (show (3 : Nat) > 0 from by decide)
    omega
  rcases hm with h | h | h
  · rw [h] <;> decide
  · rw [h] <;> decide
  · rw [h] <;> decide

/-- HEAD CONTACT (the monolith's `head_contact`): row 1 of `4 ^ m` is digit 0 of the u*-multiple
`m * u*`, namely `m % 3`. -/
theorem head_contact (m : Nat) : d 1 (4 ^ m) = uStarMulDigit m 0 := by
  have hr : m % 3 < 3 := Nat.mod_lt _ (by decide)
  have h := pow4_mod_nine m
  have hkey : (4 ^ m) % 3 ^ 2 = (1 + 3 * (m % 3)) % 3 ^ 2 := by
    rw [show (3 : Nat) ^ 2 = 9 from rfl, h, Nat.mod_eq_of_lt (show 1 + 3 * (m % 3) < 9 by omega)]
  have h1 : d 1 (4 ^ m) = d 1 (1 + 3 * (m % 3)) := digit_eq_of_mod (k := 2) (p := 1) (by omega) hkey
  rw [h1, uStarMulDigit_head]
  unfold d
  rw [show (3 : Nat) ^ 1 = 3 from rfl]
  rw [show 1 + 3 * (m % 3) = 1 + (m % 3) * 3 from by nring]
  rw [Nat.add_mul_div_left 1 (m % 3) (by decide)]
  rw [Nat.div_eq_of_lt (show (1 : Nat) < 3 from by decide)]
  rw [Nat.zero_add, Nat.mod_eq_of_lt hr]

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
#print axioms R11A.uStarDigit_monolith
#print axioms R11A.lteCoeff_digits_stabilize
#print axioms R11A.uStarMod_monolith
#print axioms R11A.uStarMulDigit_monolith
#print axioms R11A.ustarL_eq
#print axioms R11A.uStarMulDigit_level_monolith
#print axioms R11A.uStarMod_receipts_seven
#print axioms R11A.deg_receipts
#print axioms R11A.deg_eq
#print axioms R11A.deg_spec
#print axioms R11A.covered_iff
#print axioms R11A.mod_three_of_dvd
#print axioms R11A.dvd_three_of_v3
#print axioms R11A.v3_m_zero_of_one
#print axioms R11A.v3_one_of_four
#print axioms R11A.covered_tie_eq
#print axioms R11A.anchorOf_eq
#print axioms R11A.anchorOf_spec
#print axioms R11A.anchorOf_deepest_covered
#print axioms R11A.covered_anchor_decomposition
#print axioms R11A.covered_anchor_unique
#print axioms R11A.cantorSet_iff
#print axioms R11A.Mset_eq
#print axioms R11A.mem_MsetList_iff_image
#print axioms R11A.MsetList_length
#print axioms R11A.MsetList_zero
#print axioms R11A.MsetList_nodup
#print axioms R11A.digit_mul_ustar
#print axioms R11A.mem_MsetList_iff
#print axioms R11A.in_strata_iff_clean
#print axioms R11A.mem_surv_iff
#print axioms R11A.mset_one_eq_surv_two
#print axioms R11A.refuted_mem_Mset_iff_surv
#print axioms R11A.shadow_core_in_strata
#print axioms R11A.shadow_core_in_strata_of_shadow
#print axioms R11A.pow4_mod_nine
#print axioms R11A.head_contact
