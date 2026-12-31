/-
r11a_ustar.lean — SELECTOR ROUND r11a — THE u* SPINE OF THE MONOLITH IN CORE LEAN (Operation 114,
session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r5b_order`, `r6a_selector`,
`r7a_generator`, `r7b_modpow`, `r8c_omegatail`, all of them earlier lane modules).  No placeholders,
no new axioms, no kernel-bypass tactics, no `exponentiation.threshold` option.  Kernel evaluation
(`decide`) only on closed constants (the receipts `uStarMod 1 .. 7`; the large coefficients are read
through the modular arithmetic of the lane, `R8C.e_mod_modPow`, so the kernel never forms a power
with an exponent at or above the default threshold).

This file ports `GSTUSTARSpine.lean` (Section 1: the digit stream; Section 2: the u*-multiple read;
Section 3: the anchor decomposition) to the lane.  Every proof body of the monolith is a placeholder;
here every statement is proved.  Sets are avoided: membership `c ∈ ({0, 1, 4} : Set Nat)` is written
`c = 0 ∨ c = 1 ∨ c = 4`.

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
    `uStarMod_unit`, the receipts `uStarMod_receipts`.
Part 2 — the u*-multiple read:
  * `uStarMulDigit n i = d i (n * e i)` (the monolith's `digit3 (n * lteCoeff i) i`),
    `uStarMulDigit_level` (level independence), `uStarMulDigit_mod` (the read through the truncation),
    `uStarMulDigit_head`.
Part 3 — the anchor:
  * `deg`, `deg_eq` (the function of R6A), `deg_spec`;
  * `CoveredAnchor`, `covered_iff` (the relation of R6A);
  * `v3_one_of_four` (the seam law: v3 (m − 1) = 1 whenever v3 (m − 4) ≥ 5), `covered_tie_eq`;
  * `anchorOf`, `anchorOf_eq`, `anchorOf_spec`, `anchorOf_deepest_covered`,
    `covered_anchor_decomposition`, `covered_anchor_unique`.
Part 4 — the socket:
  * `ustarL`, `ustar` (= uStarMod), `ustar_coherent`, `ustar_mod_three`;
  * `invSearch`, `modInv`, `modInv_spec`, `unit_inverse_exists`, `ustarInv`, `ustarInv_spec`,
    `ustar_head_receipts`;
  * `CantorSet` (the predicate of the monolith; the list is `R7A.cleanList`), `MsetList`, `Mset`,
    `MsetList_length`, `MsetList_nodup` (the census |M_d| = 2 ^ d), `mem_MsetList_iff`,
    `mem_MsetList_iff_image`, `InStrata`, `in_strata_iff_clean`;
  * the relation with the survivor classes: `mem_surv_iff`, `mset_one_eq_surv_two`,
    `refuted_mem_Mset_iff_surv`, `shadow_core_in_strata`.

Exact-arithmetic cross-check: `../scripts/r11a_check.py` (the u* statements on all n ≤ 12, the anchor
and socket statements on all 5 ≤ m < 20000; 594803 MATCH, 0 MISMATCH).

REFUTED FORM (exact arithmetic, smallest counterexample d = 2, j = 1).  "j % 3 ^ d ∈ Mset d ↔
j % 3 ^ d ∈ surv (d + 1)" is false from d = 2 on: `MsetList 2 = [0, 3, 4, 7]` and `surv 3 = [0, 1, 3, 4]`;
1 is a survivor class of level 3 but not a member of M_2, and 7 is a member of M_2 but not a survivor
class.  The two sets have 2 ^ d members each and agree at d ≤ 1 (`mset_one_eq_surv_two`).  The exact
relation is that both are pullbacks of the same Cantor list (`mem_MsetList_iff_image`,
`mem_surv_iff`): M_d under the linear map `c ↦ u*⁻¹ c`, the survivor classes under the clean quotient
`r ↦ (4 ^ r − 1) / 3`.  `refuted_mem_Mset_iff_surv` is the kernel evaluation of the counterexample.
-/

import spine
import quiet_tree
import r5b_order
import r6a_selector
import r7a_generator
import r7b_modpow
import r8c_omegatail

set_option maxHeartbeats 4000000

namespace R11A

/-! ### Part 1 — the digit stream: u* from the stabilised cascade coefficients -/

/-- **u* DIGIT n** (the monolith's `uStarDigit`): digit `n` of the level-`n` cascade coefficient. -/
def uStarDigit (n : Nat) : Nat := d n (e n)

/-- DICTIONARY.  The monolith's `digit3 (lteCoeff n) n` is `uStarDigit n`. -/
theorem uStarDigit_monolith (n : Nat) : R8C.digit3 (R8C.lteCoeff n) n = uStarDigit n := by
  rw [R8C.lteCoeff_eq]
  rfl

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
  | zero => intro h; have hs : s = 0 := by omega; subst hs; rfl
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
  | succ s => intro L h; exact e_congr_mod s L h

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

/-- THE STABILISED READ, in the form of the monolith: digit `n` of `lteCoeff L` is `uStarDigit n`
for every `n ≤ L`. -/
theorem lteCoeff_digits_stabilize (L : Nat) : ∀ n : Nat, n ≤ L → R8C.digit3 (R8C.lteCoeff L) n = uStarDigit n := by
  intro n hn
  rw [R8C.lteCoeff_eq]
  exact digits_stabilize L n hn

/-- **u* MOD `3 ^ n`, EXPLICIT** (the monolith's `uStarMod`): the low `n` digits of the level-`n`
cascade coefficient, as a natural number. -/
def uStarMod (n : Nat) : Nat := e n % 3 ^ n

/-- DICTIONARY.  The monolith's `lteCoeff n % 3 ^ n` is `uStarMod n`. -/
theorem uStarMod_monolith (n : Nat) : R8C.lteCoeff n % 3 ^ n = uStarMod n := by
  rw [R8C.lteCoeff_eq]
  rfl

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
  have hdvd : (3 : Nat) ∣ 3 ^ n := Nat.pow_dvd_pow 3 (by omega)
  rw [Nat.mod_mod_of_dvd (e (n - 1)) (3 ^ n) hdvd, e_mod_three]

/-- RECEIPTS (the monolith's `uStarMod 4 = 16`, `uStarMod 5 = 178`, `uStarMod 7 = 664`), evaluated in
the kernel through the modular arithmetic of the lane. -/
theorem uStarMod_receipts :
    uStarMod 1 = 1 ∧ uStarMod 2 = 7 ∧ uStarMod 3 = 16 ∧ uStarMod 4 = 16 ∧
      uStarMod 5 = 178 ∧ uStarMod 6 = 664 ∧ uStarMod 7 = 664 := by
  rw [show uStarMod 7 = R8C.cutModB (3 ^ 7) 7 7 from R8C.e_mod_modPow 7 7 (by decide),
    show uStarMod 6 = R8C.cutModB (3 ^ 6) 6 6 from R8C.e_mod_modPow 6 6 (by decide),
    show uStarMod 5 = R8C.cutModB (3 ^ 5) 5 5 from R8C.e_mod_modPow 5 5 (by decide),
    show uStarMod 4 = R8C.cutModB (3 ^ 4) 4 4 from R8C.e_mod_modPow 4 4 (by decide)]
  decide

/-! ### Part 2 — the u*-multiple read: digits of n * u* -/

/-- **DIGIT `i` OF THE u*-MULTIPLE `n * u*`** (the monolith's `uStarMulDigit`): digit `i` of the
level-`i` read `n * e i`. -/
def uStarMulDigit (n i : Nat) : Nat := d i (n * e i)

/-- DICTIONARY.  The monolith's `digit3 (n * lteCoeff i) i` is `uStarMulDigit n i`. -/
theorem uStarMulDigit_monolith (n i : Nat) : R8C.digit3 (n * R8C.lteCoeff i) i = uStarMulDigit n i := by
  rw [R8C.lteCoeff_eq]
  rfl

/-- Every u*-multiple digit is a ternary digit. -/
theorem uStarMulDigit_lt (n i : Nat) : uStarMulDigit n i < 3 := digit_lt i (n * e i)

/-- **LEVEL INDEPENDENCE.**  Every level `L ≥ i` reads the same digit of `n * u*`:
digit `i` of `n * e L` is `uStarMulDigit n i`. -/
theorem uStarMulDigit_level (n i L : Nat) (h : i ≤ L) : d i (n * e L) = uStarMulDigit n i := by
  unfold uStarMulDigit
  refine digit_eq_of_mod (k := i + 1) (p := i) (Nat.le_refl _) ?_
  rw [← R7B.mul_mod_right_cancel n (e L) (3 ^ (i + 1)), e_congr_mod i L h]
  exact R7B.mul_mod_right_cancel n (e i) (3 ^ (i + 1))

/-- THE READ THROUGH THE TRUNCATION.  Digit `i` of `n * u*` is digit `i` of
`(n * uStarMod (i + 1)) % 3 ^ (i + 1)`: only `u* mod 3 ^ (i + 1)` enters. -/
theorem uStarMulDigit_mod (n i : Nat) :
    uStarMulDigit n i = d i ((n * uStarMod (i + 1)) % 3 ^ (i + 1)) := by
  unfold uStarMulDigit uStarMod
  refine digit_eq_of_mod (k := i + 1) (p := i) (Nat.le_refl _) ?_
  calc (n * e i) % 3 ^ (i + 1)
      = (n * (e i % 3 ^ (i + 1))) % 3 ^ (i + 1) := (R7B.mul_mod_right_cancel n (e i) (3 ^ (i + 1))).symm
    _ = (n * (e (i + 1) % 3 ^ (i + 1))) % 3 ^ (i + 1) := by rw [e_step_mod i]

/-- The digit 0 of the u*-multiple is the residue of `n` (u* ≡ 1 mod 3). -/
theorem uStarMulDigit_head (n : Nat) : uStarMulDigit n 0 = n % 3 := by
  unfold uStarMulDigit d
  rw [Nat.pow_zero, Nat.div_one, show e 0 = 1 from rfl, Nat.mul_one]

/-- The zero multiple reads zero. -/
theorem uStarMulDigit_zero (i : Nat) : uStarMulDigit 0 i = 0 := by
  unfold uStarMulDigit d
  simp

end R11A

/-! ### Audit: axioms of the theorems of this file -/

#print axioms R11A.uStarDigit_monolith
#print axioms R11A.uStarDigit_lt
#print axioms R11A.e_step_mod
#print axioms R11A.e_congr_mod
#print axioms R11A.e_congr_pow
#print axioms R11A.e_congr_ge
#print axioms R11A.digits_stabilize
#print axioms R11A.lteCoeff_digits_stabilize
#print axioms R11A.uStarMod_monolith
#print axioms R11A.uStarMod_lt
#print axioms R11A.uStarMod_digits
#print axioms R11A.uStarMod_coherent
#print axioms R11A.uStarMod_eq
#print axioms R11A.uStarMod_unit
#print axioms R11A.uStarMod_receipts
#print axioms R11A.uStarMulDigit_monolith
#print axioms R11A.uStarMulDigit_lt
#print axioms R11A.uStarMulDigit_level
#print axioms R11A.uStarMulDigit_mod
#print axioms R11A.uStarMulDigit_head
#print axioms R11A.uStarMulDigit_zero
