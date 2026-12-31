/-
r7a_generator.lean — SELECTOR ROUND r7a — THE GENERATOR LAW, THE SHADOW LOGARITHM AND THE SHADOW
STRUCTURE THEOREM OF THE MONOLITH IN CORE LEAN (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r4b_phi`, `r5b_order`, all of them earlier
lane modules). No placeholders, no new axioms, no kernel-bypass tactics, no options. Kernel evaluation
(`decide`) only on closed constants (the level-4 shadow table and the two counterexamples below).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.
`quietN n r` (quiet_tree.lean): the low n ternary digits of `4 ^ r` contain no 2.

This file ports `GSTShadowGap.lean` of the monolith (which imports Mathlib) to the lane and identifies
its objects with the parametrisation `R4B.phi` of the lane.
  1. Window laws: `digit_mod_window` (digits strictly inside a modulus window are untouched by the
     window reduction) and `pow4_mod_window_class` (the window content of `4 ^ m` depends only on
     `m % 3 ^ L`).
  2. THE GENERATOR LAW `pow4_generator_surj`: for every word `z < 3 ^ L` there is a class `r < 3 ^ L`
     with `4 ^ r ≡ 1 + 3 z (mod 3 ^ (L + 1))`.  The witness is the computable function `shadowLog`
     below.  The proof is the induction of the monolith through the lifts of the lane: a lift
     `r + t * 3 ^ L` keeps the columns 0..L (`digits_lift`) and advances column L + 1 by `t`
     (`odometer`), so exactly one of the three lifts realises each wanted digit in column L + 1
     (`lift_digit_unique`), and equal digits in columns 0..L + 1 give equal residues modulo
     `3 ^ (L + 2)` (`R5B.mod_eq_of_digits`).  The class is unique (`pow4_generator_inj`, from
     `R5B.four_pow_congr_of_lt`): the power map `r ↦ 4 ^ r` is a bijection from the classes below
     `3 ^ L` onto the words `1 + 3 z`.
  3. The shadow logarithm `shadowLog L z`, defined by the lift recursion (computable, total), with
     `shadowLog_lt`, `shadowLog_residue`, `shadowLog_spec`, `shadowLog_eq`, `shadowLog_inj`,
     `shadowLog_mod`, and the identification with the lane's parametrisation: `shadowLog_eq_phi`
     (`shadowLog L z = R4B.phi L (R4B.bits z L)` on a clean word) and its converse `shadowLog_bval`
     (`shadowLog L (R4B.bval s) = R4B.phi L s`).
  4. The clean words `cleanList` with `cleanList_length`, `cleanList_bound`, `cleanList_complete`,
     `cleanList_nodup`, and THE SHADOW STRUCTURE THEOREM `shadow_class_iff`.
  5. THE SHADOW COUNT, EXACT: `shadowList L` (the shadow classes of the clean words) has `2 ^ L`
     distinct members, which are exactly the classes quiet below column L + 1 (`shadow_count_exact`,
     `shadowList_mem_iff`, `shadowList_perm_surv`); and THE INHABITANCE LAW `survivors_are_lived_in`.

On the definition of the shadow logarithm.  The monolith defines `shadowLog L z` as the least class
with `4 ^ r ≡ 1 + 3 z (mod 3 ^ (L + 1))` (`Nat.find`).  Lean core v4.33 has no `Nat.find` (see the
remark in r1a_roof.lean), and by `pow4_generator_inj` there is only one such class, so every way of
choosing the witness defines the same function.  The recursion below chooses it explicitly: the class
of `z` is the lift of the class of `z % 3 ^ L` by the digit that realises `d L z` in column `L + 1`.
The Boolean parametrisation `R4B.phi` cannot serve as the definition on all words because its range is
`surv (L + 1)` (`R4B.phi_mem`), that is, the clean words only (refuted form (a) below).

Refuted forms (exact arithmetic: `../scripts/r7a_check.py`; smallest counterexamples).
  (a) "`shadowLog L z = R4B.phi L (R4B.bits z L)` for every `z < 3 ^ L`": false at `L = 1`, `z = 2`.
      `shadowLog 1 2 = 2` (4 ^ 2 = 16 = 7 + 9 and 7 = 1 + 3 * 2), while `R4B.bits 2 1 = [false]`
      and `R4B.phi 1 [false] = 0`.  The exact statement is `shadowLog_eq_phi` below, with the
      hypothesis `z ∈ cleanList L`; `refuted_phi_all_words` is the kernel evaluation of the
      counterexample.
  (b) "`shadowList L = surv (L + 1)` for every `L`" (equality of the lists): false at `L = 5`.
      `shadowList 5` starts `[0, 81, 108, 189, 198, 36]` and `surv 6` starts `[0, 81, 108, 189, 36,
      198]`.  The classes 36 and 198 = 36 + 2 * 81 are the two lifts of the class 36 from level 4 to
      level 5; column 5 of `4 ^ 36` is 1, so the lift digit 0 (class 36) carries the word digit 1
      (word 90 = 10100 in base 3) and the lift digit 2 (class 198) carries the word digit 0 (word 9
      = 100 in base 3).  The survivor list orders the two classes by lift digit (36, 198), the shadow
      list by word (198, 36).  The two lists have the same members and are permutations of each
      other (`shadowList_perm_surv`); `refuted_shadowList_eq_surv` is the kernel evaluation of the
      counterexample.
  (c) "`digit_mod_window` without `p < B`": false at `B = 1`, `p = 1`, `R = 5` (`d 1 (5 % 3) = 0`,
      `d 1 5 = 1`).
-/

import spine
import quiet_tree
import r4b_phi
import r5b_order

namespace R7A

/-! ### 1. Window laws -/

/-- WINDOW LAW (digits).  The digits of a number strictly inside a modulus window are untouched by
the reduction of the number to the window: for `p < B`, `d p (R % 3 ^ B) = d p R`. -/
theorem digit_mod_window (R B p : Nat) (hp : p < B) : d p (R % 3 ^ B) = d p R :=
  digit_eq_of_mod (k := B) (p := p) (by omega) (Nat.mod_mod R (3 ^ B))

/-- WINDOW LAW (classes).  The window content of `4 ^ m` inside `3 ^ (L + 1)` depends only on the
residue class of the exponent: `4 ^ m % 3 ^ (L + 1) = 4 ^ (m % 3 ^ L) % 3 ^ (L + 1)`. -/
theorem pow4_mod_window_class (L m : Nat) :
    4 ^ m % 3 ^ (L + 1) = 4 ^ (m % 3 ^ L) % 3 ^ (L + 1) :=
  R5B.four_pow_mod_residue L m

/-! ### 2. Digit helpers -/

/-- Column q + 1 of `3 * y + e` with `e < 3` is column q of `y`. -/
theorem digit_shift_up (y e q : Nat) (he : e < 3) : d (q + 1) (3 * y + e) = d q y := by
  have hd : (3 * y + e) / 3 = y := by omega
  rw [← R4B.digit_shift_down (3 * y + e) q, hd]

/-- Column q + 1 of the word `1 + 3 z` is column q of `z`. -/
theorem digit_one_plus_three (z q : Nat) : d (q + 1) (1 + 3 * z) = d q z := by
  have hd : (1 + 3 * z) / 3 = z := by omega
  rw [← R4B.digit_shift_down (1 + 3 * z) q, hd]

/-- The word `1 + 3 z` below column L + 1 depends only on `z % 3 ^ L`. -/
theorem one_plus_three_mod (L z : Nat) :
    (1 + 3 * z) % 3 ^ (L + 1) = (1 + 3 * (z % 3 ^ L)) % 3 ^ (L + 1) := by
  have hd := Nat.div_add_mod z (3 ^ L)
  have hpow : 3 ^ (L + 1) = 3 * 3 ^ L := by rw [Nat.pow_succ]; nring
  have hsplit : 1 + 3 * z = (1 + 3 * (z % 3 ^ L)) + 3 ^ (L + 1) * (z / 3 ^ L) := by
    have h1 : 1 + 3 * z = 1 + 3 * (3 ^ L * (z / 3 ^ L) + z % 3 ^ L) := by rw [hd]
    rw [h1, hpow]
    nring
  rw [hsplit, Nat.add_mul_mod_self_left]

/-! ### 3. The lift digit and the shadow logarithm -/

/-- The lift digit realising a ternary digit `a < 3` in the lifted column when the column of the
class reads `c`: the unique `t < 3` with `(c + t) % 3 = a`. -/
def tOf3 (c a : Nat) : Nat := (a + 3 - c % 3) % 3

/-- The lift digit is 0, 1 or 2. -/
theorem tOf3_lt (c a : Nat) : tOf3 c a < 3 := Nat.mod_lt _ (by decide)

/-- The lift digit realises the ternary digit `a` in the lifted column. -/
theorem tOf3_spec (c a : Nat) (ha : a < 3) : (c + tOf3 c a) % 3 = a := by
  unfold tOf3
  have hc : c % 3 < 3 := Nat.mod_lt _ (by decide)
  omega

/-- THE SHADOW LOGARITHM.  `shadowLog L z` is the class below `3 ^ L` whose power of four carries
the word `1 + 3 z` below column L + 1 (`shadowLog_residue`): it is the lift of the class of
`z % 3 ^ L` by the digit that realises the digit `d L z` of the word in column `L + 1`. -/
def shadowLog : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, z =>
      lift L (shadowLog L (z % 3 ^ L))
        (tOf3 (d (L + 1) (4 ^ shadowLog L (z % 3 ^ L))) (d L z))

/-- `shadowLog 0 z = 0` (the only class below `3 ^ 0`). -/
theorem shadowLog_zero (z : Nat) : shadowLog 0 z = 0 := rfl

/-- The recursion of the shadow logarithm. -/
theorem shadowLog_succ (L z : Nat) :
    shadowLog (L + 1) z =
      lift L (shadowLog L (z % 3 ^ L))
        (tOf3 (d (L + 1) (4 ^ shadowLog L (z % 3 ^ L))) (d L z)) := rfl

/-- `shadowLog L z` is a class below `3 ^ L`, for every `z`. -/
theorem shadowLog_lt : ∀ (L z : Nat), shadowLog L z < 3 ^ L := by
  intro L
  induction L with
  | zero =>
      intro z
      rw [shadowLog_zero]
      exact three_pow_pos 0
  | succ L ih =>
      intro z
      rw [shadowLog_succ]
      exact R4B.lift_lt L _ _ (ih _) (tOf3_lt _ _)

/-- THE GENERATOR LAW, computed witness.  For every `z` (without any hypothesis) the class
`shadowLog L z` carries the word `1 + 3 z` below column L + 1:
`4 ^ shadowLog L z % 3 ^ (L + 1) = (1 + 3 * z) % 3 ^ (L + 1)`.
Proof: the columns 0..L of the lift are those of the class of `z % 3 ^ L`, which carry the word
`1 + 3 * (z % 3 ^ L)` by induction, and column L + 1 is `d L z` by the odometer. -/
theorem shadowLog_residue : ∀ (L z : Nat),
    4 ^ shadowLog L z % 3 ^ (L + 1) = (1 + 3 * z) % 3 ^ (L + 1) := by
  intro L
  induction L with
  | zero =>
      intro z
      show 4 ^ 0 % 3 ^ (0 + 1) = (1 + 3 * z) % 3 ^ (0 + 1)
      rw [Nat.pow_zero, Nat.zero_add, Nat.pow_one]
      omega
  | succ L ih =>
      intro z
      rw [shadowLog_succ]
      apply R5B.mod_eq_of_digits (L + 1)
      intro p hp
      by_cases hpL : p ≤ L
      · rw [digits_lift L _ _ hpL]
        have hlow : 4 ^ shadowLog L (z % 3 ^ L) % 3 ^ (L + 1) = (1 + 3 * z) % 3 ^ (L + 1) := by
          rw [one_plus_three_mod L z]
          exact ih (z % 3 ^ L)
        exact digit_eq_of_mod (k := L + 1) (p := p) (by omega) hlow
      · obtain rfl : p = L + 1 := by omega
        rw [odometer L _ _, tOf3_spec _ _ (digit_lt L z)]
        exact (digit_one_plus_three z L).symm

/-- THE GENERATOR LAW.  For every word `z < 3 ^ L` there is a class `r < 3 ^ L` whose power of four
carries the word below column L + 1: `4 ^ r % 3 ^ (L + 1) = (1 + 3 * z) % 3 ^ (L + 1)`. -/
theorem pow4_generator_surj : ∀ (L z : Nat), z < 3 ^ L →
    ∃ r : Nat, r < 3 ^ L ∧ 4 ^ r % 3 ^ (L + 1) = (1 + 3 * z) % 3 ^ (L + 1) :=
  fun L z _ => ⟨shadowLog L z, shadowLog_lt L z, shadowLog_residue L z⟩

/-- The class of a word is unique: below `3 ^ L` the power map is injective modulo `3 ^ (L + 1)`
(the order of 4 modulo `3 ^ (L + 1)` is exactly `3 ^ L`, R5B). -/
theorem pow4_generator_inj (L r r' : Nat) (hr : r < 3 ^ L) (hr' : r' < 3 ^ L)
    (h : 4 ^ r % 3 ^ (L + 1) = 4 ^ r' % 3 ^ (L + 1)) : r = r' :=
  R5B.four_pow_congr_of_lt L r r' hr hr' h

/-- Exactly one of the three lifts of a class realises a given digit `δ < 3` in column `L + 1`:
there is such a lift digit, and every lift digit with this property equals it. -/
theorem lift_digit_unique (L r δ : Nat) (hδ : δ < 3) :
    ∃ t, t < 3 ∧ d (L + 1) (4 ^ (lift L r t)) = δ ∧
      ∀ t', t' < 3 ∧ d (L + 1) (4 ^ (lift L r t')) = δ → t' = t := by
  refine ⟨tOf3 (d (L + 1) (4 ^ r)) δ, ⟨⟨tOf3_lt _ _, ?_⟩, ?_⟩⟩
  · rw [odometer L r _, tOf3_spec _ _ hδ]
  · rintro t' ⟨ht', htdig⟩
    rw [odometer L r t'] at htdig
    have hc := digit_lt (L + 1) (4 ^ r)
    unfold tOf3
    omega

/-- Specification of the shadow logarithm on words: for `z < 3 ^ L` the class `shadowLog L z` is
below `3 ^ L` and carries the word `1 + 3 z` itself (the residue is not reduced). -/
theorem shadowLog_spec (L z : Nat) (hz : z < 3 ^ L) :
    shadowLog L z < 3 ^ L ∧ 4 ^ shadowLog L z % 3 ^ (L + 1) = 1 + 3 * z := by
  have hp : 3 ^ (L + 1) = 3 * 3 ^ L := by rw [Nat.pow_succ]; nring
  have hpos : 0 < 3 ^ L := three_pow_pos L
  have hlt : 1 + 3 * z < 3 ^ (L + 1) := by omega
  exact ⟨shadowLog_lt L z, by rw [shadowLog_residue L z, Nat.mod_eq_of_lt hlt]⟩

/-- The shadow logarithm is determined by its word: every class below `3 ^ L` whose power of four
carries `1 + 3 z` below column `L + 1` is `shadowLog L z`. -/
theorem shadowLog_eq (L z r : Nat) (hz : z < 3 ^ L) (hr : r < 3 ^ L)
    (h : 4 ^ r % 3 ^ (L + 1) = 1 + 3 * z) : shadowLog L z = r :=
  pow4_generator_inj L (shadowLog L z) r (shadowLog_lt L z) hr
    (by rw [h, (shadowLog_spec L z hz).2])

/-- The shadow logarithm is injective on the words below `3 ^ L`. -/
theorem shadowLog_inj (L z z' : Nat) (hz : z < 3 ^ L) (hz' : z' < 3 ^ L)
    (h : shadowLog L z = shadowLog L z') : z = z' := by
  have s1 := shadowLog_spec L z hz
  have s2 := shadowLog_spec L z' hz'
  rw [h] at s1
  omega

/-- The shadow logarithm depends only on the word modulo `3 ^ L`. -/
theorem shadowLog_mod (L z : Nat) : shadowLog L (z % 3 ^ L) = shadowLog L z :=
  pow4_generator_inj L _ _ (shadowLog_lt L _) (shadowLog_lt L z)
    (by rw [shadowLog_residue L (z % 3 ^ L), shadowLog_residue L z, one_plus_three_mod L z])

/-! ### 4. The clean words -/

/-- The clean words below `3 ^ n`: the numbers whose ternary digits are all 0 or 1, as a list
(the clean words of level n + 1 are the words `3 z` and `3 z + 1` of the clean words `z` of level n). -/
def cleanList : Nat → List Nat
  | 0 => [0]
  | n + 1 => (cleanList n).map (fun z => 3 * z) ++ (cleanList n).map (fun z => 3 * z + 1)

/-- The clean words below `3 ^ 0`. -/
theorem cleanList_zero : cleanList 0 = [0] := rfl

/-- The recursion of the clean list. -/
theorem cleanList_succ (n : Nat) :
    cleanList (n + 1) = (cleanList n).map (fun z => 3 * z) ++ (cleanList n).map (fun z => 3 * z + 1) :=
  rfl

/-- The clean list below `3 ^ n` has `2 ^ n` members. -/
theorem cleanList_length (n : Nat) : (cleanList n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [cleanList_succ, List.length_append, List.length_map, List.length_map, ih]
      have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
      omega

/-- Every member of the clean list is below `3 ^ n` and has no digit 2 below column `n`. -/
theorem cleanList_bound (n : Nat) : ∀ z ∈ cleanList n, z < 3 ^ n ∧ ∀ q : Nat, q < n → d q z ≠ 2 := by
  induction n with
  | zero =>
      intro z hz
      rw [cleanList_zero, List.mem_singleton] at hz
      subst hz
      exact ⟨three_pow_pos 0, fun q hq => absurd hq (by omega)⟩
  | succ n ih =>
      intro z hz
      simp only [cleanList_succ, List.mem_append, List.mem_map] at hz
      rcases hz with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · obtain ⟨hy1, hy2⟩ := ih y hy
        refine ⟨?_, ?_⟩
        · have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ]; nring
          omega
        · intro q hq
          cases q with
          | zero => unfold d; rw [Nat.pow_zero, Nat.div_one]; omega
          | succ q =>
              rw [← Nat.add_zero (3 * y), digit_shift_up y 0 q (by decide)]
              exact hy2 q (by omega)
      · obtain ⟨hy1, hy2⟩ := ih y hy
        refine ⟨?_, ?_⟩
        · have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ]; nring
          omega
        · intro q hq
          cases q with
          | zero => unfold d; rw [Nat.pow_zero, Nat.div_one]; omega
          | succ q =>
              rw [digit_shift_up y 1 q (by decide)]
              exact hy2 q (by omega)

/-- Completeness of the clean list: every number below `3 ^ n` without digit 2 below column `n` is
on the list. -/
theorem cleanList_complete (n : Nat) : ∀ z : Nat, z < 3 ^ n → (∀ q : Nat, q < n → d q z ≠ 2) →
    z ∈ cleanList n := by
  induction n with
  | zero =>
      intro z hz _
      rw [Nat.pow_zero, Nat.lt_one_iff] at hz
      subst hz
      rw [cleanList_zero]
      exact List.mem_singleton.mpr rfl
  | succ n ih =>
      intro z hz hclean
      have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ]; nring
      rw [hpow] at hz
      have hd0 : d 0 z = z % 3 := by unfold d; rw [Nat.pow_zero, Nat.div_one]
      have hne : z % 3 ≠ 2 := by rw [← hd0]; exact hclean 0 (by omega)
      have hzy : z = 3 * (z / 3) + z % 3 := (Nat.div_add_mod z 3).symm
      have hylt : z / 3 < 3 ^ n := by
        apply Nat.div_lt_of_lt_mul
        rw [← hpow]
        omega
      have hyclean : ∀ q : Nat, q < n → d q (z / 3) ≠ 2 := by
        intro q hq
        rw [R4B.digit_shift_down]
        exact hclean (q + 1) (by omega)
      have hy := ih (z / 3) hylt hyclean
      rcases Nat.lt_or_ge (z % 3) 1 with h01 | h12
      · have he0 : z % 3 = 0 := by omega
        refine List.mem_append_left _ ?_
        rw [hzy, he0]
        exact List.mem_map_of_mem hy
      · have he1 : z % 3 = 1 := by omega
        refine List.mem_append_right _ ?_
        rw [hzy, he1]
        exact List.mem_map_of_mem hy

/-- Membership in the clean list: exactly the numbers below `3 ^ n` without digit 2 below column n. -/
theorem cleanList_mem_iff (n z : Nat) : z ∈ cleanList n ↔ z < 3 ^ n ∧ ∀ q : Nat, q < n → d q z ≠ 2 :=
  ⟨cleanList_bound n z, fun h => cleanList_complete n z h.1 h.2⟩

/-- The clean list has no duplicates. -/
theorem cleanList_nodup (n : Nat) : (cleanList n).Nodup := by
  induction n with
  | zero => rw [cleanList_zero]; decide
  | succ n ih =>
      rw [cleanList_succ]
      refine List.nodup_append.mpr ⟨nodup_map_of_inj _ _ ih ?_, nodup_map_of_inj _ _ ih ?_, ?_⟩
      · intro a _ b _ h
        have h' : 3 * a = 3 * b := h
        omega
      · intro a _ b _ h
        have h' : 3 * a + 1 = 3 * b + 1 := h
        omega
      · intro x hx y hy hxy
        obtain ⟨a, -, hxa⟩ := List.mem_map.mp hx
        obtain ⟨b, -, hxb⟩ := List.mem_map.mp hy
        have h1 : 3 * a = x := hxa
        have h2 : 3 * b + 1 = y := hxb
        omega

/-! ### 5. Identification with the parametrisation of the lane -/

/-- On a clean word, the Boolean digit string of the word has the word as its value. -/
theorem bval_bits_of_clean (L z : Nat) (hz : z ∈ cleanList L) : R4B.bval (R4B.bits z L) = z := by
  have hb := cleanList_bound L z hz
  rw [R4B.bval_bits L z hb.2, Nat.mod_eq_of_lt hb.1]

/-- IDENTIFICATION, converse direction.  The class that the lane's parametrisation assigns to a
Boolean string is the shadow logarithm of the value of the string. -/
theorem shadowLog_bval (L : Nat) (s : List Bool) (hs : s.length = L) :
    shadowLog L (R4B.bval s) = R4B.phi L s := by
  have hb : R4B.bval s < 3 ^ L := by rw [← hs]; exact R4B.bval_lt s
  exact shadowLog_eq L (R4B.bval s) (R4B.phi L s) hb (R4B.phi_lt L s) (R4B.pow4_phi_mod L s hs)

/-- IDENTIFICATION.  On a clean word `z`, the shadow logarithm is the parametrisation of the lane
applied to the Boolean digit string of `z`: `shadowLog L z = R4B.phi L (R4B.bits z L)`.
(For a word with a digit 2 this fails; see form (a) of the header.) -/
theorem shadowLog_eq_phi (L z : Nat) (hz : z ∈ cleanList L) :
    shadowLog L z = R4B.phi L (R4B.bits z L) := by
  have hb := cleanList_bound L z hz
  refine shadowLog_eq L z (R4B.phi L (R4B.bits z L)) hb.1 (R4B.phi_lt L _) ?_
  rw [R4B.pow4_phi_mod L (R4B.bits z L) (R4B.bits_length L z), bval_bits_of_clean L z hz]

/-- RECEIPT (kernel evaluation): the counterexample to the identification on all words.  For
`L = 1`, `z = 2` the shadow logarithm is 2 (4 ^ 2 = 16 = 7 + 9 and 7 = 1 + 3 * 2), while the Boolean
string `R4B.bits 2 1 = [false]` parametrises the class 0. -/
theorem refuted_phi_all_words : shadowLog 1 2 = 2 ∧ R4B.phi 1 (R4B.bits 2 1) = 0 := by decide

/-! ### 6. The shadow structure theorem -/

/-- THE SHADOW STRUCTURE THEOREM.  A class `r` survives the window `L + 1` (no digit 2 in the
columns 0..L of `4 ^ r`) exactly when `4 ^ r` carries a clean word below column `L + 1`:
`4 ^ r % 3 ^ (L + 1) = 1 + 3 * z` for a member `z` of the clean list.  The monolith states this for
`r < 3 ^ L`; that hypothesis is not needed, because both sides depend only on the digits of `4 ^ r`
in the columns 0..L. -/
theorem shadow_class_iff (L r : Nat) :
    quietN (L + 1) r ↔ ∃ z, z ∈ cleanList L ∧ 4 ^ r % 3 ^ (L + 1) = 1 + 3 * z := by
  have hdvd : 3 ∣ 3 ^ (L + 1) := ⟨3 ^ L, by rw [Nat.pow_succ]; nring⟩
  constructor
  · intro hsurv
    have hy3 : (4 ^ r % 3 ^ (L + 1)) % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd (4 ^ r) hdvd]
      exact pow4_mod_three r
    have hdm := Nat.div_add_mod (4 ^ r % 3 ^ (L + 1)) 3
    have hyz : 4 ^ r % 3 ^ (L + 1) = 1 + 3 * ((4 ^ r % 3 ^ (L + 1)) / 3) := by omega
    have hzlt : (4 ^ r % 3 ^ (L + 1)) / 3 < 3 ^ L := by
      have hmod := Nat.mod_lt (4 ^ r) (three_pow_pos (L + 1))
      have hp : 3 ^ (L + 1) = 3 * 3 ^ L := by rw [Nat.pow_succ]; nring
      omega
    have hclean : ∀ q : Nat, q < L → d q ((4 ^ r % 3 ^ (L + 1)) / 3) ≠ 2 := by
      intro q hq
      rw [R4B.digit_shift_down, digit_mod_window (4 ^ r) (L + 1) (q + 1) (by omega)]
      exact hsurv (q + 1) (by omega)
    exact ⟨_, cleanList_complete L _ hzlt hclean, hyz⟩
  · rintro ⟨z, hmem, hcongr⟩
    obtain ⟨hzlt, hzclean⟩ := cleanList_bound L z hmem
    intro p hp
    cases p with
    | zero => rw [digit_zero_pow4]; decide
    | succ q =>
        rw [← digit_mod_window (4 ^ r) (L + 1) (q + 1) (by omega), hcongr, digit_one_plus_three]
        exact hzclean q (by omega)

/-- The survivor classes of the lane at level `L + 1` are the classes that carry a clean word
(the shadow structure theorem in the vocabulary of the survivor tree). -/
theorem surv_shadow_iff (L r : Nat) (hr : r < 3 ^ L) :
    r ∈ surv (L + 1) ↔ ∃ z, z ∈ cleanList L ∧ 4 ^ r % 3 ^ (L + 1) = 1 + 3 * z := by
  constructor
  · intro h
    exact (shadow_class_iff L r).mp ((surv_mem L r).mp h).2
  · intro h
    exact (surv_mem L r).mpr ⟨hr, (shadow_class_iff L r).mpr h⟩

/-! ### 7. The exact shadow count and the inhabitance law -/

/-- The shadow list at level `L`: the shadow classes of the clean words. -/
def shadowList (L : Nat) : List Nat := (cleanList L).map (shadowLog L)

/-- The shadow list has `2 ^ L` members. -/
theorem shadowList_length (L : Nat) : (shadowList L).length = 2 ^ L := by
  unfold shadowList
  rw [List.length_map, cleanList_length]

/-- The shadow list has no duplicates. -/
theorem shadowList_nodup (L : Nat) : (shadowList L).Nodup := by
  unfold shadowList
  refine nodup_map_of_inj _ _ (cleanList_nodup L) ?_
  intro x hx y hy hxy
  exact shadowLog_inj L x y ((cleanList_bound L x hx).1) ((cleanList_bound L y hy).1) hxy

/-- The members of the shadow list are exactly the classes quiet below column `L + 1`, that is, the
members of the survivor list `surv (L + 1)` of the lane. -/
theorem shadowList_mem_iff (L r : Nat) : r ∈ shadowList L ↔ r ∈ surv (L + 1) := by
  constructor
  · intro h
    unfold shadowList at h
    obtain ⟨z, hz, hzr⟩ := List.mem_map.mp h
    have hb := cleanList_bound L z hz
    have hspec := shadowLog_spec L z hb.1
    rw [← hzr]
    exact (surv_mem L _).mpr ⟨hspec.1, (shadow_class_iff L _).mpr ⟨z, hz, hspec.2⟩⟩
  · intro h
    obtain ⟨hrlt, hq⟩ := (surv_mem L r).mp h
    obtain ⟨z, hz, hc⟩ := (shadow_class_iff L r).mp hq
    unfold shadowList
    exact List.mem_map.mpr ⟨z, hz, shadowLog_eq L z r (cleanList_bound L z hz).1 hrlt hc⟩

/-- THE SHADOW COUNT, EXACT.  At every level `L` there is a list of `2 ^ L` distinct classes, all of
them below `3 ^ L` and quiet below column `L + 1`, and every class below `3 ^ L` that is quiet below
column `L + 1` is on the list. -/
theorem shadow_count_exact (L : Nat) :
    ∃ S : List Nat,
      S.length = 2 ^ L ∧
      S.Nodup ∧
      (∀ r ∈ S, r < 3 ^ L ∧ quietN (L + 1) r) ∧
      (∀ r : Nat, r < 3 ^ L → quietN (L + 1) r → r ∈ S) := by
  refine ⟨shadowList L, shadowList_length L, shadowList_nodup L, ?_, ?_⟩
  · intro r hr
    exact (surv_mem L r).mp ((shadowList_mem_iff L r).mp hr)
  · intro r hr hq
    exact (shadowList_mem_iff L r).mpr ((surv_mem L r).mpr ⟨hr, hq⟩)

/-- The shadow list and the survivor list of the lane have the same members; both lists have no
duplicates, so they are permutations of each other. -/
theorem shadowList_perm_surv (L : Nat) : List.Perm (shadowList L) (surv (L + 1)) :=
  (List.perm_ext_iff_of_nodup (shadowList_nodup L) (surv_nodup L)).mpr (fun a => shadowList_mem_iff L a)

/-- RECEIPT (kernel evaluation): the shadow classes of the clean words below `3 ^ 4 = 81`, in the
order of the clean list `[0, 27, 9, 36, 3, 30, 12, 39, 1, 28, 10, 37, 4, 31, 13, 40]`. -/
theorem shadow_table_4 :
    shadowList 4 = [0, 27, 36, 63, 12, 39, 48, 75, 1, 28, 10, 37, 4, 31, 13, 40] := by decide

/-- RECEIPT (kernel evaluation): the counterexample to the equality of the shadow list and the
survivor list as lists (form (b) of the header).  The first six members of `shadowList 5` and of
`surv 6`: the classes 198 and 36 are the two lifts `36 + 2 * 81` and `36 + 0` of the class 36
(column 5 of `4 ^ 36` is 1, so the lift digit 0 carries the word digit 1 and the lift digit 2 the
word digit 0); the shadow list orders them by word (198, 36), the survivor list by lift digit
(36, 198). -/
theorem refuted_shadowList_eq_surv :
    (shadowList 5).take 6 = [0, 81, 108, 189, 198, 36] ∧ (surv 6).take 6 = [0, 81, 108, 189, 36, 198] := by
  decide

/-- THE INHABITANCE LAW.  Every class `r < 3 ^ L` quiet below column `L + 1` is lived in: each
exponent `m` with `m % 3 ^ L = r` has no digit 2 in the columns 0..L of its power of four. -/
theorem survivors_are_lived_in (L r : Nat) (hr : r < 3 ^ L) (hsurv : quietN (L + 1) r) :
    ∀ m : Nat, m % 3 ^ L = r → ∀ p : Nat, p < L + 1 → d p (4 ^ m) ≠ 2 := by
  intro m hmr p hp
  have hmr' : m % 3 ^ L = r % 3 ^ L := by rw [Nat.mod_eq_of_lt hr]; exact hmr
  have hcls : 4 ^ m % 3 ^ (L + 1) = 4 ^ r % 3 ^ (L + 1) := by
    rw [pow4_mod_window_class L m, hmr', ← pow4_mod_window_class L r]
  rw [← digit_mod_window (4 ^ m) (L + 1) p hp, hcls, digit_mod_window (4 ^ r) (L + 1) p hp]
  exact hsurv p hp

/-! ### Audit: axioms of the main theorems -/

#print axioms digit_mod_window
#print axioms pow4_mod_window_class
#print axioms digit_shift_up
#print axioms digit_one_plus_three
#print axioms one_plus_three_mod
#print axioms tOf3_lt
#print axioms tOf3_spec
#print axioms shadowLog_lt
#print axioms shadowLog_residue
#print axioms pow4_generator_surj
#print axioms pow4_generator_inj
#print axioms lift_digit_unique
#print axioms shadowLog_spec
#print axioms shadowLog_eq
#print axioms shadowLog_inj
#print axioms shadowLog_mod
#print axioms cleanList_length
#print axioms cleanList_bound
#print axioms cleanList_complete
#print axioms cleanList_mem_iff
#print axioms cleanList_nodup
#print axioms bval_bits_of_clean
#print axioms shadowLog_bval
#print axioms shadowLog_eq_phi
#print axioms refuted_phi_all_words
#print axioms shadow_class_iff
#print axioms surv_shadow_iff
#print axioms shadowList_length
#print axioms shadowList_nodup
#print axioms shadowList_mem_iff
#print axioms shadow_count_exact
#print axioms shadowList_perm_surv
#print axioms shadow_table_4
#print axioms refuted_shadowList_eq_surv
#print axioms survivors_are_lived_in

end R7A
