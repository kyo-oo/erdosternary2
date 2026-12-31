/-
r4c2_modpow.lean — SELECTOR ROUND r8b — THE MODULAR MIRROR OF THE SURVIVOR TREE: THE LEVEL-8 TABLE
WITHOUT ANY `exponentiation.threshold` (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`). No placeholders, no new axioms, no
kernel-bypass tactics, and NO `exponentiation.threshold` option: the default (256) stays in force
throughout the file. The kernel never forms 4 ^ K. It forms the residue 4 ^ K % 3 ^ (p + 1) by binary
modular exponentiation (numbers below 3 ^ (p + 1), exponents halved at every step) and reads digit p
from that residue. The only powers the kernel evaluates are the moduli 3 ^ (p + 1).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed ternary digit.

Contents.
  1. Binary modular exponentiation: `modPowF` (structural recursion on a fuel), `modPow`,
     `modPow_eval`, `modPow_eq`, `modPow_zero`, `modPow_even`, `modPow_odd`. The definitions and
     proofs are those of `r7b_modpow.lean` (namespace R7B), repeated here in the namespace R4C2:
     `r7b_modpow.lean` imports `r4d_element.lean`, so the element laws of round 4 (which sort before
     `r7b_modpow.lean`) need them in a file of their own.
  2. Digit access `digitMod K p := modPow 4 K (3 ^ (p + 1)) / 3 ^ p % 3` with
     `digitMod_eq : digitMod K p = d p (4 ^ K)`.
  3. Quietness by modular arithmetic `quietMod n K` with `quietMod_iff : quietMod n K = true ↔
     quietN n K`.
  4. The modular mirror of the survivor tree: `liftResM` (one lift step through the modular digit),
     `survM` (the recursion of `surv`), and `survM_eq : ∀ n, surv n = survM n`. From it the table
     `surv 8` of `r4d_element.lean` is evaluated by the kernel without any power 4 ^ K.
  5. Transfers for the element laws of `r4d_element.lean`: `filter_quietMod` (the digit test
     `quietB k` and the modular test `quietMod k` filter every level of the tree equally) and
     `digit_two_of_mod` (a digit 2 read by modular arithmetic is a digit 2).
  6. Receipt `range_filter_mod`: over the 2187 residue classes modulo 3 ^ 7 the modular test
     `quietMod 8` keeps exactly the 128 entries of `level8Up`, ascending.

Refuted forms (exact arithmetic, `../scripts/r8b_check.py`; also recorded at the theorems):
  * `(List.range 2187).filter (fun r => quietMod 8 r) = R4D.level8` — false (the refuted form of
    `r7b_modpow.lean`): the filtered range is ascending and the table is in tree order; the two lists
    differ at their second entry (1 against 729).
  * `quietMod 8 r = true ↔ r ∈ survM 8` without the hypothesis `r < 2187` — false; its smallest
    counterexample is r = 2187 (the modular test reads the digits below column 8, which depend on
    r modulo 2187 only; 4 ^ 2187 has the digits of 4 ^ 0 = 1 there, and 2187 is not below 3 ^ 7).
-/

import spine
import quiet_tree

-- The receipt evaluates the modular test on 2187 residue classes (8 modular digits each); the
-- recursion depth and the heartbeat budget of the elaborator are raised for it (the kernel has no
-- such limits). No `exponentiation.threshold` is set anywhere in this file.
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace R4C2

/-! ### 1. Binary modular exponentiation -/

/-- THE FUELLED CORE OF THE MODULAR POWER. `modPowF f a b m` reads the binary digits of b from the
lowest one: every step squares the base modulo m and multiplies the result by the base when the
current digit is 1. The recursion is structural in the fuel f, and the exponent is halved at every
step, so the evaluation stops after at most ⌈log₂ (b + 1)⌉ steps, when the exponent reaches 0 (the
remaining fuel is never touched). -/
def modPowF : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | f + 1, a, b, m =>
      if b = 0 then 1 % m
      else ((if b % 2 = 1 then a % m else 1) * modPowF f (a * a % m) (b / 2) m) % m

/-- THE FUEL IS IRRELEVANT ONCE IT COVERS THE EXPONENT. For b ≤ f the fuelled core is the residue
of the true power: `modPowF f a b m = a ^ b % m`, for every modulus m (for m = 0 as well, where
`% m` is the identity). Induction on the fuel; the step splits b = 2 * (b / 2) + b % 2. -/
theorem modPowF_eq : ∀ (f a b m : Nat), b ≤ f → modPowF f a b m = a ^ b % m := by
  intro f
  induction f with
  | zero =>
      intro a b m hb
      have hb0 : b = 0 := by omega
      subst hb0
      rw [Nat.pow_zero]
      rfl
  | succ f ih =>
      intro a b m hb
      rw [show modPowF (f + 1) a b m =
          (if b = 0 then 1 % m else ((if b % 2 = 1 then a % m else 1) * modPowF f (a * a % m) (b / 2) m) % m)
          from rfl]
      by_cases hb0 : b = 0
      · subst hb0
        rw [if_pos rfl, Nat.pow_zero]
      · rw [if_neg hb0]
        have hle2 : b / 2 ≤ f := by omega
        have h := ih (a * a % m) (b / 2) m hle2
        rw [h, ← Nat.pow_mod, Nat.mul_pow]
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2
        · have h2 : a ^ b = a ^ (b / 2 + b / 2) :=
            congrArg (fun n => a ^ n) (show b = b / 2 + b / 2 from by omega)
          rw [hb2, if_neg (by decide), Nat.one_mul, Nat.mod_mod, h2, Nat.pow_add]
        · have h2 : a ^ b = a ^ (b / 2 + b / 2 + 1) :=
            congrArg (fun n => a ^ n) (show b = b / 2 + b / 2 + 1 from by omega)
          rw [hb2, if_pos rfl, ← Nat.mul_mod, h2, Nat.pow_add, Nat.pow_add, Nat.pow_one,
              Nat.mul_comm a (a ^ (b / 2) * a ^ (b / 2))]

/-- THE MODULAR POWER. `modPow a b m` is `a ^ b % m`, computed by the fuelled core with fuel b
(which covers the exponent b). -/
def modPow (a b m : Nat) : Nat := modPowF b a b m

/-- THE MODULAR POWER IS THE RESIDUE. For every base, exponent and modulus (also m = 0) the modular
power equals the residue of the true power. -/
theorem modPow_eval (a b m : Nat) : modPow a b m = a ^ b % m :=
  modPowF_eq b a b m (Nat.le_refl b)

/-- CORRECTNESS OF THE MODULAR POWER. For a positive modulus the modular power is the residue of
the true power `a ^ b`. The hypothesis `0 < m` belongs to the statement; the law holds without it
(`modPow_eval`). -/
theorem modPow_eq (a b m : Nat) (hm : 0 < m) : modPow a b m = a ^ b % m := by
  have _hm : 0 < m := hm
  exact modPow_eval a b m

/-- Defining equation at exponent zero: the modular power of a ^ 0 = 1 is `1 % m`. -/
theorem modPow_zero (a m : Nat) : modPow a 0 m = 1 % m := rfl

/-- AUXILIARY (residues). Reducing only the second factor of a product does not change the residue
of the product. -/
theorem mul_mod_right_cancel (x y m : Nat) : (x * (y % m)) % m = (x * y) % m := by
  rw [Nat.mul_mod x (y % m) m, Nat.mod_mod, ← Nat.mul_mod]

/-- Defining equation at an even exponent: the modular power of a ^ (2 * b) is the product modulo m
of the modular power of a ^ b with itself. -/
theorem modPow_even (a b m : Nat) : modPow a (2 * b) m = (modPow a b m * modPow a b m) % m := by
  rw [modPow_eval, modPow_eval, Nat.two_mul, Nat.pow_add, Nat.mul_mod]

/-- Defining equation at an odd exponent: the modular power of a ^ (2 * b + 1) is the base times the
modular power of a ^ (2 * b), modulo m. -/
theorem modPow_odd (a b m : Nat) : modPow a (2 * b + 1) m = (a * modPow a (2 * b) m) % m := by
  rw [modPow_eval, modPow_eval, Nat.two_mul, Nat.pow_add, Nat.pow_add, Nat.pow_one,
    mul_mod_right_cancel, Nat.mul_comm a (a ^ b * a ^ b)]

/-! ### 2. Digit access by modular arithmetic -/

/-- DIGIT ACCESS BY MODULAR ARITHMETIC. The p-th ternary digit of 4 ^ K, read from the residue of
4 ^ K modulo 3 ^ (p + 1): that residue is below 3 ^ (p + 1), so dividing by 3 ^ p and reducing
modulo 3 isolates digit p. -/
def digitMod (K p : Nat) : Nat := modPow 4 K (3 ^ (p + 1)) / 3 ^ p % 3

/-- The residue of x modulo 3 ^ (p + 1) determines digit p of x (spine.lean, `digit_eq_of_mod`). -/
theorem digit_of_mod (x p : Nat) : d p (x % 3 ^ (p + 1)) = d p x :=
  digit_eq_of_mod (k := p + 1) (Nat.le_refl _) (Nat.mod_mod x (3 ^ (p + 1)))

/-- THE MODULAR DIGIT IS THE DIGIT. For every exponent K and every column p the modular digit of
4 ^ K equals its ternary digit: the kernel never needs the number 4 ^ K. -/
theorem digitMod_eq (K p : Nat) : digitMod K p = d p (4 ^ K) := by
  unfold digitMod
  rw [modPow_eval]
  exact digit_of_mod (4 ^ K) p

/-! ### 3. Quietness by modular arithmetic -/

/-- QUIETNESS BY MODULAR ARITHMETIC. `quietMod n K` is true when none of the modular digits of
4 ^ K in the columns 0..n-1 equals 2. -/
def quietMod (n K : Nat) : Bool := (List.range n).all (fun p => digitMod K p != 2)

/-- The modular test is the digit test `quietB` of quiet_tree.lean. -/
theorem quietMod_eq_quietB (n K : Nat) : quietMod n K = quietB n K := by
  unfold quietMod quietB
  refine List.all_congr rfl ?_
  intro p
  simp only [digitMod_eq]

/-- THE MODULAR TEST IS QUIETNESS BELOW COLUMN n. `quietMod n K = true` exactly when no column
below n of 4 ^ K carries the digit 2 (`quietN n K`). -/
theorem quietMod_iff (n K : Nat) : quietMod n K = true ↔ quietN n K := by
  rw [quietMod_eq_quietB, quietB_iff]

/-! ### 4. The modular mirror of the survivor tree -/

/-- THE MODULAR MIRROR OF ONE LIFT STEP. The lifts of the class r to level n + 2 whose column n + 1,
read by modular arithmetic, is not the digit 2 (the definition of `liftRes` with the digit test of
`lifts` replaced by the modular digit). -/
def liftResM (n r : Nat) : List Nat :=
  ((List.range 3).filter (fun t => digitMod (lift n r t) (n + 1) != 2)).map (lift n r)

/-- THE MIRROR OF A LIFT STEP IS THE LIFT STEP. For every class r the modular test and the digit
test keep the same lifts (`digitMod_eq`). -/
theorem liftResM_eq (n r : Nat) : liftResM n r = liftRes n r := by
  unfold liftResM liftRes lifts
  have h : (fun t => digitMod (lift n r t) (n + 1) != 2) = (fun t => d (n + 1) (4 ^ lift n r t) != 2) :=
    funext fun t => by rw [digitMod_eq]
  rw [h]

/-- THE MODULAR MIRROR OF THE SURVIVOR TREE. The recursion of `surv` (quiet_tree.lean) with the
lift step read through modular arithmetic: `survM 0 = [0]`, `survM 1 = [0]`,
`survM (n + 2) = (survM (n + 1)).flatMap (liftResM n)`. -/
def survM : Nat → List Nat
  | 0 => [0]
  | 1 => [0]
  | n + 2 => (survM (n + 1)).flatMap (liftResM n)

/-- Defining equation of the mirror (the analogue of `surv_succ`). -/
theorem survM_succ (n : Nat) : survM (n + 2) = (survM (n + 1)).flatMap (liftResM n) := rfl

/-- THE INDUCTION STEP OF `survM_eq`. If level k + 1 of the tree is level k + 1 of the mirror, then
so is level k + 2: both pass from one level to the next by the same flatMap, and every lift step
of the mirror is the lift step of the tree (`liftResM_eq`). -/
theorem survM_step (k : Nat) (ih : surv (k + 1) = survM (k + 1)) :
    surv (k + 1 + 1) = survM (k + 1 + 1) := by
  rw [show surv (k + 1 + 1) = surv (k + 2) from rfl,
      show survM (k + 1 + 1) = survM (k + 2) from rfl, surv_succ k, survM_succ k, ih,
      funext (liftResM_eq k)]

/-- THE MIRROR IS THE TREE. For every level n the modular mirror `survM n` is the survivor tree
`surv n`: both start from [0] at the levels 0 and 1, and every further level is obtained by the
same lift step (`survM_step`). -/
theorem survM_eq : ∀ n : Nat, surv n = survM n := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      cases m with
      | zero => rfl
      | succ k => exact survM_step k ih

/-- Membership in the tree is membership in the mirror. -/
theorem mem_survM_iff (n x : Nat) : x ∈ survM n ↔ x ∈ surv n := by
  rw [← survM_eq n]

/-- Every level n + 1 of the mirror has 2 ^ n entries. -/
theorem survM_length (n : Nat) : (survM (n + 1)).length = 2 ^ n := by
  rw [← survM_eq (n + 1)]
  exact surv_length n

/-- Every level n + 1 of the mirror has no duplicate entries. -/
theorem survM_nodup (n : Nat) : (survM (n + 1)).Nodup := by
  rw [← survM_eq (n + 1)]
  exact surv_nodup n

/-! ### 5. Transfers for the element laws of r4d_element.lean -/

/-- THE DIGIT FILTER IS THE MODULAR FILTER. Filtering a level of the survivor tree by the digit
test `quietB k` gives the list obtained by filtering the mirror tree by the modular test `quietMod
k`: the two tests agree on every class (`quietMod_eq_quietB`), and the mirror is the tree. -/
theorem filter_quietMod (n k : Nat) :
    (surv n).filter (fun c => quietB k c) = (survM n).filter (fun c => quietMod k c) := by
  rw [survM_eq n]
  exact List.filter_congr (fun c _ => (quietMod_eq_quietB k c).symm)

/-- A DIGIT 2 READ BY MODULAR ARITHMETIC IS A DIGIT 2. If the modular digit of column p of 4 ^ K is
2 then column p of 4 ^ K carries the digit 2. -/
theorem digit_two_of_mod (K p : Nat) (h : digitMod K p = 2) : d p (4 ^ K) = 2 :=
  (digitMod_eq K p).symm.trans h

/-! ### 6. Receipt: the level-7 table in ascending order -/

/-- The 128 members of level 8 of the survivor tree in ascending order (the residues r < 2187 whose
power 4 ^ r has no digit 2 in the columns 0..7). -/
def level8Up : List Nat :=
  [0, 1, 4, 12, 13, 36, 40, 63, 82, 93, 94, 109, 120, 121, 166, 189,
    193, 237, 244, 247, 280, 283, 318, 324, 325, 364, 387, 432, 436, 441, 496, 514,
    522, 523, 567, 580, 594, 595, 615, 630, 687, 696, 729, 730, 733, 739, 741, 757,
    792, 822, 823, 837, 838, 849, 850, 922, 927, 928, 939, 966, 972, 973, 976, 1003,
    1009, 1035, 1047, 1065, 1092, 1093, 1101, 1144, 1161, 1165, 1171, 1173, 1225, 1227, 1228, 1243,
    1246, 1251, 1252, 1290, 1296, 1359, 1381, 1387, 1452, 1468, 1471, 1486, 1494, 1498, 1540, 1566,
    1624, 1647, 1656, 1657, 1668, 1701, 1732, 1741, 1764, 1782, 1783, 1794, 1821, 1830, 1845, 1873,
    1899, 1900, 1902, 1956, 1957, 1975, 2019, 2038, 2052, 2053, 2073, 2110, 2116, 2145, 2154, 2181]

/-- THE LEVEL-7 TABLE BY MODULAR ARITHMETIC, ASCENDING. Over the 2187 residue classes modulo
3 ^ 7 = 2187 the modular test `quietMod 8` (8 modular digits per class, exponents below 2187) keeps
exactly the 128 entries of `level8Up`, in ascending order. The kernel evaluates the closed equation
through modular exponentiation; the only powers it forms are the moduli 3 ^ (p + 1) with p < 8, so no
`exponentiation.threshold` is needed. REFUTED FORM: the same filter equals the tree-order table
`R4D.level8` is false — the filtered range is ascending while the table is in tree order; the lists
differ at their second entry (1 against 729). -/
theorem range_filter_mod : (List.range 2187).filter (fun r => quietMod 8 r) = level8Up := by
  decide

/-- The modular test on level 8. For a residue r below 2187 the modular test `quietMod 8 r` passes
exactly when r is a member of level 8 of the survivor tree (`surv_mem`, `quietMod_iff`,
`survM_eq`). REFUTED FORM: the same without the hypothesis r < 2187 is false; its smallest
counterexample is r = 2187, which passes the modular test (its power 4 ^ 2187 has the digits of
4 ^ 0 = 1 below column 8) but is not a member of `surv 8`, whose members are below 3 ^ 7. -/
theorem quietMod_survM8_iff (r : Nat) (hr : r < 2187) : quietMod 8 r = true ↔ r ∈ survM 8 := by
  have h37 : (3 : Nat) ^ 7 = 2187 := by decide
  rw [mem_survM_iff]
  constructor
  · intro h
    exact (surv_mem 7 r).mpr ⟨by rw [h37]; exact hr, (quietMod_iff 8 r).mp h⟩
  · intro h
    exact (quietMod_iff 8 r).mpr ((surv_mem 7 r).mp h).2

/-- The ascending table is the modular table. For a residue r below 2187 the modular test `quietMod
8 r` passes exactly when r is an entry of `level8Up`. Derived from `range_filter_mod`. -/
theorem mem_level8Up_iff (r : Nat) (hr : r < 2187) : r ∈ level8Up ↔ quietMod 8 r = true := by
  constructor
  · intro h
    have hmem : r ∈ (List.range 2187).filter (fun r => quietMod 8 r) := by
      rw [range_filter_mod]; exact h
    exact (List.mem_filter.mp hmem).2
  · intro h
    have hmem : r ∈ (List.range 2187).filter (fun r => quietMod 8 r) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hr, h⟩
    rw [range_filter_mod] at hmem
    exact hmem

/-! ### Audit: axioms of every theorem in this file -/

#print axioms modPowF_eq
#print axioms modPow_eval
#print axioms modPow_eq
#print axioms modPow_zero
#print axioms mul_mod_right_cancel
#print axioms modPow_even
#print axioms modPow_odd
#print axioms digit_of_mod
#print axioms digitMod_eq
#print axioms quietMod_eq_quietB
#print axioms quietMod_iff
#print axioms liftResM_eq
#print axioms survM_succ
#print axioms survM_step
#print axioms survM_eq
#print axioms mem_survM_iff
#print axioms survM_length
#print axioms survM_nodup
#print axioms filter_quietMod
#print axioms digit_two_of_mod
#print axioms range_filter_mod
#print axioms quietMod_survM8_iff
#print axioms mem_level8Up_iff

end R4C2
