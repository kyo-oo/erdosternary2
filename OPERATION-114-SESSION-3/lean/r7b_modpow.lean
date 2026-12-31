/-
r7b_modpow.lean — SELECTOR ROUND r7b — DIGITS OF 4 ^ K AT ARBITRARY EXPONENTS BY KERNEL-CHECKED
MODULAR ARITHMETIC (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r4a_kill`, `r4d_element`). No placeholders,
no new axioms, no kernel-bypass tactics, and NO `exponentiation.threshold` option: the default (256)
stays in force throughout the file. The kernel never forms 4 ^ K. It forms the residue
4 ^ K % 3 ^ (p + 1) by binary modular exponentiation (numbers below 3 ^ (p + 1), exponents halved at
every step) and reads digit p from that residue.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed ternary digit.

Contents.
  1. Binary modular exponentiation. `modPowF f a b m` is a structural recursion on a fuel f; every
     step halves the exponent and squares the base, so the evaluation costs O(log b) multiplications.
     `modPow a b m := modPowF b a b m`. Theorems: `modPowF_eq` (the fuel is irrelevant once it covers
     the exponent), `modPow_eval` and `modPow_eq` (`modPow a b m = a ^ b % m`), and the defining
     equations `modPow_zero`, `modPow_even`, `modPow_odd`.
  2. Digit access: `digitMod K p := modPow 4 K (3 ^ (p + 1)) / 3 ^ p % 3` and
     `digitMod_eq : digitMod K p = d p (4 ^ K)`.
  3. Quietness by modular arithmetic: `quietMod n K` and `quietMod_iff : quietMod n K = true ↔ quietN n K`.
  4. Receipts at exponents far beyond the threshold, by kernel evaluation of closed numerals:
     `record_124984`, `record_4538457` (the first exponents whose kill column reaches 36 and 42) and
     `quiet_256`. From the two records the kill columns `kill_124984`, `kill_4538457`, the loudness
     `loud_124984`, `loud_4538457` and the instances `kill_bound_124984`, `kill_bound_4538457` of
     the candidate kill bound `R4A.KillBound` are derived without any search.
  5. The level-7 table without any threshold: `surv8_mod` (over the 2187 residue classes modulo
     3 ^ 7 the modular test keeps exactly the members of the level-8 table `R4D.level8`), the table
     in ascending order `level8Up`, and `shadow_survivor_seven` concluded again from the modular table.

Refuted forms (exact arithmetic, `../scripts/r7b_check.py`; also recorded at the theorems):
  * `(List.range 2187).filter (fun r => quietMod 8 r) = R4D.level8` — false. The filtered range is
    ascending, the table is in tree order; the two lists differ at their second entry (1 against 729).
    The true statement compares the filter with the range filtered by membership in the table
    (`surv8_mod`), or with the table in ascending order (`level8Up_eq`).
  * `R4A.D 4538457 = 13` — false. 3 ^ 13 = 1594323 ≤ 4538457 < 4782969 = 3 ^ 14, so the exponent has
    14 ternary digits (22112120121000 subscript 3).
-/

import spine
import quiet_tree
import r4a_kill
import r4d_element

-- The receipts nest at most 42 bounded-quantifier steps and the table evaluates the modular test on
-- 2187 residue classes; the recursion depth and the heartbeat budget of the elaborator are raised
-- for them (the kernel has no such limits). No `exponentiation.threshold` is set anywhere.
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace R7B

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

/-- Defining equation at an odd exponent: the modular power of a ^ (2 * b + 1) is the base times
the modular power of a ^ (2 * b), modulo m. -/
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

/-! ### 4. Receipts at exponents far beyond the threshold -/

/-- The exponent 124984 = 20100110001 subscript 3 has 11 ternary digits. The fuel of the digit
counter is cut to 11 steps by `R4A.D_fuel` (the definition `D K = Dfuel (K + 1) K` would otherwise
walk 124985 fuel steps). -/
theorem D_124984 : R4A.D 124984 = 11 := by
  rw [R4A.D_fuel 11 124984 (by decide)]
  rfl

/-- The exponent 4538457 = 22112120121000 subscript 3 has 14 ternary digits. REFUTED FORM:
`R4A.D 4538457 = 13` is false; 3 ^ 13 = 1594323 ≤ 4538457 < 4782969 = 3 ^ 14 (its only instance is
this exponent, the one it was proposed for). -/
theorem D_4538457 : R4A.D 4538457 = 14 := by
  rw [R4A.D_fuel 14 4538457 (by decide)]
  rfl

/-- RECEIPT AT K = 124984. The columns 0..35 of 4 ^ 124984 carry no digit 2, column 36 carries the
digit 2, and the exponent has 11 ternary digits: 124984 is the first exponent whose kill column c(K)
(the least column carrying the digit 2) reaches 36, and it attains the candidate bound
c(K) = 3 * D(K) + 3 = 36 of `R4A.KillBound`. The exponent is 488 times the default threshold; the
kernel evaluates 37 modular digits. -/
theorem record_124984 : (∀ p, p < 36 → digitMod 124984 p ≠ 2) ∧ digitMod 124984 36 = 2 ∧
    R4A.D 124984 = 11 :=
  ⟨by decide, by decide, D_124984⟩

/-- RECEIPT AT K = 4538457. The columns 0..41 of 4 ^ 4538457 carry no digit 2, column 42 carries
the digit 2, and the exponent has 14 ternary digits: 4538457 is the first exponent whose kill column
reaches 42. Its kill column 42 lies below the candidate bound 3 * D(K) + 3 = 45. The exponent is
17728 times the default threshold; the kernel evaluates 43 modular digits. -/
theorem record_4538457 : (∀ p, p < 42 → digitMod 4538457 p ≠ 2) ∧ digitMod 4538457 42 = 2 ∧
    R4A.D 4538457 = 14 :=
  ⟨by decide, by decide, D_4538457⟩

/-- THE KILL COLUMN OF 4 ^ 124984 IS 36. The kill column object `R4A.killColumn` (the search for the
first digit 2 over the columns 0..2 K − 1) is computed from the modular receipt: no search and no
power of 4 is evaluated. -/
theorem kill_124984 : R4A.killColumn 124984 = some 36 := by
  obtain ⟨hlow, hd, _⟩ := record_124984
  exact R4A.firstTwoFrom_eq_of_least 0 (2 * 124984) 36 124984 (Nat.zero_le 36) (by decide)
    (by rw [← digitMod_eq]; exact hd) (fun q _ hq => by rw [← digitMod_eq]; exact hlow q hq)

/-- THE KILL COLUMN OF 4 ^ 4538457 IS 42. -/
theorem kill_4538457 : R4A.killColumn 4538457 = some 42 := by
  obtain ⟨hlow, hd, _⟩ := record_4538457
  exact R4A.firstTwoFrom_eq_of_least 0 (2 * 4538457) 42 4538457 (Nat.zero_le 42) (by decide)
    (by rw [← digitMod_eq]; exact hd) (fun q _ hq => by rw [← digitMod_eq]; exact hlow q hq)

/-- The two record exponents are loud: their powers of 4 carry the digit 2 (in columns 36 and 42). -/
theorem loud_124984 : ¬ R4D.Shadow 124984 := by
  intro h
  obtain ⟨_, hd, _⟩ := record_124984
  have h36 : d 36 (4 ^ 124984) = 2 := by rw [← digitMod_eq]; exact hd
  exact h 36 h36

/-- 4538457 is loud: column 42 of 4 ^ 4538457 carries the digit 2. -/
theorem loud_4538457 : ¬ R4D.Shadow 4538457 := by
  intro h
  obtain ⟨_, hd, _⟩ := record_4538457
  have h42 : d 42 (4 ^ 4538457) = 2 := by rw [← digitMod_eq]; exact hd
  exact h 42 h42

/-- The candidate kill bound `R4A.KillBound` at the exponent 124984: a digit 2 in a column at most
3 * D(124984) + 3 = 36 (the bound is attained). -/
theorem kill_bound_124984 : ∃ p, p ≤ 3 * R4A.D 124984 + 3 ∧ d p (4 ^ 124984) = 2 := by
  obtain ⟨_, hd, hD⟩ := record_124984
  refine ⟨36, ?_, ?_⟩
  · rw [hD]; decide
  · rw [← digitMod_eq]; exact hd

/-- The candidate kill bound `R4A.KillBound` at the exponent 4538457: a digit 2 in a column at most
3 * D(4538457) + 3 = 45 (the kill column 42 lies below the bound). -/
theorem kill_bound_4538457 : ∃ p, p ≤ 3 * R4A.D 4538457 + 3 ∧ d p (4 ^ 4538457) = 2 := by
  obtain ⟨_, hd, hD⟩ := record_4538457
  refine ⟨42, ?_, ?_⟩
  · rw [hD]; decide
  · rw [← digitMod_eq]; exact hd

open R4D in
/-- QUIETNESS RECEIPT. The number 256 = 4 ^ 4 = 100111 subscript 3 has no ternary digit 2: the
columns 0..5 are free of the digit 2 by the modular test `quietMod 6 4` (kernel-evaluated), and 256
is below 3 ^ 6 = 729, so every column from 6 on carries the digit 0 (`R4D.quiet_of_window`). This is
the third paid shadow `R4D.shadow_four` (256 = 4 ^ 4), reached through modular arithmetic. -/
theorem quiet_256 : quiet 256 := by
  have h4 : (256 : Nat) = 4 ^ 4 := by decide
  have hwin : ∀ p, p < 6 → d p 256 ≠ 2 := by
    intro p hp
    have h := (quietMod_iff 6 4).mp (show quietMod 6 4 = true from by decide) p hp
    rw [h4]
    exact h
  exact R4D.quiet_of_window 256 6 (by decide) hwin

/-! ### 5. The level-7 table without any threshold -/

/-- The 128 members of the level-8 table of `R4D.level8` in ascending order (the residues r < 2187
whose power 4 ^ r has no digit 2 in the columns 0..7). -/
def level8Up : List Nat :=
  [0, 1, 4, 12, 13, 36, 40, 63, 82, 93, 94, 109, 120, 121, 166, 189,
    193, 237, 244, 247, 280, 283, 318, 324, 325, 364, 387, 432, 436, 441, 496, 514,
    522, 523, 567, 580, 594, 595, 615, 630, 687, 696, 729, 730, 733, 739, 741, 757,
    792, 822, 823, 837, 838, 849, 850, 922, 927, 928, 939, 966, 972, 973, 976, 1003,
    1009, 1035, 1047, 1065, 1092, 1093, 1101, 1144, 1161, 1165, 1171, 1173, 1225, 1227, 1228, 1243,
    1246, 1251, 1252, 1290, 1296, 1359, 1381, 1387, 1452, 1468, 1471, 1486, 1494, 1498, 1540, 1566,
    1624, 1647, 1656, 1657, 1668, 1701, 1732, 1741, 1764, 1782, 1783, 1794, 1821, 1830, 1845, 1873,
    1899, 1900, 1902, 1956, 1957, 1975, 2019, 2038, 2052, 2053, 2073, 2110, 2116, 2145, 2154, 2181]

/-- THE LEVEL-7 TABLE BY MODULAR ARITHMETIC. Over the 2187 residue classes modulo 3 ^ 7 = 2187 the
modular test `quietMod 8` (8 modular digits per class, exponents below 2187) keeps exactly the
members of the level-8 table `R4D.level8`: the range filtered by the modular test equals the range
filtered by membership in the table (both are ascending sublists of the range). The kernel evaluates
the closed equation; no power above the default threshold occurs (the largest modulus is
3 ^ 8 = 6561). REFUTED FORM: `(List.range 2187).filter (fun r => quietMod 8 r) = R4D.level8` is
false — the filtered range is ascending while the table is in tree order; the lists differ at their
second entry (1 against 729). -/
theorem surv8_mod : (List.range 2187).filter (fun r => quietMod 8 r) =
    (List.range 2187).filter (fun r => decide (r ∈ R4D.level8)) := by
  decide

/-- THE TABLE IN ASCENDING ORDER. The members of the level-8 table that are below 2187, in
ascending order, are the 128 entries of `level8Up` (the kernel evaluates the closed equation:
2187 membership tests in the 128-entry table). -/
theorem level8Up_eq : (List.range 2187).filter (fun r => decide (r ∈ R4D.level8)) = level8Up := by
  decide

/-- CHARACTERISATION OF THE TABLE. For a residue r below 2187 the modular test `quietMod 8 r`
passes exactly when r is a member of the level-8 table `R4D.level8`. Derived from `surv8_mod`. -/
theorem quietMod_level8_iff (r : Nat) (hr : r < 2187) : quietMod 8 r = true ↔ r ∈ R4D.level8 := by
  constructor
  · intro h
    have hmem : r ∈ (List.range 2187).filter (fun r => quietMod 8 r) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hr, h⟩
    rw [surv8_mod] at hmem
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  · intro h
    have hmem : r ∈ (List.range 2187).filter (fun r => decide (r ∈ R4D.level8)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hr, decide_eq_true h⟩
    have hmem' : r ∈ (List.range 2187).filter (fun r => quietMod 8 r) := by
      rw [surv8_mod]; exact hmem
    exact (List.mem_filter.mp hmem').2

/-- The ascending table has the same members as `R4D.level8`. Derived from `level8Up_eq` and
`R4D.surv8_eq` (every member of the table is a member of `surv 8`, hence below 3 ^ 7). -/
theorem level8Up_mem (r : Nat) : r ∈ level8Up ↔ r ∈ R4D.level8 := by
  constructor
  · intro h
    have hmem : r ∈ (List.range 2187).filter (fun r => decide (r ∈ R4D.level8)) := by
      rw [level8Up_eq]; exact h
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  · intro h
    have hsurv : r ∈ surv 8 := by rw [R4D.surv8_eq]; exact h
    have h37 : (3 : Nat) ^ 7 = 2187 := by decide
    have hlt : r < 2187 := by rw [← h37]; exact ((surv_mem 7 r).mp hsurv).1
    have hmem : r ∈ (List.range 2187).filter (fun r => decide (r ∈ R4D.level8)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hlt, decide_eq_true h⟩
    rw [← level8Up_eq]
    exact hmem

/-- THE LEVEL-SEVEN CLASS CONSTRAINT, SECOND ROUTE. Every shadow m (4 ^ m has no ternary digit 2)
has its residue modulo 2187 in the level-8 table. The route of `R4D.shadow_survivor_seven` goes
through the kernel evaluation of `surv 8 = level8` (which needs `exponentiation.threshold`); this
route goes through the modular table `surv8_mod` and the element law `R4D.shadow_iff_levels`: a
shadow is in every level of the survivor tree, so its residue passes `quietN 8`, hence the modular
test, hence it is a member of the table. -/
theorem shadow_survivor_seven (m : Nat) (h : R4D.Shadow m) : m % 2187 ∈ R4D.level8 := by
  have h37 : (3 : Nat) ^ 7 = 2187 := by decide
  have h1 : m % 3 ^ 7 ∈ surv 8 := (R4D.shadow_iff_levels m).mp h 7
  have h2 := (surv_mem 7 (m % 3 ^ 7)).mp h1
  have hmod : quietMod 8 (m % 3 ^ 7) = true := (quietMod_iff 8 _).mpr h2.2
  have hlt : m % 3 ^ 7 < 2187 := by rw [← h37]; exact h2.1
  have hmem := (quietMod_level8_iff (m % 3 ^ 7) hlt).mp hmod
  rw [h37] at hmem
  exact hmem

/-! ### Audit: axioms of every theorem in this file -/

#print axioms modPowF_eq
#print axioms modPow_eval
#print axioms modPow_eq
#print axioms modPow_zero
#print axioms mul_mod_right_cancel
#print axioms modPow_even
#print axioms modPow_odd
#print axioms digitMod_eq
#print axioms digit_of_mod
#print axioms quietMod_eq_quietB
#print axioms quietMod_iff
#print axioms D_124984
#print axioms D_4538457
#print axioms record_124984
#print axioms record_4538457
#print axioms kill_124984
#print axioms kill_4538457
#print axioms loud_124984
#print axioms loud_4538457
#print axioms kill_bound_124984
#print axioms kill_bound_4538457
#print axioms quiet_256
#print axioms surv8_mod
#print axioms level8Up_eq
#print axioms quietMod_level8_iff
#print axioms level8Up_mem
#print axioms shadow_survivor_seven

end R7B
