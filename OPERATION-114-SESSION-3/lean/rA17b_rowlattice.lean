/-
rA17b_rowlattice.lean — SELECTOR ROUND r17b — THE EXACT ROW LATTICE OF THE HARD FAMILY AND ITS
COMPARISON WITH THE MONOLITH'S SURVIVOR LISTS (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r4a_kill`, `r4d_element`, `r7b_modpow`,
`r8c_omegatail`, `r1d_statement`, `rA11b_tables`, `rA15a_tower`, all of them earlier lane modules).
No placeholders, no new axioms, no kernel-bypass tactics and no `exponentiation.threshold` option:
no power 4 ^ K is formed by the kernel.  Every digit of a fixed power is read through the modular
arithmetic of the lane (`R7B.digitMod`), and every kernel evaluation (`decide`) is a closed
constant: the level-5 filter receipt (243 classes, six modular digits each), three merge sorts of
32, 64 and 128 entries, and list receipts of at most 243 membership tests.

Digit convention of the lane: `d p x = x / 3 ^ p % 3`; `quietN n r` : no digit 2 in the columns
0..n-1 of `4 ^ r` (quiet_tree.lean); `lift n r t = r + t * 3 ^ n`.

The hard family is `hard c := c % 9 = 1 ∨ c % 9 = 4` (the digits 0, 1, 2 of `4 ^ c` are quiet for
its members: 4 ^ 1 = 4 = 11₃ and 4 ^ 4 = 256 = 100111₃).  The exact survivors of level n are the
classes `c < 3 ^ n` with `hard c` and `quietN (n + 1) c`.  The monolith's survivor lists at the
moduli 243, 729 and 2187 are not these lists: they carry dead classes.

Contents.
  Part 0 — the hard family (`hard`, `hard_lift`, `hard_mod`).
  Part 1 — the dead class 118 (`dead118`: every c ≡ 118 (mod 243) owns the digit 2 in column 5,
    through `R7B.digitMod 118 5 = 2`; its lifts 361, 604, 1819, 2062).
  Part 2 — the exact survivor lists `rowSurv n` of the hard family for every level n ≥ 5 (the
    level-5 filter receipt and the lift step by the odometer law), the membership law
    `mem_rowSurv`, the count `length_rowSurv : (rowSurv n).length = 2 ^ (n - 1)`, the ascending
    receipts of the levels 6, 7, 8 and the link to the survivor tree `surv`.
  Part 3 — the corrected level-5 fire law `fire243` (38 fired hard classes modulo 243) and the
    classes that die at the columns 3, 4, 5 (2 + 4 + 8 = 14 classes; the monolith's three level
    lists have 2 + 4 + 7).
  Part 4 — the monolith's lists verbatim (`monoSurv243`, `monoSurv729`, `monoSurv2187`,
    `monoFire243`, `monoFire729`) and their exact comparisons: 17 = 16 + {118},
    34 = 32 + {361, 604}, 68 = 64 + {361, 604, 1819, 2062}; every extra class is dead at column 5;
    the monolith's fire theorems are kept (its thirteen classes fire at columns 3, 4, 5, its
    seventeen classes at column 6) and its level-5 fire list is completed by the class 118
    (`correctedFire243_iff`).
  Part 5 — the exact row primitive `RowExact n` (n = 5, 6, 7): the gate implies it, it chains
    upward, it implies the monolith's shrunk row inputs (`mono243_of_exact5`,
    `mono729_of_exact6`, `mono2187_of_exact7`), and with the tower primitive it gives the gate
    (`exact_row_tower`).  The refuted form with the bound `1 ≤ c` is recorded.
  Part 6 — the two-children law at the row level (`two_children_unique`, `row_two_children`).

Refuted forms (exact arithmetic, `../scripts/r17b_check.py`; also recorded at the theorems):
  * "the monolith's 17 (34, 68) survivor classes are the exact survivors of level 5 (6, 7)" is
    false; the smallest counterexample is the class 118 (then 361, 604, then 1819, 2062): every
    c ≡ 118 (mod 243) has the digit 2 in column 5.
  * "every mod-243 survivor class splits into three mod-729 subclasses of which exactly one
    fires and two survive" fails for the class 118 in the survivor half: all three lifts
    118, 361, 604 are dead at column 5 (`mono_118_facts`).
  * `RowExact n` with the bound `1 ≤ c` is false; its smallest counterexample is c = 1
    (`refuted_row_exact_one`; the other one is c = 4).  The exact form carries the bound `5 ≤ c`.
-/

import spine
import quiet_tree
import r4a_kill
import r4d_element
import r7b_modpow
import r8c_omegatail
import r1d_statement
import rA11b_tables
import rA15a_tower

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace R17B

/-! ### Part 0 — the hard family -/

/-- THE HARD FAMILY: the exponent classes 1 and 4 modulo 9. -/
@[reducible] def hard (c : Nat) : Prop := c % 9 = 1 ∨ c % 9 = 4

/-- For n ≥ 2 the modulus 3 ^ n is 9 times a power of three. -/
theorem pow_three_two_le (n : Nat) (hn : 2 ≤ n) : 3 ^ n = 9 * 3 ^ (n - 2) := by
  have h : (3 : Nat) ^ n = (3 : Nat) ^ 2 * 3 ^ (n - 2) := by
    rw [← Nat.pow_add, show (2 : Nat) + (n - 2) = n from by omega]
  rw [show (3 : Nat) ^ 2 = 9 from rfl] at h
  exact h

/-- THE HARD FAMILY IS CLOSED UNDER LIFTS. For n ≥ 2 the lift `lift n r t = r + t * 3 ^ n` lies in
the same class as r modulo 9. -/
theorem hard_lift (n r t : Nat) (hn : 2 ≤ n) : lift n r t % 9 = r % 9 := by
  have ht : t * 3 ^ n = 9 * (t * 3 ^ (n - 2)) := by rw [pow_three_two_le n hn]; nring
  unfold lift
  rw [ht, Nat.add_mul_mod_self_left]

/-- Reducing a class modulo 3 ^ n (n ≥ 2) does not change its residue modulo 9. -/
theorem hard_mod (n c : Nat) (hn : 2 ≤ n) : c % 3 ^ n % 9 = c % 9 :=
  Nat.mod_mod_of_dvd c ⟨3 ^ (n - 2), pow_three_two_le n hn⟩

/-! ### Part 1 — the dead class 118 -/

/-- KERNEL RECEIPT. Column 5 of 4 ^ 118, read by modular arithmetic: 4 ^ 118 % 729 = 598 and
598 = 2 * 243 + 112. -/
theorem digitMod_118_5 : R7B.digitMod 118 5 = 2 := by decide

/-- THE DEAD CLASS 118. For every c ≡ 118 (mod 243) column 5 of 4 ^ c is the digit 2: the
columns 0..5 of 4 ^ c are those of 4 ^ 118 (the window law), and the modular digit
`R7B.digitMod 118 5` is 2. -/
theorem dead118 (c : Nat) (h : c % 243 = 118) : d 5 (4 ^ c) = 2 := by
  rw [R4A.digits_below_mod' 5 c 5 (Nat.le_refl 5), show c % 3 ^ 5 = 118 from h,
    ← R7B.digitMod_eq]
  exact digitMod_118_5

/-- The dead class and its lifts at the levels 729 and 2187: column 5 of 4 ^ 118, 4 ^ 361,
4 ^ 604, 4 ^ 1819 and 4 ^ 2062 is the digit 2. -/
theorem dead118_lifts : d 5 (4 ^ 118) = 2 ∧ d 5 (4 ^ 361) = 2 ∧ d 5 (4 ^ 604) = 2 ∧
    d 5 (4 ^ 1819) = 2 ∧ d 5 (4 ^ 2062) = 2 :=
  ⟨dead118 118 rfl, dead118 361 (by decide), dead118 604 (by decide),
    dead118 1819 (by decide), dead118 2062 (by decide)⟩

/-- EVERY EXTRA CLASS OF THE MONOLITH'S LISTS IS DEAD AT COLUMN 5. For every c ≡ 118 (mod 243),
c ≡ 361 or 604 (mod 729), c ≡ 1819 or 2062 (mod 2187): column 5 of 4 ^ c is the digit 2. -/
theorem dead_extra (c : Nat)
    (h : c % 243 = 118 ∨ c % 729 = 361 ∨ c % 729 = 604 ∨ c % 2187 = 1819 ∨ c % 2187 = 2062) :
    d 5 (4 ^ c) = 2 := by
  rcases h with h | h | h | h | h
  · exact dead118 c h
  · exact dead118 c (by omega)
  · exact dead118 c (by omega)
  · exact dead118 c (by omega)
  · exact dead118 c (by omega)

/-! ### Part 2 — the exact survivor lists of the hard family -/

/-- THE LIFT STEP OF THE LATTICE. The lifts `lift n r t` (t = 0, 1, 2) of the class r whose column
n + 1 is not the digit 2, read from ONE modular digit of the class: by the odometer law of
quiet_tree.lean column n + 1 of the lift t is (a + t) % 3, where a is column n + 1 of 4 ^ r. -/
def liftStep (n r : Nat) : List Nat :=
  ((List.range 3).filter (fun t => (R7B.digitMod r (n + 1) + t) % 3 != 2)).map (lift n r)

/-- Membership in the lift step: the surviving lifts. -/
theorem mem_liftStep (n r x : Nat) :
    x ∈ liftStep n r ↔ ∃ t, t < 3 ∧ x = lift n r t ∧ (R7B.digitMod r (n + 1) + t) % 3 ≠ 2 := by
  unfold liftStep
  rw [List.mem_map]
  constructor
  · intro h
    obtain ⟨t, ht, hx⟩ := h
    obtain ⟨ht3, htest⟩ := List.mem_filter.mp ht
    exact ⟨t, List.mem_range.mp ht3, hx.symm, by simpa using htest⟩
  · intro h
    obtain ⟨t, ht3, hx, htest⟩ := h
    exact ⟨t, List.mem_filter.mpr ⟨List.mem_range.mpr ht3, by simpa using htest⟩, hx.symm⟩

/-- Exactly two of the three lifts of any class survive the next column. -/
theorem liftStep_length (n r : Nat) : (liftStep n r).length = 2 := by
  unfold liftStep
  rw [List.length_map]
  have hlt : R7B.digitMod r (n + 1) < 3 := by rw [R7B.digitMod_eq]; exact digit_lt _ _
  exact filter_two_of_three _ hlt

/-- THE MEMBERSHIP LAW OF ONE LIFT STEP. If the members of a list l are exactly the classes below
3 ^ n of the hard family that are quiet below column n + 1, then the members of the lift step of l
are exactly the classes below 3 ^ (n + 1) of the hard family that are quiet below column n + 2
(n ≥ 2, so that the lifts stay in the hard family). -/
theorem mem_lifts (n : Nat) (hn : 2 ≤ n) (l : List Nat)
    (hl : ∀ x, x ∈ l ↔ (x < 3 ^ n ∧ hard x ∧ quietN (n + 1) x)) :
    ∀ x, x ∈ l.flatMap (liftStep n) ↔ (x < 3 ^ (n + 1) ∧ hard x ∧ quietN (n + 2) x) := by
  intro x
  constructor
  · intro h
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨hrn, hhard, hq⟩ := (hl r).mp hr
    obtain ⟨t, ht3, rfl, hne⟩ := (mem_liftStep n r x).mp hx
    have hp : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
    have ht : t * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (show t ≤ 2 by omega)
    refine ⟨by unfold lift; omega, ?_, ?_⟩
    · unfold hard
      rw [hard_lift n r t hn]
      exact hhard
    · rw [quiet_lift_iff]
      refine ⟨hq, ?_⟩
      rw [odometer, ← R7B.digitMod_eq]
      exact hne
  · intro h
    obtain ⟨hlt, hhard, hq⟩ := h
    have hrn : x % 3 ^ n < 3 ^ n := Nat.mod_lt _ (three_pow_pos n)
    have hsplit : 3 ^ n * (x / 3 ^ n) + x % 3 ^ n = x := Nat.div_add_mod x (3 ^ n)
    have htl : x / 3 ^ n < 3 := by
      rcases Nat.lt_or_ge (x / 3 ^ n) 3 with h | h
      · exact h
      · exfalso
        have hle : 3 ^ n * 3 ≤ 3 ^ n * (x / 3 ^ n) := Nat.mul_le_mul_left _ h
        have hp : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
        omega
    have hxl : x = lift n (x % 3 ^ n) (x / 3 ^ n) := by
      unfold lift
      have hsplit' : x / 3 ^ n * 3 ^ n + x % 3 ^ n = x := by
        rw [Nat.mul_comm]
        exact hsplit
      omega
    have hql : quietN (n + 2) (lift n (x % 3 ^ n) (x / 3 ^ n)) := by
      rw [← hxl]
      exact hq
    have hrq : quietN (n + 1) (x % 3 ^ n) := by
      intro q hq'
      rw [← digits_lift n (x % 3 ^ n) (x / 3 ^ n) (show q ≤ n by omega)]
      exact hql q (by omega)
    have hhard' : hard (x % 3 ^ n) := by
      have hm : x % 3 ^ n % 9 = x % 9 := hard_mod n x hn
      unfold hard at hhard ⊢
      omega
    refine List.mem_flatMap.mpr ⟨x % 3 ^ n, (hl _).mpr ⟨hrn, hhard', hrq⟩, ?_⟩
    refine (mem_liftStep n (x % 3 ^ n) x).mpr ⟨x / 3 ^ n, htl, hxl, ?_⟩
    have htop := ((quiet_lift_iff n (x % 3 ^ n) (x / 3 ^ n)).mp hql).2
    rw [odometer, ← R7B.digitMod_eq] at htop
    exact htop

/-- The length of a lift step: every class contributes exactly two lifts. -/
theorem length_lifts (n : Nat) (l : List Nat) :
    (l.flatMap (liftStep n)).length = 2 * l.length := by
  rw [List.length_flatMap, sum_map_const _ 2 _ (fun a _ => liftStep_length n a)]
  omega

/-- THE ROW LATTICE FROM LEVEL 5 UPWARD. Level 5 is the explicit list of the sixteen exact
survivors (the kernel receipt `rowSurvN_zero_filter`); every further level is the lift step of the
level below (`rowSurvN (m + 1) = (rowSurvN m).flatMap (liftStep (m + 5))`). -/
def rowSurvN : Nat → List Nat
  | 0 => [1, 4, 10, 13, 28, 31, 37, 40, 82, 94, 109, 121, 166, 172, 193, 199]
  | m + 1 => (rowSurvN m).flatMap (liftStep (m + 5))

/-- THE EXACT SURVIVOR LIST OF LEVEL n. For n ≥ 5 the members of `rowSurv n` are exactly the
classes c below 3 ^ n of the hard family whose power 4 ^ c has no digit 2 in the columns 0..n
(`mem_rowSurv`); there are 2 ^ (n - 1) of them (`length_rowSurv`).  For n < 5 the list is the
level-5 list. -/
def rowSurv (n : Nat) : List Nat := rowSurvN (n - 5)

/-- The exact survivor list of level 5: the sixteen classes of the hard family modulo 243 whose
power is quiet below column 6. -/
theorem rowSurv_five :
    rowSurv 5 = [1, 4, 10, 13, 28, 31, 37, 40, 82, 94, 109, 121, 166, 172, 193, 199] :=
  rfl

/-- The recursion of the exact lists: level n + 1 is the lift step of level n (n ≥ 5). -/
theorem rowSurv_succ (n : Nat) (hn : 5 ≤ n) :
    rowSurv (n + 1) = (rowSurv n).flatMap (liftStep n) := by
  have h1 : n + 1 - 5 = (n - 5) + 1 := by omega
  have h2 : (n - 5) + 5 = n := by omega
  unfold rowSurv
  rw [h1]
  show (rowSurvN (n - 5)).flatMap (liftStep ((n - 5) + 5)) = (rowSurvN (n - 5)).flatMap (liftStep n)
  rw [h2]

/-- KERNEL RECEIPT, LEVEL 5. Over the 243 residue classes modulo 3 ^ 5 = 243 the hard classes
whose modular test `R7B.quietMod 6` passes are exactly the sixteen entries of the level-5 list,
in ascending order (243 modular tests of six digits). -/
theorem rowSurvN_zero_filter :
    (List.range 243).filter (fun c => decide (hard c ∧ R7B.quietMod 6 c = true)) = rowSurvN 0 := by
  decide

/-- The membership law at level 5. -/
theorem mem_rowSurvN_zero (x : Nat) :
    x ∈ rowSurvN 0 ↔ (x < 3 ^ 5 ∧ hard x ∧ quietN 6 x) := by
  constructor
  · intro h
    rw [← rowSurvN_zero_filter] at h
    obtain ⟨h1, h2⟩ := List.mem_filter.mp h
    obtain ⟨hhard, hmod⟩ := of_decide_eq_true h2
    exact ⟨show x < 243 from List.mem_range.mp h1, hhard, (R7B.quietMod_iff 6 x).mp hmod⟩
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    rw [← rowSurvN_zero_filter]
    exact List.mem_filter.mpr
      ⟨List.mem_range.mpr (show x < 243 from h1),
        decide_eq_true ⟨h2, (R7B.quietMod_iff 6 x).mpr h3⟩⟩

/-- THE MEMBERSHIP LAW OF THE ROW LATTICE. For every m the members of `rowSurvN m` are exactly the
classes below 3 ^ (m + 5) of the hard family whose power has no digit 2 in the columns 0..m + 5:
level 0 is the kernel receipt, and every further level is one lift step. -/
theorem mem_rowSurvN (m : Nat) :
    ∀ x, x ∈ rowSurvN m ↔ (x < 3 ^ (m + 5) ∧ hard x ∧ quietN (m + 6) x) := by
  induction m with
  | zero => exact mem_rowSurvN_zero
  | succ m ih =>
      intro x
      refine Iff.trans Iff.rfl (mem_lifts (m + 5) (by omega) (rowSurvN m) ih x)

/-- THE EXACT SURVIVOR LISTS, FULL FORM. For every level n ≥ 5 the members of `rowSurv n` are
exactly the classes below 3 ^ n of the hard family that are quiet below column n + 1. -/
theorem mem_rowSurv_full (n : Nat) (hn : 5 ≤ n) (x : Nat) :
    x ∈ rowSurv n ↔ (x < 3 ^ n ∧ hard x ∧ quietN (n + 1) x) := by
  have h := mem_rowSurvN (n - 5) x
  rw [show n - 5 + 5 = n from by omega, show n - 5 + 6 = n + 1 from by omega] at h
  exact h

/-- THE EXACT SURVIVOR LISTS. For every level n ≥ 5 and every class c below 3 ^ n: c is a member
of `rowSurv n` exactly when c is hard and the columns 0..n of 4 ^ c carry no digit 2.  For
n = 5, 6, 7, 8 the lists have 16, 32, 64, 128 members (`length_rowSurv`). -/
theorem mem_rowSurv (n : Nat) (hn : 5 ≤ n) (c : Nat) (hc : c < 3 ^ n) :
    c ∈ rowSurv n ↔ (hard c ∧ quietN (n + 1) c) := by
  rw [mem_rowSurv_full n hn c]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hc, h⟩⟩

/-- THE EXACT SURVIVORS IN THE SURVIVOR TREE. For c below 3 ^ n: c is an exact survivor of level
n exactly when c is hard and c lies in level n + 1 of the lane's survivor tree. -/
theorem mem_rowSurv_iff_surv (n : Nat) (hn : 5 ≤ n) (c : Nat) (hc : c < 3 ^ n) :
    c ∈ rowSurv n ↔ (hard c ∧ c ∈ surv (n + 1)) := by
  rw [mem_rowSurv n hn c hc, surv_mem n c]
  exact ⟨fun h => ⟨h.1, hc, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- THE COUNT OF THE LIFTED LEVELS. The list `rowSurvN m` has 2 ^ (m + 4) members. -/
theorem length_rowSurvN (m : Nat) : (rowSurvN m).length = 2 ^ (m + 4) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have h1 : ((rowSurvN m).flatMap (liftStep (m + 5))).length = 2 * 2 ^ (m + 4) := by
        rw [length_lifts, ih]
      have h2 : 2 ^ (m + 1 + 4) = 2 ^ (m + 4) * 2 := by
        rw [show m + 1 + 4 = (m + 4) + 1 from by omega, Nat.pow_succ]
      show ((rowSurvN m).flatMap (liftStep (m + 5))).length = 2 ^ (m + 1 + 4)
      rw [h1, h2]
      exact Nat.mul_comm 2 (2 ^ (m + 4))

/-- THE COUNT OF THE EXACT SURVIVORS. Every level n ≥ 5 of the row lattice has 2 ^ (n - 1)
classes: sixteen at level 5, thirty-two at level 6, sixty-four at level 7, one hundred twenty-eight
at level 8, doubling at every further level (every class has exactly two surviving lifts). -/
theorem length_rowSurv (n : Nat) (hn : 5 ≤ n) : (rowSurv n).length = 2 ^ (n - 1) := by
  have h := length_rowSurvN (n - 5)
  rw [show n - 5 + 4 = n - 1 from by omega] at h
  exact h

/-- KERNEL RECEIPT. The exact survivor list of level 6 in ascending order (the merge sort of the
lane applied to `rowSurv 6`): thirty-two classes. -/
theorem rowSurv_six_sorted : R11B.msort (rowSurv 6) =
    [1, 4, 10, 13, 28, 40, 82, 94, 109, 121, 166, 193, 199, 244, 247, 274, 280, 283, 325, 364,
      415, 436, 442, 496, 499, 514, 517, 523, 580, 595, 652, 658] := by
  decide

/-- KERNEL RECEIPT. The exact survivor list of level 7 in ascending order: sixty-four classes. -/
theorem rowSurv_seven_sorted : R11B.msort (rowSurv 7) =
    [1, 4, 13, 40, 82, 94, 109, 121, 166, 193, 244, 247, 280, 283, 325, 364, 436, 496, 514, 523,
      580, 595, 730, 733, 739, 757, 823, 838, 850, 922, 928, 973, 976, 1003, 1009, 1093, 1144,
      1165, 1171, 1225, 1228, 1243, 1246, 1252, 1381, 1387, 1468, 1471, 1486, 1498, 1540, 1624,
      1657, 1732, 1741, 1783, 1873, 1900, 1957, 1975, 2038, 2053, 2110, 2116] := by
  decide

/-- KERNEL RECEIPT. The exact survivor list of level 8 in ascending order: one hundred
twenty-eight classes. -/
theorem rowSurv_eight_sorted : R11B.msort (rowSurv 8) =
    [1, 4, 13, 40, 94, 109, 121, 166, 193, 244, 280, 283, 325, 364, 436, 496, 514, 523, 595, 730,
      733, 739, 823, 838, 850, 922, 928, 973, 1003, 1009, 1093, 1144, 1165, 1171, 1225, 1228, 1243,
      1252, 1387, 1468, 1540, 1624, 1657, 1732, 1741, 1783, 1873, 1900, 1957, 2038, 2053, 2116,
      2188, 2191, 2269, 2353, 2434, 2467, 2470, 2512, 2551, 2623, 2683, 2767, 2782, 2917, 2920,
      2944, 3115, 3163, 3190, 3196, 3280, 3331, 3352, 3412, 3415, 3433, 3568, 3658, 3673, 3685,
      3727, 3844, 3919, 4060, 4144, 4162, 4225, 4297, 4387, 4414, 4456, 4468, 4483, 4495, 4567,
      4618, 4621, 4888, 4897, 4954, 5113, 5131, 5197, 5212, 5224, 5296, 5347, 5350, 5545, 5617,
      5620, 5626, 5755, 5761, 5842, 5845, 5860, 5872, 5998, 6115, 6157, 6274, 6349, 6427, 6484,
      6490] := by
  decide

/-! ### Part 3 — the corrected level-5 fire law -/

/-- The columns 0..5 of a power depend on the class of the exponent modulo 243. -/
theorem digits_mod243 (c q : Nat) (hq : q ≤ 5) : d q (4 ^ c) = d q (4 ^ (c % 243)) :=
  R4A.digits_below_mod' 5 c q hq

/-- The columns 0..6 of a power depend on the class of the exponent modulo 729. -/
theorem digits_mod729 (c q : Nat) (hq : q ≤ 6) : d q (4 ^ c) = d q (4 ^ (c % 729)) :=
  R4A.digits_below_mod' 6 c q hq

/-- THE CORRECTED LEVEL-5 FIRE LAW. Every hard exponent whose class modulo 243 is not one of the
sixteen exact survivors of level 5 owns the digit 2 in one of the columns 0..5: its class fails
the modular test of level 5, so some column below 6 of the representative of the class carries
the digit 2, and the columns 0..5 depend on the class only.  Universal in c; the classes fired
this way are the 38 hard classes of `firedList243`. -/
theorem fire243 (c : Nat) (hhard : hard c) (h : c % 243 ∉ rowSurv 5) :
    ∃ p, p ≤ 5 ∧ d p (4 ^ c) = 2 := by
  have hlt : c % 243 < 3 ^ 5 := Nat.mod_lt _ (three_pow_pos 5)
  have hhard' : hard (c % 243) := by
    have hm : c % 243 % 9 = c % 9 := hard_mod 5 c (by decide)
    unfold hard at hhard ⊢
    omega
  have hnq : ¬ quietN 6 (c % 243) := by
    intro hq
    exact h ((mem_rowSurv 5 (by decide) (c % 243) hlt).mpr ⟨hhard', hq⟩)
  obtain ⟨p, hp, hd⟩ := R11B.exists_digit_two hnq
  refine ⟨p, by omega, ?_⟩
  rw [digits_mod243 c p (by omega)]
  exact hd

/-- The 38 hard classes modulo 243 that are fired at or below column 5 (ascending). -/
def firedList243 : List Nat :=
  [19, 22, 46, 49, 55, 58, 64, 67, 73, 76, 85, 91, 100, 103, 112, 118, 127, 130, 136, 139,
    145, 148, 154, 157, 163, 175, 181, 184, 190, 202, 208, 211, 217, 220, 226, 229, 235, 238]

/-- KERNEL RECEIPT. The hard classes below 243 that are not exact survivors of level 5 are the
38 entries of `firedList243`. -/
theorem firedList243_filter :
    (List.range 243).filter (fun x => decide (hard x ∧ x ∉ rowSurv 5)) = firedList243 := by
  decide

/-- THE COUNT OF THE FIRED CLASSES. 38 hard classes modulo 243 are fired at or below column 5
(54 hard classes, 16 exact survivors). -/
theorem firedList243_length : firedList243.length = 38 := rfl

/-- KERNEL RECEIPT. The hard classes modulo 27 that die exactly at column 3 (quiet below column
3, digit 2 in column 3): two. -/
theorem die3_receipt :
    (List.range 27).filter (fun x =>
      decide (hard x ∧ R7B.quietMod 3 x = true ∧ R7B.quietMod 4 x = false)) = [19, 22] := by
  decide

/-- KERNEL RECEIPT. The hard classes modulo 81 that die exactly at column 4: four. -/
theorem die4_receipt :
    (List.range 81).filter (fun x =>
      decide (hard x ∧ R7B.quietMod 4 x = true ∧ R7B.quietMod 5 x = false)) =
    [55, 58, 64, 67] := by
  decide

/-- KERNEL RECEIPT. The hard classes modulo 243 that die exactly at column 5: eight — the seven
classes of the monolith's level-5 fire list and the dead class 118. -/
theorem die5_receipt :
    (List.range 243).filter (fun x =>
      decide (hard x ∧ R7B.quietMod 5 x = true ∧ R7B.quietMod 6 x = false)) =
    [85, 91, 112, 118, 163, 175, 190, 202] := by
  decide

/-- THE FOURTEEN FIRED CLASSES OF THE THREE LEVELS. The hard classes that die at column 3
(modulo 27), at column 4 (modulo 81) and at column 5 (modulo 243) number 2 + 4 + 8 = 14; the
monolith's three lists have 2 + 4 + 7 (the class 118 is missing). -/
theorem fired_classes_fourteen :
    ((List.range 27).filter (fun x =>
        decide (hard x ∧ R7B.quietMod 3 x = true ∧ R7B.quietMod 4 x = false))).length +
      ((List.range 81).filter (fun x =>
        decide (hard x ∧ R7B.quietMod 4 x = true ∧ R7B.quietMod 5 x = false))).length +
      ((List.range 243).filter (fun x =>
        decide (hard x ∧ R7B.quietMod 5 x = true ∧ R7B.quietMod 6 x = false))).length = 14 := by
  rw [die3_receipt, die4_receipt, die5_receipt]
  rfl

/-! ### Part 4 — the monolith's lists, verbatim, and their exact comparisons -/

/-- The monolith's seventeen mod-243 survivor classes (`tailF_row_survivor_class`), verbatim. -/
@[reducible] def monoSurv243 (c : Nat) : Prop :=
  c % 243 = 1 ∨ c % 243 = 4 ∨ c % 243 = 10 ∨ c % 243 = 13 ∨
  c % 243 = 28 ∨ c % 243 = 31 ∨ c % 243 = 37 ∨ c % 243 = 40 ∨
  c % 243 = 82 ∨ c % 243 = 94 ∨ c % 243 = 109 ∨ c % 243 = 118 ∨
  c % 243 = 121 ∨ c % 243 = 166 ∨ c % 243 = 172 ∨ c % 243 = 193 ∨
  c % 243 = 199

/-- The monolith's thirty-four mod-729 survivor classes (`tailF_row_survivor_class_mod729`),
verbatim. -/
@[reducible] def monoSurv729 (c : Nat) : Prop :=
  c % 729 = 1 ∨ c % 729 = 4 ∨ c % 729 = 10 ∨ c % 729 = 13 ∨
  c % 729 = 28 ∨ c % 729 = 40 ∨ c % 729 = 82 ∨ c % 729 = 94 ∨
  c % 729 = 109 ∨ c % 729 = 121 ∨ c % 729 = 166 ∨ c % 729 = 193 ∨
  c % 729 = 199 ∨ c % 729 = 244 ∨ c % 729 = 247 ∨ c % 729 = 274 ∨
  c % 729 = 280 ∨ c % 729 = 283 ∨ c % 729 = 325 ∨ c % 729 = 361 ∨
  c % 729 = 364 ∨ c % 729 = 415 ∨ c % 729 = 436 ∨ c % 729 = 442 ∨
  c % 729 = 496 ∨ c % 729 = 499 ∨ c % 729 = 514 ∨ c % 729 = 517 ∨
  c % 729 = 523 ∨ c % 729 = 580 ∨ c % 729 = 595 ∨ c % 729 = 604 ∨
  c % 729 = 652 ∨ c % 729 = 658

/-- The monolith's sixty-eight mod-2187 survivor classes (`tailF_row_survivor_class_mod2187`),
verbatim. -/
@[reducible] def monoSurv2187 (c : Nat) : Prop :=
  c % 2187 = 1 ∨ c % 2187 = 4 ∨ c % 2187 = 13 ∨
  c % 2187 = 40 ∨ c % 2187 = 82 ∨ c % 2187 = 94 ∨
  c % 2187 = 109 ∨ c % 2187 = 121 ∨ c % 2187 = 166 ∨
  c % 2187 = 193 ∨ c % 2187 = 244 ∨ c % 2187 = 247 ∨
  c % 2187 = 280 ∨ c % 2187 = 283 ∨ c % 2187 = 325 ∨
  c % 2187 = 361 ∨ c % 2187 = 364 ∨ c % 2187 = 436 ∨
  c % 2187 = 496 ∨ c % 2187 = 514 ∨ c % 2187 = 523 ∨
  c % 2187 = 580 ∨ c % 2187 = 595 ∨ c % 2187 = 604 ∨
  c % 2187 = 730 ∨ c % 2187 = 733 ∨ c % 2187 = 739 ∨
  c % 2187 = 757 ∨ c % 2187 = 823 ∨ c % 2187 = 838 ∨
  c % 2187 = 850 ∨ c % 2187 = 922 ∨ c % 2187 = 928 ∨
  c % 2187 = 973 ∨ c % 2187 = 976 ∨ c % 2187 = 1003 ∨
  c % 2187 = 1009 ∨ c % 2187 = 1093 ∨ c % 2187 = 1144 ∨
  c % 2187 = 1165 ∨ c % 2187 = 1171 ∨ c % 2187 = 1225 ∨
  c % 2187 = 1228 ∨ c % 2187 = 1243 ∨ c % 2187 = 1246 ∨
  c % 2187 = 1252 ∨ c % 2187 = 1381 ∨ c % 2187 = 1387 ∨
  c % 2187 = 1468 ∨ c % 2187 = 1471 ∨ c % 2187 = 1486 ∨
  c % 2187 = 1498 ∨ c % 2187 = 1540 ∨ c % 2187 = 1624 ∨
  c % 2187 = 1657 ∨ c % 2187 = 1732 ∨ c % 2187 = 1741 ∨
  c % 2187 = 1783 ∨ c % 2187 = 1819 ∨ c % 2187 = 1873 ∨
  c % 2187 = 1900 ∨ c % 2187 = 1957 ∨ c % 2187 = 1975 ∨
  c % 2187 = 2038 ∨ c % 2187 = 2053 ∨ c % 2187 = 2062 ∨
  c % 2187 = 2110 ∨ c % 2187 = 2116

/-- The monolith's thirteen fired classes at the moduli 27, 81, 243 (`s0_lattice_fire_class`),
verbatim. -/
@[reducible] def monoFire243 (c : Nat) : Prop :=
  c % 27 = 19 ∨ c % 27 = 22 ∨
  c % 81 = 55 ∨ c % 81 = 58 ∨ c % 81 = 64 ∨ c % 81 = 67 ∨
  c % 243 = 85 ∨ c % 243 = 91 ∨ c % 243 = 112 ∨ c % 243 = 163 ∨
  c % 243 = 175 ∨ c % 243 = 190 ∨ c % 243 = 202

/-- The monolith's seventeen mod-729 fired classes (`s0_lattice_fire_class_mod729`), verbatim. -/
@[reducible] def monoFire729 (c : Nat) : Prop :=
  c % 729 = 31 ∨ c % 729 = 37 ∨ c % 729 = 118 ∨ c % 729 = 172 ∨
  c % 729 = 253 ∨ c % 729 = 256 ∨ c % 729 = 271 ∨ c % 729 = 337 ∨
  c % 729 = 352 ∨ c % 729 = 409 ∨ c % 729 = 487 ∨ c % 729 = 490 ∨
  c % 729 = 526 ∨ c % 729 = 568 ∨ c % 729 = 607 ∨ c % 729 = 679 ∨
  c % 729 = 685

/-- The verbatim ports are the lane's ports of rA15a_tower.lean. -/
theorem monoSurv243_iff_r15a (c : Nat) : monoSurv243 c ↔ R15A.tailF_row_survivor_class c := Iff.rfl

/-- The verbatim port of the fire list is the lane's port of rA15a_tower.lean. -/
theorem monoFire243_iff_r15a (c : Nat) : monoFire243 c ↔ R15A.s0_lattice_fire_class c := Iff.rfl

/-- The monolith's seventeen mod-243 survivor classes as a list. -/
def monoList243 : List Nat :=
  [1, 4, 10, 13, 28, 31, 37, 40, 82, 94, 109, 118, 121, 166, 172, 193, 199]

/-- The monolith's thirty-four mod-729 survivor classes as a list. -/
def monoList729 : List Nat :=
  [1, 4, 10, 13, 28, 40, 82, 94, 109, 121, 166, 193, 199, 244, 247, 274, 280, 283, 325, 361,
    364, 415, 436, 442, 496, 499, 514, 517, 523, 580, 595, 604, 652, 658]

/-- The monolith's sixty-eight mod-2187 survivor classes as a list. -/
def monoList2187 : List Nat :=
  [1, 4, 13, 40, 82, 94, 109, 121, 166, 193, 244, 247, 280, 283, 325, 361, 364, 436, 496, 514,
    523, 580, 595, 604, 730, 733, 739, 757, 823, 838, 850, 922, 928, 973, 976, 1003, 1009, 1093,
    1144, 1165, 1171, 1225, 1228, 1243, 1246, 1252, 1381, 1387, 1468, 1471, 1486, 1498, 1540, 1624,
    1657, 1732, 1741, 1783, 1819, 1873, 1900, 1957, 1975, 2038, 2053, 2062, 2110, 2116]

/-- The monolith's seventeen mod-729 fired classes as a list. -/
def monoFireList729 : List Nat :=
  [31, 37, 118, 172, 253, 256, 271, 337, 352, 409, 487, 490, 526, 568, 607, 679, 685]

/-- The monolith's mod-243 survivor predicate is the membership in its list. -/
theorem monoSurv243_iff_mem (c : Nat) : monoSurv243 c ↔ c % 243 ∈ monoList243 := by
  unfold monoSurv243 monoList243
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]

/-- The monolith's mod-729 survivor predicate is the membership in its list. -/
theorem monoSurv729_iff_mem (c : Nat) : monoSurv729 c ↔ c % 729 ∈ monoList729 := by
  unfold monoSurv729 monoList729
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]

/-- The monolith's mod-2187 survivor predicate is the membership in its list. -/
theorem monoSurv2187_iff_mem (c : Nat) : monoSurv2187 c ↔ c % 2187 ∈ monoList2187 := by
  unfold monoSurv2187 monoList2187
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]

/-- The monolith's mod-729 fire predicate is the membership in its list. -/
theorem monoFire729_iff_mem (c : Nat) : monoFire729 c ↔ c % 729 ∈ monoFireList729 := by
  unfold monoFire729 monoFireList729
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]

/-- KERNEL RECEIPT. Every one of the monolith's seventeen mod-243 survivor classes is an exact
survivor of level 5 or the class 118. -/
theorem monoList243_sub :
    monoList243.filter (fun x => decide (x ∈ rowSurv 5 ++ [118])) = monoList243 := by
  decide

/-- KERNEL RECEIPT. Every exact survivor of level 5 is one of the monolith's seventeen classes. -/
theorem rowSurv5_sub : (rowSurv 5).filter (fun x => decide (x ∈ monoList243)) = rowSurv 5 := by
  decide

/-- KERNEL RECEIPT. Every one of the monolith's thirty-four mod-729 survivor classes is an exact
survivor of level 6 or one of the classes 361 and 604. -/
theorem monoList729_sub :
    monoList729.filter (fun x => decide (x ∈ rowSurv 6 ++ [361, 604])) = monoList729 := by
  decide

/-- KERNEL RECEIPT. Every exact survivor of level 6 is one of the monolith's thirty-four classes. -/
theorem rowSurv6_sub : (rowSurv 6).filter (fun x => decide (x ∈ monoList729)) = rowSurv 6 := by
  decide

/-- KERNEL RECEIPT. Every one of the monolith's sixty-eight mod-2187 survivor classes is an exact
survivor of level 7 or one of the classes 361, 604, 1819 and 2062. -/
theorem monoList2187_sub :
    monoList2187.filter (fun x => decide (x ∈ rowSurv 7 ++ [361, 604, 1819, 2062])) = monoList2187 := by
  decide

/-- KERNEL RECEIPT. Every exact survivor of level 7 is one of the monolith's sixty-eight classes. -/
theorem rowSurv7_sub : (rowSurv 7).filter (fun x => decide (x ∈ monoList2187)) = rowSurv 7 := by
  decide

/-- THE MOD-243 COMPARISON. The monolith's seventeen survivor classes are the sixteen exact
survivors of level 5 together with the dead class 118. -/
theorem monoSurv243_iff (c : Nat) : monoSurv243 c ↔ (c % 243 ∈ rowSurv 5 ∨ c % 243 = 118) := by
  rw [monoSurv243_iff_mem]
  constructor
  · intro h
    have h' : c % 243 ∈ monoList243.filter (fun x => decide (x ∈ rowSurv 5 ++ [118])) := by
      rw [monoList243_sub]; exact h
    rcases List.mem_append.mp (of_decide_eq_true (List.mem_filter.mp h').2) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_singleton.mp h2)
  · intro h
    rcases h with h1 | h2
    · have h' : c % 243 ∈ (rowSurv 5).filter (fun x => decide (x ∈ monoList243)) := by
        rw [rowSurv5_sub]; exact h1
      exact of_decide_eq_true (List.mem_filter.mp h').2
    · have h118 : 118 ∈ monoList243 := by decide
      rw [h2]
      exact h118

/-- THE MOD-729 COMPARISON. The monolith's thirty-four survivor classes are the thirty-two exact
survivors of level 6 together with the dead classes 361 and 604. -/
theorem monoSurv729_iff (c : Nat) :
    monoSurv729 c ↔ (c % 729 ∈ rowSurv 6 ∨ c % 729 = 361 ∨ c % 729 = 604) := by
  rw [monoSurv729_iff_mem]
  constructor
  · intro h
    have h' : c % 729 ∈ monoList729.filter (fun x => decide (x ∈ rowSurv 6 ++ [361, 604])) := by
      rw [monoList729_sub]; exact h
    rcases List.mem_append.mp (of_decide_eq_true (List.mem_filter.mp h').2) with h1 | h2
    · exact Or.inl h1
    · rcases List.mem_cons.mp h2 with h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (List.mem_singleton.mp h2))
  · intro h
    rcases h with h1 | h2 | h3
    · have h' : c % 729 ∈ (rowSurv 6).filter (fun x => decide (x ∈ monoList729)) := by
        rw [rowSurv6_sub]; exact h1
      exact of_decide_eq_true (List.mem_filter.mp h').2
    · rw [h2]; decide
    · rw [h3]; decide

/-- THE MOD-2187 COMPARISON. The monolith's sixty-eight survivor classes are the sixty-four exact
survivors of level 7 together with the dead classes 361, 604, 1819 and 2062. -/
theorem monoSurv2187_iff (c : Nat) :
    monoSurv2187 c ↔ (c % 2187 ∈ rowSurv 7 ∨ c % 2187 = 361 ∨ c % 2187 = 604 ∨
      c % 2187 = 1819 ∨ c % 2187 = 2062) := by
  rw [monoSurv2187_iff_mem]
  constructor
  · intro h
    have h' : c % 2187 ∈
        monoList2187.filter (fun x => decide (x ∈ rowSurv 7 ++ [361, 604, 1819, 2062])) := by
      rw [monoList2187_sub]; exact h
    rcases List.mem_append.mp (of_decide_eq_true (List.mem_filter.mp h').2) with h1 | h2
    · exact Or.inl h1
    · rcases List.mem_cons.mp h2 with h2 | h2
      · exact Or.inr (Or.inl h2)
      · rcases List.mem_cons.mp h2 with h2 | h2
        · exact Or.inr (Or.inr (Or.inl h2))
        · rcases List.mem_cons.mp h2 with h2 | h2
          · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_singleton.mp h2))))
  · intro h
    rcases h with h1 | h2 | h3 | h4 | h5
    · have h' : c % 2187 ∈ (rowSurv 7).filter (fun x => decide (x ∈ monoList2187)) := by
        rw [rowSurv7_sub]; exact h1
      exact of_decide_eq_true (List.mem_filter.mp h').2
    · rw [h2]; decide
    · rw [h3]; decide
    · rw [h4]; decide
    · rw [h5]; decide

/-- EVERY EXTRA CLASS OF THE MONOLITH IS DEAD. The classes that the monolith's lists carry beyond
the exact survivors are dead at column 5: for every c, the extra disjuncts of
`monoSurv243_iff`, `monoSurv729_iff` and `monoSurv2187_iff` give the digit 2 in column 5. -/
theorem monoSurv_extra_dead (c : Nat)
    (h : c % 243 = 118 ∨ c % 729 = 361 ∨ c % 729 = 604 ∨ c % 2187 = 1819 ∨ c % 2187 = 2062) :
    d 5 (4 ^ c) = 2 :=
  dead_extra c h

/-- THE MONOLITH'S MOD-243 SURVIVORS ARE HARD, AND ITS DEAD CLASS. -/
theorem monoSurv243_hard (c : Nat) (h : monoSurv243 c) : hard c := by
  rcases (monoSurv243_iff c).mp h with h1 | h2
  · have hlt : c % 243 < 3 ^ 5 := Nat.mod_lt _ (three_pow_pos 5)
    have hhard' := ((mem_rowSurv 5 (by decide) (c % 243) hlt).mp h1).1
    have hm : c % 243 % 9 = c % 9 := hard_mod 5 c (by decide)
    unfold hard at hhard' ⊢
    omega
  · unfold hard
    exact Or.inl (by omega)

/-- THE MONOLITH'S MOD-729 SURVIVORS ARE HARD. -/
theorem monoSurv729_hard (c : Nat) (h : monoSurv729 c) : hard c := by
  rcases (monoSurv729_iff c).mp h with h1 | h2 | h3
  · have hlt : c % 729 < 3 ^ 6 := Nat.mod_lt _ (three_pow_pos 6)
    have hhard' := ((mem_rowSurv 6 (by decide) (c % 729) hlt).mp h1).1
    have hm : c % 729 % 9 = c % 9 := hard_mod 6 c (by decide)
    unfold hard at hhard' ⊢
    omega
  · unfold hard
    exact Or.inl (by omega)
  · unfold hard
    exact Or.inl (by omega)

/-- THE MONOLITH'S THIRTEEN FIRED CLASSES FIRE AT COLUMNS 3, 4, 5. Every exponent of a fired
class of the monolith's level-5 fire list owns the digit 2 in a column at most 5. -/
theorem monoFire243_fire (c : Nat) (h : monoFire243 c) : ∃ p, p ≤ 5 ∧ d p (4 ^ c) = 2 := by
  rw [monoFire243_iff_r15a] at h
  unfold R15A.s0_lattice_fire_class at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨3, by decide, R15A.digit3_pow4_pos3_of_class c 19 58 h R15A.four_pow_19_mod81 (by decide)⟩
  · exact ⟨3, by decide, R15A.digit3_pow4_pos3_of_class c 22 67 h R15A.four_pow_22_mod81 (by decide)⟩
  · exact ⟨4, by decide, R15A.digit3_pow4_pos4_of_class c 55 166 h R15A.four_pow_55_mod243 (by decide)⟩
  · exact ⟨4, by decide, R15A.digit3_pow4_pos4_of_class c 58 175 h R15A.four_pow_58_mod243 (by decide)⟩
  · exact ⟨4, by decide, R15A.digit3_pow4_pos4_of_class c 64 193 h R15A.four_pow_64_mod243 (by decide)⟩
  · exact ⟨4, by decide, R15A.digit3_pow4_pos4_of_class c 67 202 h R15A.four_pow_67_mod243 (by decide)⟩
  · exact ⟨5, by decide, R15A.digit3_pow4_pos5_of_class c 85 499 h R15A.four_pow_85_mod729 (by decide)⟩
  · exact ⟨5, by decide, R15A.digit3_pow4_pos5_of_class c 91 517 h R15A.four_pow_91_mod729 (by decide)⟩
  · exact ⟨5, by decide, R15A.digit3_pow4_pos5_of_class c 112 580 h R15A.four_pow_112_mod729 (by decide)⟩
  · exact ⟨5, by decide, R15A.digit3_pow4_pos5_of_class c 163 490 h R15A.four_pow_163_mod729 (by decide)⟩
  · exact ⟨5, by decide, R15A.digit3_pow4_pos5_of_class c 175 526 h R15A.four_pow_175_mod729 (by decide)⟩
  · exact ⟨5, by decide, R15A.digit3_pow4_pos5_of_class c 190 571 h R15A.four_pow_190_mod729 (by decide)⟩
  · exact ⟨5, by decide, R15A.digit3_pow4_pos5_of_class c 202 607 h R15A.four_pow_202_mod729 (by decide)⟩

/-- Every exponent of a fired class of the monolith's level-5 fire list is hard. -/
theorem monoFire243_hard (c : Nat) (h : monoFire243 c) : hard c := by
  unfold monoFire243 at h
  unfold hard
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

/-- No exponent of a fired class of the monolith's level-5 fire list is an exact survivor. -/
theorem monoFire243_not_mem (c : Nat) (h : monoFire243 c) : c % 243 ∉ rowSurv 5 := by
  intro hm
  obtain ⟨p, hp, hd⟩ := monoFire243_fire c h
  have hq : quietN 6 (c % 243) :=
    ((mem_rowSurv 5 (by decide) (c % 243) (Nat.mod_lt _ (three_pow_pos 5))).mp hm).2
  exact hq p (by omega) (by rw [← digits_mod243 c p (by omega)]; exact hd)

/-- KERNEL RECEIPT. Every one of the monolith's seventeen mod-729 fired classes has the modular
digit 2 in column 6. -/
theorem monoFireList729_filter :
    monoFireList729.filter (fun x => decide (R7B.digitMod x 6 = 2)) = monoFireList729 := by
  decide

/-- THE MONOLITH'S SEVENTEEN FIRED CLASSES FIRE AT COLUMN 6. Every exponent of a fired class of
the monolith's level-6 fire list owns the digit 2 in column 6. -/
theorem monoFire729_fire (c : Nat) (h : monoFire729 c) : d 6 (4 ^ c) = 2 := by
  rw [monoFire729_iff_mem] at h
  have h' : c % 729 ∈ monoFireList729.filter (fun x => decide (R7B.digitMod x 6 = 2)) := by
    rw [monoFireList729_filter]; exact h
  have hd : R7B.digitMod (c % 729) 6 = 2 := of_decide_eq_true (List.mem_filter.mp h').2
  rw [digits_mod729 c 6 (by decide), ← R7B.digitMod_eq]
  exact hd

/-- KERNEL RECEIPT. The monolith's level-5 fire list does not contain the class 118, its level-6
fire list contains 118 but not 361 and 604, its level-6 survivor list contains the dead classes
361 and 604, and all three lifts 118, 361, 604 of the class 118 are dead at column 5: the reading
"every mod-243 survivor class splits into three mod-729 subclasses of which exactly one fires
and the other two survive" fails at the class 118. -/
theorem mono_118_facts : ¬ monoFire243 118 ∧ monoFire729 118 ∧ ¬ monoFire729 361 ∧
    ¬ monoFire729 604 ∧ monoSurv729 361 ∧ monoSurv729 604 ∧ ¬ quietN 7 361 ∧ ¬ quietN 7 604 ∧
    ¬ monoSurv729 118 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · intro h
    exact h 5 (by decide) (dead118 361 (by decide))
  · intro h
    exact h 5 (by decide) (dead118 604 (by decide))

/-- THE CORRECTED LEVEL-5 FIRE LIST: the monolith's thirteen fired classes and the dead class
118 (fourteen classes at the moduli 27, 81, 243). -/
@[reducible] def correctedFire243 (c : Nat) : Prop := monoFire243 c ∨ c % 243 = 118

/-- The corrected fire list is a property of the class modulo 243. -/
theorem correctedFire243_rep (c : Nat) : correctedFire243 (c % 243) ↔ correctedFire243 c := by
  unfold correctedFire243 monoFire243
  have h27 : c % 243 % 27 = c % 27 := Nat.mod_mod_of_dvd c ⟨9, rfl⟩
  have h81 : c % 243 % 81 = c % 81 := Nat.mod_mod_of_dvd c ⟨3, rfl⟩
  have h243 : c % 243 % 243 = c % 243 := Nat.mod_mod_of_dvd c ⟨1, rfl⟩
  simp only [h27, h81, h243]

/-- KERNEL RECEIPT. The hard classes below 243 in the corrected fire list are the 38 fired
classes of `firedList243`. -/
theorem correctedFire243_filter :
    (List.range 243).filter (fun x => decide (correctedFire243 x)) = firedList243 := by
  decide

/-- THE CORRECTED LEVEL-5 FIRE LIST IS EXACT. An exponent is in the corrected fire list exactly
when it is hard and its class modulo 243 is not an exact survivor of level 5: the thirteen
classes of the monolith's list are fired hard classes, the class 118 completes the list. -/
theorem correctedFire243_iff (c : Nat) : correctedFire243 c ↔ (hard c ∧ c % 243 ∉ rowSurv 5) := by
  constructor
  · intro h
    unfold correctedFire243 at h
    rcases h with h | h
    · exact ⟨monoFire243_hard c h, monoFire243_not_mem c h⟩
    · refine ⟨?_, ?_⟩
      · unfold hard
        exact Or.inl (by omega)
      · intro hm
        have hq := ((mem_rowSurv 5 (by decide) (c % 243) (Nat.mod_lt _ (three_pow_pos 5))).mp hm).2
        exact hq 5 (by decide) (by rw [← digits_mod243 c 5 (by decide)]; exact dead118 c h)
  · intro h
    obtain ⟨hhard, hnot⟩ := h
    have hlt : c % 243 < 3 ^ 5 := Nat.mod_lt _ (three_pow_pos 5)
    have hhard' : hard (c % 243) := by
      have hm : c % 243 % 9 = c % 9 := hard_mod 5 c (by decide)
      unfold hard at hhard ⊢
      omega
    have h1 : c % 243 ∈ (List.range 243).filter (fun x => decide (hard x ∧ x ∉ rowSurv 5)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (show c % 243 < 243 from hlt),
        decide_eq_true ⟨hhard', hnot⟩⟩
    rw [firedList243_filter] at h1
    have h2 : c % 243 ∈ (List.range 243).filter (fun x => decide (correctedFire243 x)) := by
      rw [correctedFire243_filter]; exact h1
    exact (correctedFire243_rep c).mp (of_decide_eq_true (List.mem_filter.mp h2).2)

/-! ### Part 5 — the exact row primitive and its receipts -/

/-- THE EXACT ROW PRIMITIVE OF LEVEL n. Every exponent c ≥ 5 of the hard family whose class
modulo 3 ^ n is one of the exact survivors of level n owns the digit 2 at some column beyond n.
The bound is 5 ≤ c: the two paid exponents 1 and 4 are exact survivors at every level and own no
digit 2 at all (`refuted_row_exact_one`). -/
def RowExact (n : Nat) : Prop :=
  ∀ c : Nat, 5 ≤ c → hard c → c % 3 ^ n ∈ rowSurv n → ∃ j, n + 1 ≤ j ∧ d j (4 ^ c) = 2

/-- A class that survives level n has no digit 2 in the columns 0..n. -/
theorem quiet_below_of_mem (n : Nat) (hn : 5 ≤ n) (c : Nat) (hmem : c % 3 ^ n ∈ rowSurv n) :
    ∀ q, q ≤ n → d q (4 ^ c) ≠ 2 := by
  intro q hq
  have hq' := ((mem_rowSurv n hn (c % 3 ^ n) (Nat.mod_lt _ (three_pow_pos n))).mp hmem).2
  rw [R4A.digits_below_mod' n c q hq]
  exact hq' q (by omega)

/-- THE GATE IMPLIES EVERY EXACT ROW PRIMITIVE. For every level n ≥ 5: if no exponent K ≥ 5 has a
quiet power, then every hard exponent c ≥ 5 whose class survives level n owns a digit 2 beyond
column n. -/
theorem rowExact_of_gate (hgate : R1D.Gate) (n : Nat) (hn : 5 ≤ n) : RowExact n := by
  intro c hc hhard hmem
  have hq := quiet_below_of_mem n hn c hmem
  obtain ⟨p, hp⟩ := R1D.exists_digit_of_not_quiet (4 ^ c) (hgate c hc)
  have hnp : ¬ p ≤ n := fun hb => hq p hb hp
  exact ⟨p, by omega, hp⟩

/-- THE CHAIN OF THE EXACT ROW PRIMITIVES. For n ≥ 5, `RowExact n` implies `RowExact (n + 1)`: a
class that survives level n + 1 has no digit 2 in the columns 0..n + 1, and its class modulo
3 ^ n survives level n, so the digit 2 delivered by `RowExact n` lies beyond column n + 1. -/
theorem rowExact_succ (n : Nat) (hn : 5 ≤ n) (h : RowExact n) : RowExact (n + 1) := by
  intro c hc hhard hmem
  have hq := quiet_below_of_mem (n + 1) (by omega) c hmem
  have hmemn : c % 3 ^ n ∈ rowSurv n := by
    refine (mem_rowSurv n hn (c % 3 ^ n) (Nat.mod_lt _ (three_pow_pos n))).mpr ⟨?_, ?_⟩
    · have hm : c % 3 ^ n % 9 = c % 9 := hard_mod n c (by omega)
      unfold hard at hhard ⊢
      omega
    · intro q hq'
      rw [← R4A.digits_below_mod' n c q (by omega)]
      exact hq q (by omega)
  obtain ⟨j, hj, hd⟩ := h c hc hhard hmemn
  have hnp : ¬ j ≤ n + 1 := fun hb => hq j hb hd
  exact ⟨j, by omega, hd⟩

/-- `RowExact 5` implies `RowExact 6`. -/
theorem rowExact_six_of_five (h : RowExact 5) : RowExact 6 := rowExact_succ 5 (by decide) h

/-- `RowExact 6` implies `RowExact 7`. -/
theorem rowExact_seven_of_six (h : RowExact 6) : RowExact 7 := rowExact_succ 6 (by decide) h

/-- `RowExact 5` implies `RowExact 7`. -/
theorem rowExact_seven_of_five (h : RowExact 5) : RowExact 7 :=
  rowExact_seven_of_six (rowExact_six_of_five h)

/-- THE ROW-WORD FIRE IS A DIGIT 2 OF THE POWER. For every core the monolith's row-word fire (some
depth j with `2 * 3 ^ j ≤ omegaCutWord 0 core % 3 ^ (j + 1)`) and a digit 2 of 4 ^ core in a
column 1 + j are equivalent statements. -/
theorem row_fire_iff (core : Nat) :
    (∃ j, 2 * 3 ^ j ≤ R8C.omegaCutWord 0 core % 3 ^ (j + 1)) ↔
      (∃ j, d (1 + j) (4 ^ core) = 2) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h
    exact ⟨j, R15A.omega_row_level_digit_two core j hj⟩
  · intro h
    obtain ⟨j, hj⟩ := h
    have hc := R8C.cut_digits 0 core j
    simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at hc
    rw [hj] at hc
    refine ⟨j, ?_⟩
    have hs := R1B.mod_split (R8C.omegaCutWord 0 core) j
    rw [hc.symm] at hs
    calc 2 * 3 ^ j = 3 ^ j * 2 := Nat.mul_comm _ _
      _ ≤ 3 ^ j * 2 + R8C.omegaCutWord 0 core % 3 ^ j := Nat.le_add_right _ _
      _ = R8C.omegaCutWord 0 core % 3 ^ (j + 1) := hs.symm

/-- THE WEAKNESS RECEIPT AT LEVEL 243. `RowExact 5` implies the monolith's shrunk row input
`R15A.tailF_row_primitive_mod243`: every survivor class of the monolith that is not the dead
class 118 is an exact survivor of level 5, and the dead class 118 is killed at column 5. -/
theorem mono243_of_exact5 (h : RowExact 5) : R15A.tailF_row_primitive_mod243 := by
  intro core hK hfree hclass
  have hmono : monoSurv243 core := (monoSurv243_iff_r15a core).mpr hclass
  rcases (monoSurv243_iff core).mp hmono with hmem | h118
  · have hlt : core % 3 ^ 5 < 3 ^ 5 := Nat.mod_lt _ (three_pow_pos 5)
    have hhard' := ((mem_rowSurv 5 (by decide) (core % 3 ^ 5) hlt).mp hmem).1
    have hhard : hard core := by
      have hm : core % 3 ^ 5 % 9 = core % 9 := hard_mod 5 core (by decide)
      unfold hard at hhard' ⊢
      omega
    obtain ⟨j, hj, hd⟩ := h core (by omega) hhard hmem
    refine (row_fire_iff core).mpr ⟨j - 1, ?_⟩
    rw [show 1 + (j - 1) = j from by omega]
    exact hd
  · refine (row_fire_iff core).mpr ⟨4, ?_⟩
    exact dead118 core h118

/-- The monolith's level-six shrunk row input (`tailF_row_primitive_mod729`), verbatim. -/
def monoRowPrim729 : Prop :=
  ∀ core : Nat, 500 < core → ¬ 3 ∣ core → monoSurv729 core →
    ∃ j : Nat, 2 * 3 ^ j ≤ R8C.omegaCutWord 0 core % 3 ^ (j + 1)

/-- The monolith's level-seven shrunk row input (`tailF_row_primitive_mod2187`), verbatim. -/
def monoRowPrim2187 : Prop :=
  ∀ core : Nat, 500 < core → ¬ 3 ∣ core → monoSurv2187 core →
    ∃ j : Nat, 2 * 3 ^ j ≤ R8C.omegaCutWord 0 core % 3 ^ (j + 1)

/-- THE WEAKNESS RECEIPT AT LEVEL 729. `RowExact 6` implies the monolith's level-six shrunk row
input: every survivor class of the monolith that is not one of the dead classes 361 and 604 is an
exact survivor of level 6, and the dead classes are killed at column 5. -/
theorem mono729_of_exact6 (h : RowExact 6) : monoRowPrim729 := by
  intro core hK hfree hclass
  rcases (monoSurv729_iff core).mp hclass with hmem | h361 | h604
  · have hlt : core % 3 ^ 6 < 3 ^ 6 := Nat.mod_lt _ (three_pow_pos 6)
    have hhard' := ((mem_rowSurv 6 (by decide) (core % 3 ^ 6) hlt).mp hmem).1
    have hhard : hard core := by
      have hm : core % 3 ^ 6 % 9 = core % 9 := hard_mod 6 core (by decide)
      unfold hard at hhard' ⊢
      omega
    obtain ⟨j, hj, hd⟩ := h core (by omega) hhard hmem
    refine (row_fire_iff core).mpr ⟨j - 1, ?_⟩
    rw [show 1 + (j - 1) = j from by omega]
    exact hd
  · exact (row_fire_iff core).mpr ⟨4, dead118 core (by omega)⟩
  · exact (row_fire_iff core).mpr ⟨4, dead118 core (by omega)⟩

/-- THE WEAKNESS RECEIPT AT LEVEL 2187. `RowExact 7` implies the monolith's level-seven shrunk row
input: every survivor class of the monolith that is not one of the dead classes 361, 604, 1819
and 2062 is an exact survivor of level 7, and the dead classes are killed at column 5. -/
theorem mono2187_of_exact7 (h : RowExact 7) : monoRowPrim2187 := by
  intro core hK hfree hclass
  rcases (monoSurv2187_iff core).mp hclass with hmem | h361 | h604 | h1819 | h2062
  · have hlt : core % 3 ^ 7 < 3 ^ 7 := Nat.mod_lt _ (three_pow_pos 7)
    have hhard' := ((mem_rowSurv 7 (by decide) (core % 3 ^ 7) hlt).mp hmem).1
    have hhard : hard core := by
      have hm : core % 3 ^ 7 % 9 = core % 9 := hard_mod 7 core (by decide)
      unfold hard at hhard' ⊢
      omega
    obtain ⟨j, hj, hd⟩ := h core (by omega) hhard hmem
    refine (row_fire_iff core).mpr ⟨j - 1, ?_⟩
    rw [show 1 + (j - 1) = j from by omega]
    exact hd
  · exact (row_fire_iff core).mpr ⟨4, dead118 core (by omega)⟩
  · exact (row_fire_iff core).mpr ⟨4, dead118 core (by omega)⟩
  · exact (row_fire_iff core).mpr ⟨4, dead118 core (by omega)⟩
  · exact (row_fire_iff core).mpr ⟨4, dead118 core (by omega)⟩

/-- THE EXACT ROW PRIMITIVE AND THE TOWER PRIMITIVE GIVE THE GATE. If the tower primitive of the
monolith holds and every hard exponent c ≥ 5 whose class survives level 5 owns a digit 2 beyond
column 5, then no exponent K ≥ 5 has a quiet power.  (The proof follows
`R15A.tailF_of_tower_and_row_mod243`: a quiet power K = 3 ^ s * core with 3 ∤ core has the sheet
class of its core; at sheet zero the core is hard and its class survives level 5, so `RowExact 5`
kills it; at a sheet s ≥ 1 the core is 4 or 7 modulo 9, the tower primitive fires the cut word
in its deep tail, and the extended observation law kills the power.) -/
theorem exact_row_tower (hTower : R15A.tailF_tower_primitive) (hRow : RowExact 5) : R1D.Gate := by
  intro K hK hq
  obtain ⟨hm, hc3⟩ := v3_spec K (by omega)
  have hcore : ¬ 3 ∣ K / 3 ^ v3 K := fun hd => hc3 (Nat.dvd_iff_mod_eq_zero.mp hd)
  have hq' : ∀ p, d p (4 ^ (3 ^ v3 K * (K / 3 ^ v3 K))) ≠ 2 := by
    intro p
    rw [← hm]
    exact hq p
  obtain ⟨hres, _hB1, _hB2, _hC, _hE, hD⟩ :=
    R8C.tail_clauses_of_quiet (v3 K) (K / 3 ^ v3 K) hcore hq'
  rcases Nat.eq_zero_or_pos (v3 K) with hs0 | hs1
  · simp only [hs0, Nat.pow_zero, Nat.one_mul, Nat.div_one] at hres
    have hhard : hard K := by
      rcases hres with h4 | ⟨_, h1⟩ | ⟨h1s, _⟩
      · exact Or.inr h4
      · exact Or.inl h1
      · exact absurd h1s (by omega)
    have hhard' : hard (K % 3 ^ 5) := by
      have hm : K % 3 ^ 5 % 9 = K % 9 := hard_mod 5 K (by decide)
      unfold hard at hhard ⊢
      omega
    have hmem : K % 3 ^ 5 ∈ rowSurv 5 := by
      refine (mem_rowSurv 5 (by decide) (K % 3 ^ 5) (Nat.mod_lt _ (three_pow_pos 5))).mpr
        ⟨hhard', ?_⟩
      intro q hq6
      rw [← R4A.digits_below_mod' 5 K q (by omega)]
      exact hq q
    obtain ⟨j, _, hj⟩ := hRow K hK hhard hmem
    exact hq j hj
  · have hc47 : (K / 3 ^ v3 K) % 9 = 4 ∨ (K / 3 ^ v3 K) % 9 = 7 := by
      rcases hres with h4 | ⟨hs0', _⟩ | ⟨_, h7⟩
      · exact Or.inl h4
      · exact absurd hs0' (by omega)
      · exact Or.inr h7
    obtain ⟨i, _, hfire⟩ := hTower (v3 K) (K / 3 ^ v3 K) hs1 hcore hc47 hD
    have hd := R15A.tower_observation_digit_two (v3 K) (K / 3 ^ v3 K) i hfire
    have hK' : 4 ^ K = 4 ^ (3 ^ v3 K * (K / 3 ^ v3 K)) := congrArg (fun k : Nat => 4 ^ k) hm
    refine hq (v3 K + 1 + i) ?_
    rw [hK']
    exact hd

/-- The composed receipt: the tower primitive, the weakness receipt at level 243 and the
composition of the lane give the gate. -/
theorem gate_of_tower_and_exact5_composed (hTower : R15A.tailF_tower_primitive)
    (hRow : RowExact 5) : R1D.Gate :=
  R8C.tailF_iff_gate.mp (R15A.tailF_of_tower_and_row_mod243 hTower (mono243_of_exact5 hRow))

/-- REFUTED FORM. "For every 1 ≤ c with hard c and c % 3 ^ 5 ∈ rowSurv 5 there is a column j ≥ 6
with digit j of 4 ^ c equal to 2" is false; its smallest counterexample is c = 1 (the exponent
1 is hard, its class survives level 5, and 4 ^ 1 = 4 = 11₃ owns no digit 2 at all; the other
counterexample is c = 4).  `RowExact n` therefore carries the bound 5 ≤ c. -/
theorem refuted_row_exact_one :
    ¬ (∀ c : Nat, 1 ≤ c → hard c → c % 3 ^ 5 ∈ rowSurv 5 → ∃ j, 5 + 1 ≤ j ∧ d j (4 ^ c) = 2) := by
  intro h
  obtain ⟨j, _, hd⟩ := h 1 (by decide) (by decide) (by decide)
  have hq : R1D.quiet 4 := R4D.quiet_of_window 4 2 (by decide) (by decide)
  rw [show (4 : Nat) ^ 1 = 4 from rfl] at hd
  exact hq j hd

/-! ### Part 6 — the two-children law at the row level -/

/-- THE TWO-CHILDREN LAW. For every class c that is quiet below column n + 1 there is exactly one
lift among `lift n c 0`, `lift n c 1`, `lift n c 2` that fails to be quiet below column n + 2:
the failing lift is the one whose column n + 1 is (a + t) % 3 = 2, where a is column n + 1 of
4 ^ c (and it is the only one).  (The law needs neither the hard family nor a bound on n.) -/
theorem two_children_unique (n c : Nat) (hq : quietN (n + 1) c) :
    ∃ u, u < 3 ∧ ¬ quietN (n + 2) (lift n c u) ∧
      ∀ t, t < 3 → ¬ quietN (n + 2) (lift n c t) → t = u := by
  have key : ∀ t : Nat, (¬ quietN (n + 2) (lift n c t) ↔ (d (n + 1) (4 ^ c) + t) % 3 = 2) := by
    intro t
    rw [quiet_lift_iff, odometer]
    constructor
    · intro h
      by_cases h2 : (d (n + 1) (4 ^ c) + t) % 3 = 2
      · exact h2
      · exact absurd ⟨hq, h2⟩ h
    · intro h hc
      exact hc.2 h
  have ha := digit_lt (n + 1) (4 ^ c)
  rcases (show d (n + 1) (4 ^ c) = 0 ∨ d (n + 1) (4 ^ c) = 1 ∨ d (n + 1) (4 ^ c) = 2 by omega) with
    h0 | h1 | h2
  · refine ⟨2, ⟨by decide, (key 2).mpr (by simp [h0])⟩, ?_⟩
    intro t ht3 hfail
    have h := (key t).mp hfail
    rw [h0] at h
    omega
  · refine ⟨1, ⟨by decide, (key 1).mpr (by simp [h1])⟩, ?_⟩
    intro t ht3 hfail
    have h := (key t).mp hfail
    rw [h1] at h
    omega
  · refine ⟨0, ⟨by decide, (key 0).mpr (by simp [h2])⟩, ?_⟩
    intro t ht3 hfail
    have h := (key t).mp hfail
    rw [h2] at h
    omega

/-- THE TWO-CHILDREN LAW AT THE ROW LEVEL. For every level n ≥ 2 and every exact survivor c of
level n (c < 3 ^ n, hard, quiet below column n + 1) exactly one of the three lifts
`lift n c 0`, `lift n c 1`, `lift n c 2` fails to be quiet below column n + 2; the other two
are exact survivors of level n + 1 (`mem_lifts`, `hard_lift`). -/
theorem row_two_children (n c : Nat) (_hn : 2 ≤ n) (_hc : c < 3 ^ n) (_hhard : hard c)
    (hq : quietN (n + 1) c) :
    ∃ u, u < 3 ∧ ¬ quietN (n + 2) (lift n c u) ∧
      ∀ t, t < 3 → ¬ quietN (n + 2) (lift n c t) → t = u :=
  two_children_unique n c hq

/-! ### Audit: axioms of the main theorems -/

#print axioms dead118
#print axioms dead118_lifts
#print axioms dead_extra
#print axioms mem_liftStep
#print axioms liftStep_length
#print axioms mem_lifts
#print axioms length_lifts
#print axioms rowSurv_succ
#print axioms rowSurvN_zero_filter
#print axioms mem_rowSurvN_zero
#print axioms mem_rowSurvN
#print axioms mem_rowSurv_full
#print axioms mem_rowSurv
#print axioms mem_rowSurv_iff_surv
#print axioms length_rowSurvN
#print axioms length_rowSurv
#print axioms rowSurv_six_sorted
#print axioms rowSurv_seven_sorted
#print axioms rowSurv_eight_sorted
#print axioms digits_mod243
#print axioms digits_mod729
#print axioms fire243
#print axioms firedList243_filter
#print axioms firedList243_length
#print axioms die3_receipt
#print axioms die4_receipt
#print axioms die5_receipt
#print axioms fired_classes_fourteen
#print axioms monoSurv243_iff_r15a
#print axioms monoFire243_iff_r15a
#print axioms monoSurv243_iff_mem
#print axioms monoSurv729_iff_mem
#print axioms monoSurv2187_iff_mem
#print axioms monoFire729_iff_mem
#print axioms monoList243_sub
#print axioms rowSurv5_sub
#print axioms monoList729_sub
#print axioms rowSurv6_sub
#print axioms monoList2187_sub
#print axioms rowSurv7_sub
#print axioms monoSurv243_iff
#print axioms monoSurv729_iff
#print axioms monoSurv2187_iff
#print axioms monoSurv_extra_dead
#print axioms monoSurv243_hard
#print axioms monoSurv729_hard
#print axioms monoFire243_fire
#print axioms monoFire243_hard
#print axioms monoFire243_not_mem
#print axioms monoFireList729_filter
#print axioms monoFire729_fire
#print axioms mono_118_facts
#print axioms correctedFire243_rep
#print axioms correctedFire243_filter
#print axioms correctedFire243_iff
#print axioms quiet_below_of_mem
#print axioms rowExact_of_gate
#print axioms rowExact_succ
#print axioms rowExact_six_of_five
#print axioms rowExact_seven_of_six
#print axioms rowExact_seven_of_five
#print axioms row_fire_iff
#print axioms mono243_of_exact5
#print axioms mono729_of_exact6
#print axioms mono2187_of_exact7
#print axioms exact_row_tower
#print axioms gate_of_tower_and_exact5_composed
#print axioms refuted_row_exact_one
#print axioms two_children_unique
#print axioms row_two_children
#print axioms hard_lift
#print axioms hard_mod

end R17B
