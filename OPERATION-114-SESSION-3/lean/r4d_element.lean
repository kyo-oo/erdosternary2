import r3a_descent
import r4c2_modpow

set_option maxHeartbeats 4000000
set_option maxRecDepth 500000

/-!
r4d_element.lean — SELECTOR ROUND r4d — THE ELEMENT LAWS OF THE ETERNAL SHADOWS ON THE CORE LANE
(Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1a_roof`, `r1b_runs`, `r1c_tree_gate`,
`r2a_guarded`, `r2b_least`, `r3a_descent` through `r3a_descent`, and `r4c2_modpow` since round r8b).
No placeholders, no new axioms, no kernel-bypass tactics.  Kernel evaluation is used on closed
constants only: the level-8 table of the survivor tree (`surv 8`), the level-13 candidates filtered
from it, the count of the killed classes, and one explicit digit per killed candidate.  Since round
r8b every kernel evaluation reads the digits of 4 ^ K through modular exponentiation
(`R4C2.survM`, the modular mirror of the tree, and `R4C2.digitMod`); no power 4 ^ K is formed and
this file sets no `exponentiation.threshold` (its former value 1000000 is withdrawn).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.
`quiet x` : no ternary digit of x equals 2 (the expression `quiet` of R1A, R1C, R1D).
`Shadow m` : the monolith's `EternallyShadowed m`, namely `quiet (4 ^ m)`.
`surv (L + 1)` : level L + 1 of the survivor tree of `quiet_tree.lean` — the 2 ^ L residues
mod 3 ^ L whose power of 4 has no digit 2 in columns 0..L (`surv_mem`, `surv_length`).

Part 0 — windows and vanishing digits:
  * `quiet_of_window`             : the bounded-window collapse of the monolith (a number below
                                    3 ^ k is quiet when its columns 0..k-1 avoid the digit 2);
  * `four_pow_lt_two_mul_add_one` : 4 ^ m < 3 ^ (2 * m + 1) for every m;
  * `digit_zero_of_ge`            : for K ≥ 1 every digit of 4 ^ K at a column ≥ 2 * K is zero.
Part 1 — the element law:
  * `shadow_iff_levels`           : `Shadow m ↔ ∀ L, m % 3 ^ L ∈ surv (L + 1)`.
Part 2 — the integer forms:
  * `shadow_in_level`             : a shadow below 3 ^ L is itself a member of level L + 1;
  * `shadow_is_element`           : the remainder m % 3 ^ L is a member of level L + 1;
  * `shadow_is_element_int`       : the same with the list facts (2 ^ L entries, remainder below
                                    3 ^ L, m is a lifted survivor point);
  * `shadow_point_within`         : the level-(L + 1) survivor point nearest below m is within
                                    3 ^ L of m (for a shadow it is m itself).
Part 3 — the level-seven class constraint:
  * `surv8_eq`                    : `surv 8` is the explicit 128-entry list `level8`;
  * `shadow_survivor_seven`       : every shadow has its residue mod 2187 in `level8`;
  * `loud_of_residue`             : the other 2059 residue classes mod 2187 contain no shadow;
  * `killed_classes_count`        : the count of the killed classes is 2059.
Part 4 — the shadows below 3 ^ 7 = 2187, by the window law at depth 13:
  * `candidates13_eq`             : the members of the level-8 table that pass column 12 are
                                    sixteen explicit numbers;
  * `mem_surv13_iff`              : below 2187 these are exactly the members of level 13;
  * `candidates13_loud`           : thirteen of them are killed by an explicit digit 2.
Part 5 — the three paid shadows: `shadow_zero`, `shadow_one`, `shadow_four` (and the two loud
exponents below five: `loud_two`, `loud_three`).
Part 6 — the conclusions:
  * `shadow_below_three_pow`      : the shadows below 2187 are exactly 0, 1, 4;
  * `shadow_set_iff_exhibited`    : `(∀ m, Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4) ↔ R1D.ErdosTernary2`.

Refuted forms (see the comments at the theorems):
  * `2 * K ≤ p → d p (4 ^ K) = 0` without `1 ≤ K` is false at K = 0, p = 0 (d 0 1 = 1);
  * "the largest list element of level L + 1 below a shadow m is within 3 ^ L of m" is false at
    m = 1, L = 0 (`surv 1 = [0]`, distance 1 = 3 ^ 0) and at m = 4, L = 1 (`surv 2 = [0, 1]`,
    distance 3 = 3 ^ 1); the true form counts the lifted class points (`shadow_point_within`).

Every statement was checked with exact integer arithmetic (`../scripts/r4d_check.py`).
-/

namespace R4D

/-- All ternary digits of x lie in {0, 1} (the expression `quiet` of R1A, R1C and R1D). -/
def quiet (x : Nat) : Prop := ∀ p, d p x ≠ 2

/-- The eternal shadows of the monolith (`GSTShadowExhibited.EternallyShadowed`): m is a shadow
when its power 4 ^ m has no ternary digit 2. -/
def Shadow (m : Nat) : Prop := quiet (4 ^ m)

/-! ### Part 0 — windows and vanishing digits -/

/-- THE BOUNDED-WINDOW COLLAPSE (the monolith's `eternally_shadowed_iff_bounded_window`).  A
number below 3 ^ k is quiet as soon as its columns 0..k-1 avoid the digit 2: every column at or
above k carries the digit 0. -/
theorem quiet_of_window (x k : Nat) (hx : x < 3 ^ k) (h : ∀ p, p < k → d p x ≠ 2) : quiet x := by
  intro p
  by_cases hlt : p < k
  · exact h p hlt
  · have hxp : x < 3 ^ p := Nat.lt_of_lt_of_le hx (R1C.three_pow_le_of_le (by omega))
    rw [R1C.digit_zero_of_lt hxp]
    exact (by decide : (0 : Nat) ≠ 2)

/-- For every exponent m the power 4 ^ m is below 3 ^ (2 * m + 1): `R1C.four_pow_lt` for m ≥ 1
and 1 < 3 for m = 0. -/
theorem four_pow_lt_two_mul_add_one (m : Nat) : 4 ^ m < 3 ^ (2 * m + 1) := by
  by_cases hm : m = 0
  · subst hm
    decide
  · exact Nat.lt_of_lt_of_le (R1C.four_pow_lt m (by omega)) (R1C.three_pow_le_of_le (by omega))

/-- VANISHING DIGITS.  For K ≥ 1 every digit of 4 ^ K at a column p ≥ 2 * K is zero (since
4 ^ K < 3 ^ (2 * K) ≤ 3 ^ p).  The hypothesis 1 ≤ K is necessary: without it the statement is
false, and its smallest counterexample is K = 0, p = 0, where d 0 (4 ^ 0) = d 0 1 = 1. -/
theorem digit_zero_of_ge (K p : Nat) (hK : 1 ≤ K) (hp : 2 * K ≤ p) : d p (4 ^ K) = 0 :=
  R1C.digit_zero_of_lt (Nat.lt_of_lt_of_le (R1C.four_pow_lt K hK) (R1C.three_pow_le_of_le hp))

/-! ### Part 1 — a shadow is a surviving class at every level -/

/-- THE ELEMENT LAW (the monolith's `shadow_class_all_levels`, as an equivalence).  m is a shadow
exactly when its residue modulo 3 ^ L is a member of level L + 1 of the survivor tree for every
L.  From left to right this is `R1C.quiet_surv_mod`; from right to left the level L = 2 * m
gives the digits of 4 ^ m below column 2 * m + 1, and every digit at or above that column
vanishes (`four_pow_lt_two_mul_add_one`, `quiet_of_window`). -/
theorem shadow_iff_levels (m : Nat) : Shadow m ↔ ∀ L, m % 3 ^ L ∈ surv (L + 1) := by
  constructor
  · intro h L
    exact R1C.quiet_surv_mod L m h
  · intro h
    have hmem := h (2 * m)
    have hq1 : quietN (2 * m + 1) (m % 3 ^ (2 * m)) := ((surv_mem (2 * m) _).mp hmem).2
    have hq2 : quietN (2 * m + 1) m := (R1C.quietN_mod (2 * m) m).mp hq1
    exact quiet_of_window (4 ^ m) (2 * m + 1) (four_pow_lt_two_mul_add_one m) hq2

/-! ### Part 2 — the integer forms of the element law -/

/-- THE SHADOW BELOW THE PERIOD (the monolith's `shadow_is_element`): a shadow m smaller than
3 ^ L is itself a member of level L + 1 of the survivor tree. -/
theorem shadow_in_level (m L : Nat) (h : Shadow m) (hL : m < 3 ^ L) : m ∈ surv (L + 1) := by
  have hmem := (shadow_iff_levels m).mp h L
  rwa [Nat.mod_eq_of_lt hL] at hmem

/-- THE SHADOW IS A LIST ELEMENT AT EVERY SCALE.  When 3 ^ L ≤ m the survivor list of level
L + 1 contains the remainder m % 3 ^ L.  The hypothesis 3 ^ L ≤ m belongs to the statement; the
law holds for every m (`shadow_iff_levels`). -/
theorem shadow_is_element (m L : Nat) (h : Shadow m) (hm : 3 ^ L ≤ m) :
    m % 3 ^ L ∈ surv (L + 1) := by
  have _hm : 3 ^ L ≤ m := hm
  exact (shadow_iff_levels m).mp h L

/-- INTEGER FORM OF THE ELEMENT LAW.  For a shadow m with 3 ^ L ≤ m: the survivor list of level
L + 1 has 2 ^ L entries; it contains the remainder r = m % 3 ^ L, which is below 3 ^ L; and m is
itself a lifted survivor point of that level, m = r + 3 ^ L * t with t ≥ 1. -/
theorem shadow_is_element_int (m L : Nat) (h : Shadow m) (hm : 3 ^ L ≤ m) :
    (surv (L + 1)).length = 2 ^ L ∧
      (m % 3 ^ L ∈ surv (L + 1) ∧ m % 3 ^ L < 3 ^ L) ∧
      ∃ t, 1 ≤ t ∧ m = m % 3 ^ L + 3 ^ L * t := by
  refine ⟨surv_length L, ⟨shadow_is_element m L h hm, Nat.mod_lt _ (three_pow_pos L)⟩,
    ⟨m / 3 ^ L, ?_, (Nat.mod_add_div m (3 ^ L)).symm⟩⟩
  rcases Nat.lt_or_ge (m / 3 ^ L) 1 with h0 | h
  · exfalso
    have hz : m / 3 ^ L = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
    have hdm : 3 ^ L * (m / 3 ^ L) + m % 3 ^ L = m := Nat.div_add_mod m (3 ^ L)
    have hlt : m % 3 ^ L < 3 ^ L := Nat.mod_lt m (three_pow_pos L)
    rw [hz, Nat.mul_zero, Nat.zero_add] at hdm
    rw [hdm] at hlt
    exact absurd hlt (Nat.not_lt.mpr hm)
  · exact h

/-- THE SURVIVOR NEAREST BELOW A SHADOW.  The class points of level L + 1 are the numbers
r + 3 ^ L * t with r a member of `surv (L + 1)`.  For a shadow m the class point nearest below m
(m included) is within distance < 3 ^ L of m: it is m itself (t = m / 3 ^ L).  The reading "the
largest LIST element r of level L + 1 with r ≤ m is within 3 ^ L of m" is false: its smallest
counterexample is m = 1, L = 0 (`surv 1 = [0]`, the element 0 is at distance 1 = 3 ^ 0), and for
L ≥ 1 it fails at m = 4, L = 1 (`surv 2 = [0, 1]`, the element 1 is at distance 3 = 3 ^ 1). -/
theorem shadow_point_within (m L : Nat) (h : Shadow m) :
    ∃ r t, r ∈ surv (L + 1) ∧ r + 3 ^ L * t ≤ m ∧ m < r + 3 ^ L * t + 3 ^ L := by
  refine ⟨m % 3 ^ L, m / 3 ^ L, (shadow_iff_levels m).mp h L, ?_, ?_⟩
  · exact Nat.le_of_eq (Nat.mod_add_div m (3 ^ L))
  · have hlt : m % 3 ^ L < 3 ^ L := Nat.mod_lt m (three_pow_pos L)
    have hdm : m % 3 ^ L + 3 ^ L * (m / 3 ^ L) = m := Nat.mod_add_div m (3 ^ L)
    omega

/-! ### Part 3 — the level-seven class constraint -/

/-- The 128 members of level 8 of the survivor tree — the residues r modulo 2187 = 3 ^ 7 whose
power 4 ^ r has no digit 2 in columns 0..7 — in the list order of `surv`. -/
def level8 : List Nat :=
  [0, 729, 972, 1701, 324, 1782, 567, 1296, 837, 1566, 594, 2052, 189, 1647, 432, 1161,
    36, 1494, 522, 1251, 927, 1656, 441, 1899, 63, 792, 1035, 1764, 387, 1845, 630, 1359,
    12, 741, 1227, 1956, 93, 822, 1065, 1794, 120, 849, 1092, 1821, 1173, 1902, 687, 2145,
    1101, 1830, 615, 2073, 939, 1668, 696, 2154, 318, 1047, 1290, 2019, 237, 966, 1452,
    2181, 1, 730, 244, 973, 82, 1540, 325, 1783, 757, 1486, 514, 1243, 109, 838, 595,
    2053, 739, 1468, 496, 1225, 1144, 1873, 1387, 2116, 280, 1009, 523, 1252, 928, 1657,
    1171, 1900, 4, 733, 247, 976, 166, 1624, 1381, 2110, 1003, 1732, 1246, 1975, 193,
    922, 436, 1165, 13, 1471, 1228, 1957, 94, 823, 580, 2038, 40, 1498, 283, 1741, 121,
    850, 364, 1093]

/-- The table has 128 entries. -/
theorem level8_length : level8.length = 128 := by rfl

/-- THE LEVEL-SEVEN TABLE.  Level 8 of the survivor tree is the explicit list `level8`.
The kernel evaluates the modular mirror `R4C2.survM 8` of the table, which is the table itself
(`R4C2.survM_eq 8`): 8 modular digits per lift, each read from the residue of 4 ^ K modulo
3 ^ 9 by modular exponentiation, for the 3 lifts of each of the 64 classes of level 7 and below.
No power 4 ^ K is formed and no `exponentiation.threshold` is needed. -/
theorem surv8_eq : surv 8 = level8 := by
  have h : R4C2.survM 8 = level8 := by rfl
  exact (R4C2.survM_eq 8).trans h

/-- THE LEVEL-SEVEN CLASS CONSTRAINT (the monolith's `shadow_survivor_seven`).  Every shadow
m ≥ 5 has its residue modulo 2187 in the level-8 table.  The hypothesis 5 ≤ m belongs to the
statement; the law holds for every m. -/
theorem shadow_survivor_seven (m : Nat) (hm : 5 ≤ m) (h : Shadow m) : m % 2187 ∈ level8 := by
  have _hm : 5 ≤ m := hm
  have h37 : (3 : Nat) ^ 7 = 2187 := by decide
  have h1 : m % 3 ^ 7 ∈ surv 8 := (shadow_iff_levels m).mp h 7
  rw [h37, surv8_eq] at h1
  exact h1

/-- UNIVERSAL KILL OF EVERY OTHER CLASS.  A residue r < 2187 outside the level-8 table kills its
whole residue class: no number r + 2187 * t (t arbitrary) is a shadow, because the residue of such
a number modulo 2187 is r and a shadow has its residue in the table. -/
theorem loud_of_residue (r : Nat) (hr : r < 2187) (h : r ∉ level8) (t : Nat) :
    ¬ Shadow (r + 2187 * t) := by
  intro hs
  have h1 := (shadow_iff_levels _).mp hs 7
  have h37 : (3 : Nat) ^ 7 = 2187 := by decide
  have h2 : (r + 2187 * t) % 3 ^ 7 = r := by
    rw [h37, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [h2, surv8_eq] at h1
  exact h h1

/-- The list of the killed residues: a number is in it exactly when it is below 2187 and outside
the level-8 table. -/
theorem mem_killed_iff (r : Nat) :
    r ∈ (List.range 2187).filter (fun r => decide (r ∉ level8)) ↔ (r < 2187 ∧ r ∉ level8) := by
  rw [List.mem_filter, List.mem_range, decide_eq_true_iff]

/-- COUNT OF THE KILLED CLASSES.  2059 of the 2187 residue classes modulo 2187 are outside the
level-8 table (2187 - 128 = 2059).  The kernel evaluates the length of the closed list. -/
theorem killed_classes_count :
    ((List.range 2187).filter (fun r => decide (r ∉ level8))).length = 2059 := by rfl

/-! ### Part 4 — the shadows below 3 ^ 7 = 2187 -/

/-- The level-13 candidates below 2187: the members of the level-8 table whose power of 4 passes
columns 0..12 as well.  A member of level 13 below 2187 reduces to a member of level 8
(`R1C.surv_mono`), so these are exactly the members of level 13 below 2187. -/
def candidates13 : List Nat :=
  [0, 567, 432, 630, 1227, 93, 822, 939, 1668, 1, 496, 4, 166, 1732, 1228, 1741]

/-- THE WINDOW LAW AT DEPTH 13.  The members of level 8 that pass column 12 are exactly the
sixteen numbers of `candidates13`.  The digit filter on the tree is the modular filter on the
mirror (`R4C2.filter_quietMod`); the kernel evaluates the closed list: thirteen fixed modular
digits for each of the 128 fixed exponents of the table (moduli up to 3 ^ 14). -/
theorem candidates13_eq : (surv 8).filter (fun c => quietB 13 c) = candidates13 := by
  have h : (R4C2.survM 8).filter (fun c => R4C2.quietMod 13 c) = candidates13 := by rfl
  exact (R4C2.filter_quietMod 8 13).trans h

/-- THE THIRTEEN KILLS.  Every candidate other than 0, 1, 4 is loud: its power of 4 carries the
digit 2 at an explicit column (one kernel evaluation of a modular digit per constant,
`R4C2.digit_two_of_mod`). -/
theorem candidates13_loud : ∀ c ∈ candidates13, c ≠ 0 → c ≠ 1 → c ≠ 4 → ¬ quiet (4 ^ c) := by
  intro c hc h0 h1 h4
  unfold candidates13 at hc
  rcases List.mem_cons.mp hc with rfl | hc1
  · exact absurd rfl h0
  rcases List.mem_cons.mp hc1 with rfl | hc2
  · exact fun hq => hq 21 (R4C2.digit_two_of_mod 567 21 (by decide))
  rcases List.mem_cons.mp hc2 with rfl | hc3
  · exact fun hq => hq 14 (R4C2.digit_two_of_mod 432 14 (by decide))
  rcases List.mem_cons.mp hc3 with rfl | hc4
  · exact fun hq => hq 13 (R4C2.digit_two_of_mod 630 13 (by decide))
  rcases List.mem_cons.mp hc4 with rfl | hc5
  · exact fun hq => hq 13 (R4C2.digit_two_of_mod 1227 13 (by decide))
  rcases List.mem_cons.mp hc5 with rfl | hc6
  · exact fun hq => hq 13 (R4C2.digit_two_of_mod 93 13 (by decide))
  rcases List.mem_cons.mp hc6 with rfl | hc7
  · exact fun hq => hq 15 (R4C2.digit_two_of_mod 822 15 (by decide))
  rcases List.mem_cons.mp hc7 with rfl | hc8
  · exact fun hq => hq 15 (R4C2.digit_two_of_mod 939 15 (by decide))
  rcases List.mem_cons.mp hc8 with rfl | hc9
  · exact fun hq => hq 16 (R4C2.digit_two_of_mod 1668 16 (by decide))
  rcases List.mem_cons.mp hc9 with rfl | hc10
  · exact absurd rfl h1
  rcases List.mem_cons.mp hc10 with rfl | hc11
  · exact fun hq => hq 13 (R4C2.digit_two_of_mod 496 13 (by decide))
  rcases List.mem_cons.mp hc11 with rfl | hc12
  · exact absurd rfl h4
  rcases List.mem_cons.mp hc12 with rfl | hc13
  · exact fun hq => hq 15 (R4C2.digit_two_of_mod 166 15 (by decide))
  rcases List.mem_cons.mp hc13 with rfl | hc14
  · exact fun hq => hq 13 (R4C2.digit_two_of_mod 1732 13 (by decide))
  rcases List.mem_cons.mp hc14 with rfl | hc15
  · exact fun hq => hq 13 (R4C2.digit_two_of_mod 1228 13 (by decide))
  rcases List.mem_singleton.mp hc15 with rfl
  · exact fun hq => hq 14 (R4C2.digit_two_of_mod 1741 14 (by decide))

/-- THE LEVEL-13 CANDIDATES BELOW 2187.  Below 2187 the members of level 13 of the survivor tree
are exactly the sixteen numbers of `candidates13`: a member of level 13 passes column 12 and
(m < 3 ^ 7) is a member of level 8, so it is kept by the filter of `candidates13_eq`; conversely
a candidate passes column 12 and is its own residue modulo 3 ^ 12 (m < 3 ^ 12). -/
theorem mem_surv13_iff (m : Nat) (hm : m < 2187) : m ∈ surv 13 ↔ m ∈ candidates13 := by
  have h37 : (3 : Nat) ^ 7 = 2187 := by decide
  have h312 : (3 : Nat) ^ 12 = 531441 := by decide
  have hlt7 : m < 3 ^ 7 := Nat.lt_of_lt_of_le hm (Nat.le_of_eq h37.symm)
  have hlt12 : m < 3 ^ 12 :=
    Nat.lt_of_lt_of_le (Nat.lt_trans hm (by decide : 2187 < 531441)) (Nat.le_of_eq h312.symm)
  constructor
  · intro h
    have hq : quietN 13 m := ((surv_mem 12 m).mp h).2
    have hmem : m ∈ surv 8 := (surv_mem 7 m).mpr ⟨hlt7, fun q hq' => hq q (by omega)⟩
    have hc : m ∈ (surv 8).filter (fun c => quietB 13 c) :=
      List.mem_filter.mpr ⟨hmem, (quietB_iff 13 m).mpr hq⟩
    rw [candidates13_eq] at hc
    exact hc
  · intro h
    have hc : m ∈ (surv 8).filter (fun c => quietB 13 c) := by rw [candidates13_eq]; exact h
    have hq : quietB 13 m = true := (List.mem_filter.mp hc).2
    exact (surv_mem 12 m).mpr ⟨hlt12, (quietB_iff 13 m).mp hq⟩

/-! ### Part 5 — the three paid shadows -/

/-- THE FIRST PAID SHADOW.  4 ^ 0 = 1 is quiet: the window of one column (1 < 3) is free of the
digit 2 and every column above it is zero. -/
theorem shadow_zero : Shadow 0 :=
  quiet_of_window (4 ^ 0) 1 (by decide) (by decide)

/-- THE SECOND PAID SHADOW.  4 ^ 1 = 4 = 11₃ is quiet: the window of two columns (4 < 9) is free
of the digit 2 and every column above it is zero. -/
theorem shadow_one : Shadow 1 :=
  quiet_of_window (4 ^ 1) 2 (by decide) (by decide)

/-- THE THIRD PAID SHADOW.  4 ^ 4 = 256 = 100111₃ is quiet: the window of six columns
(256 < 729) is free of the digit 2 and every column above it is zero. -/
theorem shadow_four : Shadow 4 :=
  quiet_of_window (4 ^ 4) 6 (by decide) (by decide)

/-- 4 ^ 2 = 16 = 121₃ carries the digit 2 in column 1: 2 is not a shadow. -/
theorem loud_two : ¬ Shadow 2 :=
  fun h => h 1 (by decide)

/-- 4 ^ 3 = 64 = 2101₃ carries the digit 2 in column 3: 3 is not a shadow. -/
theorem loud_three : ¬ Shadow 3 :=
  fun h => h 3 (by decide)

/-! ### Part 6 — the shadows below 3 ^ 7 and the set form -/

/-- THE SHADOWS BELOW 3 ^ 7.  The exponents m < 2187 whose power of 4 is quiet are exactly
0, 1 and 4.  The statement is universal over the 2187 values and is not decided as a whole
(that would need the columns up to 2 * 2186).  By the window law a shadow m < 2187 is a member
of level 13 (`shadow_in_level`: its residue modulo 3 ^ 12 is m itself), hence one of the sixteen
candidates (`mem_surv13_iff`); thirteen of them are killed by `candidates13_loud`, and the
other three are 0, 1, 4. -/
theorem shadow_below_three_pow : ∀ m, m < 2187 → (Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4) := by
  intro m hm
  have h312 : (3 : Nat) ^ 12 = 531441 := by decide
  have hlt12 : m < 3 ^ 12 :=
    Nat.lt_of_lt_of_le (Nat.lt_trans hm (by decide : 2187 < 531441)) (Nat.le_of_eq h312.symm)
  constructor
  · intro hs
    have hcand : m ∈ candidates13 := (mem_surv13_iff m hm).mp (shadow_in_level m 12 hs hlt12)
    by_cases h0 : m = 0
    · exact Or.inl h0
    · by_cases h1 : m = 1
      · exact Or.inr (Or.inl h1)
      · by_cases h4 : m = 4
        · exact Or.inr (Or.inr h4)
        · exact absurd hs (candidates13_loud m hcand h0 h1 h4)
  · rintro (rfl | rfl | rfl)
    · exact shadow_zero
    · exact shadow_one
    · exact shadow_four

/-! ### The set form -/

/-- THE SET FORM OF THE CONJECTURE (the monolith's `shadow_set_iff_exhibited`).  The Erdős
ternary-2 statement for powers of two (`R1D.ErdosTernary2`) holds exactly when the shadows are
precisely 0, 1 and 4.  From the set form every exponent K ≥ 5 is loud, which is the gate
`R1D.Gate`; from the conjecture the tree gate `R2B.TreeGate` holds, hence the gate, and the
exponents below 2187 are settled by `shadow_below_three_pow`. -/
theorem shadow_set_iff_exhibited :
    (∀ m, Shadow m ↔ m = 0 ∨ m = 1 ∨ m = 4) ↔ R1D.ErdosTernary2 := by
  constructor
  · intro h
    refine R1D.erdos_ternary_2_universal ?_
    intro K hK hq
    have hs : Shadow K := hq
    rcases (h K).mp hs with h0 | h1 | h4 <;> omega
  · intro h m
    by_cases hm : m < 2187
    · exact shadow_below_three_pow m hm
    · constructor
      · intro hs
        have hg : R1D.Gate := R2B.tree_gate_iff_gate.mp (R2B.erdos_ternary_2_iff_tree_gate.mp h)
        exact (hg m (by omega) hs).elim
      · rintro (rfl | rfl | rfl)
        · exact shadow_zero
        · exact shadow_one
        · exact shadow_four

/-! ### Audit: axioms of every theorem in this file -/

#print axioms quiet_of_window
#print axioms four_pow_lt_two_mul_add_one
#print axioms digit_zero_of_ge
#print axioms shadow_iff_levels
#print axioms shadow_in_level
#print axioms shadow_is_element
#print axioms shadow_is_element_int
#print axioms shadow_point_within
#print axioms level8_length
#print axioms surv8_eq
#print axioms shadow_survivor_seven
#print axioms loud_of_residue
#print axioms mem_killed_iff
#print axioms killed_classes_count
#print axioms candidates13_eq
#print axioms candidates13_loud
#print axioms mem_surv13_iff
#print axioms shadow_below_three_pow
#print axioms shadow_zero
#print axioms shadow_one
#print axioms shadow_four
#print axioms loud_two
#print axioms loud_three
#print axioms shadow_set_iff_exhibited

end R4D
