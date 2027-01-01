/-
rA15d_adjacent.lean — SELECTOR ROUND r15d — NO ADJACENT SHADOWS BEYOND THE PAID PAIR: THE STATEMENT,
ITS RELATIONS TO THE GATE AND TO THE MONOLITH'S CYCLE REJECTION, THE PAIR TREE, THE PORTRAIT OF A
PAIR OF SHADOWS AND THE RECEIPTS (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports the lane modules `spine`, `quiet_tree`, `r1b_runs`, `r1c_tree_gate`,
`r1d_statement`, `r3a_descent`, `r4a_kill`, `r4b_phi`, `r4c_transducers`, `r4c2_modpow`, `r5a_tiling`,
`r6b_distances`, `r9b_automaton`, `rA10a_climb`, `rA11b_tables`, `rA14a_tailiso`, all of them earlier
lane modules).  No placeholders, no new axioms, no kernel-bypass tactics and no
`exponentiation.threshold` option: the kernel never forms a power 4 ^ K; the receipts read the digits
of 4 ^ K through the modular mirror `R4C2.digitMod` of the lane (the only powers the kernel forms are
the moduli 3 ^ (p + 1) with p below 80).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.  `quiet x` : no ternary
digit of x equals 2 (`R1D.quiet`, the gate's predicate).  Level n + 1 of the quiet tree is the list
`surv (n + 1)` of the classes r < 3 ^ n whose power 4 ^ r has no digit 2 in the columns 0..n.

THE STATEMENT.  `NoAdjacentShadows` : no exponent K ≥ 1 gives two consecutive quiet powers 4 ^ K and
4 ^ (K + 1).  The pair (4 ^ 0, 4 ^ 1) = (1, 4) is the paid pair (`paid_pair`).  The statement is a
consequence of the gate (`no_adjacent_of_gate`), it is equivalent to the monolith's unconditional
cycle rejection W7 (`no_adjacent_iff_cycle_rejection`, the hypothesis of `R9B.quiet_pass_no_
eventually_zero_cycle`), to the digit form "every quiet power 4 ^ K with K ≥ 1 carries two adjacent
digits 1" (`no_adjacent_iff_adjacent_ones`, the multiplication law of R1B) and it is NOT proved here.
The implication `NoAdjacentShadows → R1D.Gate` is not proved either: the statement forbids pairs
only, and a lone quiet power is not excluded by it.

Contents.
  §1  the statement and its relations: `paid_pair`, `no_adjacent_iff_adjacent_ones`,
      `no_adjacent_iff_cycle_rejection`, `cycle_rejection_of_no_adjacent`, `no_adjacent_of_gate`.
  §2  the pair tree (every statement unconditional):
      `count_pairs_level` (fib (n + 1) pairs at level n + 1: the count of R5A one level lower),
      `carry_new_column` and `digit_succ_top` (the carry of the multiplication by 4 at the new
      column is the last digit of the string; the digit of the successor at the new column is the
      sum of the two last digits), `lift_mem_iff`, `pair_lift_iff` (the lift law of a pair: the two
      members must take the same lift digit t, and the two new digits (a + t) % 3 and
      (a + t + δ) % 3 must avoid 2, where a is the digit of column n + 1 and δ the digit of column n
      of 4 ^ r), `pair_children` (two children when δ = 0, one child when δ = 1),
      `pair_child_digits` (the children are t = (3 − a) % 3 and, when δ = 0, t = (4 − a) % 3),
      `pair_parent` (every pair of level n + 2 is the lift of a pair of level n + 1).
  §3  the portrait of a pair of shadows `pair_portrait`: K ≡ 0 (mod 3), the digit of column 1 is 0,
      no two adjacent digits 1 in 4 ^ K, the digits of 4 ^ (K + 1) are the pairwise sums of the
      digits of 4 ^ K, the pair is a pair of classes at every level, 4 ^ (K − 1), 4 ^ (K + 2),
      4 ^ (K + 3) and 4 ^ (K + dd), 4 ^ (K + 1 + dd) for the dead distances dd = 6, 10, 13, 17, 21
      are loud, K ≡ 0 or 3 (mod 9) (the row-two overlap of R14A excluded), the digits of 4 ^ (K + 1)
      are tiled by 0 and 11 (R9B), no Happy cell and no shared digit 2.
  §4  receipts: `no_adjacent_below_501` (every 1 ≤ K < 501; kernel), `record_pair_sixteen` (the
      deepest pair below 3 ^ 16: K = 10905609, kill columns 28 and 36), `pairs_thirteen` (the 233
      adjacent pairs of level 13, i.e. the classes below 3 ^ 12, with the paid pair first),
      `pairs_thirteen_die` and `pairs_thirteen_kill_table` (one member of every pair other than the
      paid pair has its first digit 2 at a column at most 23; the table of both kill columns),
      `no_adjacent_below_three_pow_twelve`.

Research summary (exact arithmetic, `../scripts/r15d_research.py`).  At level 16 (the classes below
3 ^ 16) there are 1597 = fib 17 adjacent pairs, the paid pair and 1596 others; the deepest is
K = 10905609 (kill columns 28 and 36, the pair survives through column 27); every pair has
K ≡ 0 (mod 3) and K ≡ 0 or 3 (mod 9); both members die at the same column in 43 % of the pairs.
The strings of the pairs (column 1 zero, no two adjacent 1s) show no feature that separates the
deepest pairs (the mean depth is about 18 for every weight; the fifty deepest are slightly sparser).
The pair tree has fib (n + 1) pairs at level n + 1, two children for a pair whose string ends with 0
and one child for a pair whose string ends with 1, and it does not die out at any finite depth; every
law of the lane holds on the deepest pairs, so the additional law that would kill all pairs is the
open statement itself (or any sufficient condition for the gate).

Refuted forms (exact arithmetic, `../scripts/r15d_check.py`; smallest counterexamples).
  (a) `count_pairs_level` without the hypothesis 1 ≤ n is false at n = 0: level 1 holds the class 0
      only, and 1 is not below 3 ^ 0.
  (b) `pair_parent` without the hypothesis 1 ≤ n is false at n = 0, r = 0: the pair (0, 1) of level
      2 has 0 % 3 ^ 0 + 1 = 1, which is not a member of level 1.
  (c) "every pair has two children" is false: the pair (3, 4) of level 3 (n = 2) has the single
      child (12, 13); its string ends with the digit 1 (d 2 (4 ^ 3) = 1).
  (d) "both members of every pair of level 13 other than the paid pair have their first digit 2 at
      a column at most 23" is false: r = 161931 (kill columns 31 and 18).  The proved form is
      `pairs_thirteen_die`: one of the two members dies by column 23.
  (e) "no two adjacent classes survive at level 13 below 3 ^ 12" is false: there are 233 = fib 13
      such pairs (`pairs_thirteen`); the pairs of classes exist at every level (`count_pairs_level`).
  (f) "the pairs of the level below 3 ^ 12 start with the pair (12, 13)": false; 4 ^ 12 carries the
      digit 2 in column 10, so 12 is not a class of level 13.  The first pair after the paid pair
      is (1227, 1228), with the kill columns (13, 13).
-/

import spine
import quiet_tree
import r1b_runs
import r1c_tree_gate
import r1d_statement
import r3a_descent
import r4a_kill
import r4b_phi
import r4c_transducers
import r4c2_modpow
import r5a_tiling
import r6b_distances
import r9b_automaton
import rA10a_climb
import rA11b_tables
import rA14a_tailiso

-- The kernel receipts of §4 evaluate one modular digit per class of the level-12 table of R11B
-- (4096 classes, 13 digits each) and the kill columns of the 233 pairs; the heartbeat budget and
-- the recursion depth of the elaborator are raised for them (the kernel has no such limits).  No
-- `exponentiation.threshold` is set anywhere in this file.
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

namespace R15D

/-! ### 1. The statement and its relations -/

/-- NO ADJACENT SHADOWS BEYOND THE PAID PAIR: no exponent K ≥ 1 gives two consecutive quiet powers
4 ^ K and 4 ^ (K + 1). -/
def NoAdjacentShadows : Prop := ∀ K : Nat, 1 ≤ K → ¬ (R1D.quiet (4 ^ K) ∧ R1D.quiet (4 ^ (K + 1)))

/-- The paid pair: 4 ^ 0 = 1 = 2 ^ 0 and 4 ^ 1 = 4 = 2 ^ 2 are quiet. -/
theorem paid_pair : R1D.quiet (4 ^ 0) ∧ R1D.quiet (4 ^ 1) :=
  ⟨R1D.quiet_pow_two_zero, R1D.quiet_pow_two_two⟩

/-- The product of 4 and 4 ^ K is the next power. -/
theorem four_mul_pow (K : Nat) : 4 * 4 ^ K = 4 ^ (K + 1) := by
  rw [Nat.pow_succ]
  nring

/-- THE STATEMENT IN THE FORM OF THE MULTIPLICATION LAW OF R1B: no adjacent shadows beyond the paid
pair exactly when every quiet power 4 ^ K with K ≥ 1 carries two adjacent digits 1 (4 · y is quiet
exactly when y is quiet and has no two adjacent digits 1, and 4 · 4 ^ K = 4 ^ (K + 1)). -/
theorem no_adjacent_iff_adjacent_ones :
    NoAdjacentShadows ↔ ∀ K : Nat, 1 ≤ K → R1D.quiet (4 ^ K) →
      ∃ i : Nat, d i (4 ^ K) = 1 ∧ d (i + 1) (4 ^ K) = 1 := by
  constructor
  · intro h K hK hq
    apply Classical.byContradiction
    intro hc
    have hs : R1B.quiet (4 * 4 ^ K) :=
      (R1B.quiet_mul_four_iff (4 ^ K) hq).mpr fun i hi => hc ⟨i, hi⟩
    rw [four_mul_pow K] at hs
    exact h K hK ⟨hq, hs⟩
  · intro h K hK hpair
    obtain ⟨hq, hq1⟩ := hpair
    obtain ⟨i, hi⟩ := h K hK hq
    have hs : R1B.quiet (4 * 4 ^ K) := by
      rw [four_mul_pow K]
      exact hq1
    exact ((R1B.quiet_mul_four_iff (4 ^ K) hq).mp hs) i hi

/-- THE STATEMENT IS THE MONOLITH'S UNCONDITIONAL CYCLE REJECTION: "for every m ≥ 2 the pass does
not accept a quiet 4 ^ m" (`R9B.cycle_rejection_iff_no_adjacent_pair` with the lane's `quiet` in
place of the monolith's `Quiet`). -/
theorem no_adjacent_iff_cycle_rejection :
    NoAdjacentShadows ↔ (∀ m : Nat, 2 ≤ m → R9B.Quiet (4 ^ m) → ¬ R9B.passAccepted (4 ^ m)) := by
  rw [R9B.cycle_rejection_iff_no_adjacent_pair]
  constructor
  · intro h K hK hpair
    exact h K hK ⟨(R9B.quiet_iff_Quiet (4 ^ K)).mpr hpair.1,
      (R9B.quiet_iff_Quiet (4 ^ (K + 1))).mpr hpair.2⟩
  · intro h K hK hpair
    exact h K hK ⟨(R9B.quiet_iff_Quiet (4 ^ K)).mp hpair.1,
      (R9B.quiet_iff_Quiet (4 ^ (K + 1))).mp hpair.2⟩

/-- THE CYCLE REJECTION OF THE MONOLITH (W7) UNDER THE STATEMENT OF THIS FILE: the hypothesis of
`R9B.quiet_pass_no_eventually_zero_cycle` is `NoAdjacentShadows`; under it, no quiet power 4 ^ m
with m ≥ 2 is accepted by the division pass. -/
theorem cycle_rejection_of_no_adjacent (h : NoAdjacentShadows) (m : Nat) (hm : 2 ≤ m)
    (hQ : R9B.Quiet (4 ^ m)) : ¬ R9B.passAccepted (4 ^ m) :=
  (no_adjacent_iff_cycle_rejection).mp h m hm hQ

/-- THE GATE IMPLIES THE STATEMENT.  For K ≥ 5 the first member 4 ^ K is loud; for 1 ≤ K ≤ 4 the
pair (K, K + 1) is (1, 2), (2, 3), (3, 4) or (4, 5), and 4 ^ 2 = 121₃, 4 ^ 3 = 2101₃ and
4 ^ 5 = 1101221₃ are loud.  The converse implication is not proved (the statement forbids pairs
only). -/
theorem no_adjacent_of_gate (h : R1D.Gate) : NoAdjacentShadows := by
  intro K hK hpair
  by_cases h5 : 5 ≤ K
  · exact h K h5 hpair.1
  · have hK4 : K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 := by omega
    rcases hK4 with rfl | rfl | rfl | rfl
    · exact absurd hpair.2 fun hq => hq 1 (by decide)
    · exact absurd hpair.1 fun hq => hq 1 (by decide)
    · exact absurd hpair.1 fun hq => hq 3 (by decide)
    · exact absurd hpair.2 R1B.loud_five

/-! ### 2. The pair tree -/

/-- THE COUNT OF PAIRS AT LEVEL n + 1.  For n ≥ 1 the classes r of level n + 1 whose successor r + 1
is also a member of the level are fib (n + 1) many (the count `R5A.count_succ_survivors` of R5A is
stated at level n + 2; this is the same count one level lower).  The pair (0, 1) is counted at every
level.  REFUTED FORM: without 1 ≤ n the statement is false at n = 0. -/
theorem count_pairs_level (n : Nat) (hn : 1 ≤ n) :
    ((surv (n + 1)).filter (fun r => decide (r + 1 ∈ surv (n + 1)))).length = R5A.fib (n + 1) := by
  have h : n - 1 + 2 = n + 1 := by omega
  rw [← h]
  exact R5A.count_succ_survivors (n - 1)

/-- THE CARRY AT THE NEW COLUMN.  For an exponent r whose power 4 ^ r is quiet in the columns 0..n
(in particular for a class of level n + 1 or a lift of one) the carry of the multiplication by 4
into column n + 1 is the digit of column n of 4 ^ r (R10A: the carry into column p + 1 is
(carry into p + 4 · digit p) / 3, and the carry into column n is at most 1 on a quiet prefix). -/
theorem carry_new_column (n r : Nat) (hr : quietN (n + 1) r) :
    R10A.carry4 (4 ^ r) (n + 1) = d n (4 ^ r) := by
  have hc : R10A.carry4 (4 ^ r) n ≤ 1 :=
    R10A.carry4_of_quiet_prefix (4 ^ r) n (fun q hq' => hr q (by omega))
  have hne : d n (4 ^ r) ≠ 2 := hr n (by omega)
  have hlt := digit_lt n (4 ^ r)
  rw [R10A.carry4_succ]
  omega

/-- THE DIGIT OF THE SUCCESSOR AT THE NEW COLUMN.  For an exponent r whose power 4 ^ r is quiet
in the columns 0..n the digit of 4 ^ (r + 1) = 4 · 4 ^ r in column n + 1 is the sum (modulo 3) of
the digits of 4 ^ r in columns n + 1 and n: the law `R4B.digit_succ` one column above the quiet
prefix. -/
theorem digit_succ_top (n r : Nat) (hr : quietN (n + 1) r) :
    d (n + 1) (4 ^ (r + 1)) = (d (n + 1) (4 ^ r) + d n (4 ^ r)) % 3 := by
  rw [← four_mul_pow r, R10A.digit_mul_four_carry, carry_new_column n r hr]
  omega

/-- A lift of a class of level n + 1 is a member of level n + 2 exactly when its new column n + 1
avoids the digit 2 (the lower columns are those of the class). -/
theorem lift_mem_iff (n r t : Nat) (hr : r ∈ surv (n + 1)) (ht : t < 3) :
    lift n r t ∈ surv (n + 2) ↔ d (n + 1) (4 ^ lift n r t) ≠ 2 := by
  have hq := (surv_mem n r).mp hr
  constructor
  · intro h
    exact ((surv_mem (n + 1) (lift n r t)).mp h).2 (n + 1) (by omega)
  · intro h
    exact (surv_mem (n + 1) (lift n r t)).mpr
      ⟨R4B.lift_lt n r t hq.1 ht, (quiet_lift_iff n r t).mpr ⟨hq.2, h⟩⟩

/-- THE LIFT LAW OF A PAIR.  Let r and r + 1 both be members of level n + 1 and let t < 3 be a lift
digit.  The lifts of the two members by one and the same digit t form a pair of level n + 2 exactly
when both new digits avoid the digit 2: the new digit of r is (a + t) % 3 and the new digit of r + 1
is (a + t + δ) % 3, where a is the digit of column n + 1 of 4 ^ r and δ = d n (4 ^ r) is the last
digit of its string (`digit_succ_top` on the lifted class, the odometer law, and the carry at the
new column). -/
theorem pair_lift_iff (n r : Nat) (hr : r ∈ surv (n + 1)) (hr1 : r + 1 ∈ surv (n + 1)) (t : Nat)
    (ht : t < 3) :
    (lift n r t ∈ surv (n + 2) ∧ lift n r t + 1 ∈ surv (n + 2)) ↔
      (d (n + 1) (4 ^ r) + t) % 3 ≠ 2 ∧ (d (n + 1) (4 ^ r) + t + d n (4 ^ r)) % 3 ≠ 2 := by
  have hq := (surv_mem n r).mp hr
  have hquiet : quietN (n + 1) (lift n r t) := fun q hq' => by
    rw [digits_lift n r t (show q ≤ n by omega)]
    exact hq.2 q hq'
  have hl1 : lift n (r + 1) t = lift n r t + 1 := by
    unfold lift
    omega
  have hnew : d (n + 1) (4 ^ (lift n r t + 1)) = (d (n + 1) (4 ^ r) + t + d n (4 ^ r)) % 3 := by
    rw [← four_mul_pow (lift n r t), R10A.digit_mul_four_carry,
      carry_new_column n (lift n r t) hquiet, digits_lift n r t (show n ≤ n by omega), odometer n r t]
    omega
  have h1 : lift n r t + 1 ∈ surv (n + 2) ↔ d (n + 1) (4 ^ (lift n r t + 1)) ≠ 2 := by
    have h := lift_mem_iff n (r + 1) t hr1 ht
    rw [hl1] at h
    exact h
  rw [lift_mem_iff n r t hr ht, h1, hnew, odometer n r t]

/-- THE CHILDREN OF A PAIR.  A pair (r, r + 1) of level n + 1 has exactly two lifts that are pairs
of level n + 2 when the digit of column n of 4 ^ r is 0, and exactly one when it is 1 (the digit of
column n of a class of the level is 0 or 1).  REFUTED FORM: "every pair has two children" is false
at n = 2, r = 3 (the pair (3, 4) of level 3 has the single child (12, 13)). -/
theorem pair_children (n r : Nat) (hr : r ∈ surv (n + 1)) (hr1 : r + 1 ∈ surv (n + 1)) :
    ((List.range 3).filter (fun t => decide (lift n r t ∈ surv (n + 2) ∧ lift n r t + 1 ∈ surv (n + 2)))).length =
      if d n (4 ^ r) = 0 then 2 else 1 := by
  have hcongr : (List.range 3).filter (fun t => decide (lift n r t ∈ surv (n + 2) ∧ lift n r t + 1 ∈ surv (n + 2))) =
      (List.range 3).filter (fun t => decide ((d (n + 1) (4 ^ r) + t) % 3 ≠ 2 ∧
        (d (n + 1) (4 ^ r) + t + d n (4 ^ r)) % 3 ≠ 2)) :=
    List.filter_congr fun t ht => by
      have hiff := pair_lift_iff n r hr hr1 t (List.mem_range.mp ht)
      by_cases hp : lift n r t ∈ surv (n + 2) ∧ lift n r t + 1 ∈ surv (n + 2)
      · rw [decide_eq_true hp, decide_eq_true (hiff.mp hp)]
      · rw [decide_eq_false hp, decide_eq_false fun h' => hp (hiff.mpr h')]
  rw [hcongr]
  have ha : d (n + 1) (4 ^ r) = 0 ∨ d (n + 1) (4 ^ r) = 1 ∨ d (n + 1) (4 ^ r) = 2 := by
    have h := digit_lt (n + 1) (4 ^ r)
    omega
  have hd : d n (4 ^ r) = 0 ∨ d n (4 ^ r) = 1 := by
    have h1 := digit_lt n (4 ^ r)
    have h2 := ((surv_mem n r).mp hr).2 n (by omega)
    omega
  rcases ha with h | h | h <;> rcases hd with h' | h' <;> rw [h, h'] <;> decide

/-- THE LIFT DIGITS THAT CARRY A PAIR TO THE NEXT LEVEL.  With a the digit of column n + 1 of 4 ^ r,
the pair has the child t = (3 − a) % 3 (the lift whose new digit is 0), and the second child
t = (4 − a) % 3 exactly when the digit of column n of 4 ^ r is 0 (a string ending with 1 cannot be
extended by 1). -/
theorem pair_child_digits (n r : Nat) (hr : r ∈ surv (n + 1)) (hr1 : r + 1 ∈ surv (n + 1)) (t : Nat)
    (ht : t < 3) :
    (lift n r t ∈ surv (n + 2) ∧ lift n r t + 1 ∈ surv (n + 2)) ↔
      (t = (3 - d (n + 1) (4 ^ r)) % 3 ∨ (d n (4 ^ r) = 0 ∧ t = (4 - d (n + 1) (4 ^ r)) % 3)) := by
  rw [pair_lift_iff n r hr hr1 t ht]
  have ha : d (n + 1) (4 ^ r) = 0 ∨ d (n + 1) (4 ^ r) = 1 ∨ d (n + 1) (4 ^ r) = 2 := by
    have h := digit_lt (n + 1) (4 ^ r)
    omega
  have hd : d n (4 ^ r) = 0 ∨ d n (4 ^ r) = 1 := by
    have h1 := digit_lt n (4 ^ r)
    have h2 := ((surv_mem n r).mp hr).2 n (by omega)
    omega
  have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases ha with h | h | h <;> rcases hd with h' | h' <;> rcases ht3 with h'' | h'' | h'' <;>
    rw [h, h', h''] <;> decide

/-- THE PARENT OF A PAIR.  Every pair (r, r + 1) of level n + 2 with n ≥ 1 is the lift, by one and
the same digit, of the pair (r mod 3 ^ n, r mod 3 ^ n + 1) of level n + 1: the lower columns of a
lift are those of the class.  The bound r mod 3 ^ n + 1 < 3 ^ n uses that r is not ≡ 2 (mod 3)
(a class congruent to 2 has the digit 2 in column 1).  REFUTED FORM: without 1 ≤ n the statement is
false at n = 0, r = 0. -/
theorem pair_parent (n r : Nat) (hn : 1 ≤ n) (hr : r ∈ surv (n + 2)) (hr1 : r + 1 ∈ surv (n + 2)) :
    r % 3 ^ n ∈ surv (n + 1) ∧ r % 3 ^ n + 1 ∈ surv (n + 1) := by
  have h1 := (surv_mem (n + 1) r).mp hr
  have h2 := (surv_mem (n + 1) (r + 1)).mp hr1
  have hmod : r % 3 ^ n < 3 ^ n := Nat.mod_lt r (three_pow_pos n)
  have ht : r / 3 ^ n < 3 := by
    by_cases h : r / 3 ^ n < 3
    · exact h
    · exfalso
      have hge : 3 ≤ r / 3 ^ n := by omega
      have hmul : 3 ^ n * 3 ≤ 3 ^ n * (r / 3 ^ n) := Nat.mul_le_mul_left _ hge
      have hpow : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
      have hdm : 3 ^ n * (r / 3 ^ n) + r % 3 ^ n = r := Nat.div_add_mod r (3 ^ n)
      omega
  have hl : r = lift n (r % 3 ^ n) (r / 3 ^ n) := by
    unfold lift
    have hdm := Nat.div_add_mod r (3 ^ n)
    rw [Nat.mul_comm] at hdm
    omega
  have hl1 : r + 1 = lift n (r % 3 ^ n + 1) (r / 3 ^ n) := by
    unfold lift
    have hdm := Nat.div_add_mod r (3 ^ n)
    rw [Nat.mul_comm] at hdm
    omega
  have hne2 : r % 3 ^ n + 1 < 3 ^ n := by
    apply Classical.byContradiction
    intro h
    have heq : r % 3 ^ n + 1 = 3 ^ n := by omega
    have hmod3 : 3 ^ n % 3 = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact pow3_succ_mod m
    have h2m : r % 3 ^ n % 3 = 2 := by
      have h1m := Nat.add_mod (r % 3 ^ n) 1 3
      rw [heq, hmod3] at h1m
      have hlt : r % 3 ^ n % 3 < 3 := Nat.mod_lt _ (by decide)
      omega
    have hdvd : 3 ∣ 3 ^ n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hd := Nat.pow_dvd_pow 3 (show 1 ≤ m + 1 by omega)
      rwa [Nat.pow_one] at hd
    have hrm : r % 3 = 2 := by
      rw [← Nat.mod_mod_of_dvd r hdvd]
      exact h2m
    exact h1.2 1 (by omega) (rung_two r hrm)
  refine ⟨(surv_mem n _).mpr ⟨hmod, ?_⟩, (surv_mem n _).mpr ⟨hne2, ?_⟩⟩
  · intro q hq
    rw [← digits_lift n (r % 3 ^ n) (r / 3 ^ n) (show q ≤ n by omega), ← hl]
    exact h1.2 q (by omega)
  · intro q hq
    rw [← digits_lift n (r % 3 ^ n + 1) (r / 3 ^ n) (show q ≤ n by omega), ← hl1]
    exact h2.2 q (by omega)

/-! ### 3. The portrait of a pair of shadows -/

/-- The residue of the exponent modulo 3 is read off the digit of column 1: a quiet power 4 ^ K
with d 1 (4 ^ K) = 0 has K ≡ 0 (mod 3) (the digit depends on K mod 3 only, and it is 1 for
K ≡ 1 and 2 for K ≡ 2). -/
theorem mod_three_of_digit_one (K : Nat) (h1 : d 1 (4 ^ K) = 0) : K % 3 = 0 := by
  have h := R4A.digits_below_mod' 1 K 1 (Nat.le_refl 1)
  rw [Nat.pow_one] at h
  have hm : K % 3 = 0 ∨ K % 3 = 1 ∨ K % 3 = 2 := by omega
  rcases hm with h0 | h0 | h0
  · exact h0
  · rw [h0, h1] at h
    exact absurd h (by decide)
  · rw [h0, h1] at h
    exact absurd h (by decide)

/-- A quiet exponent and its successor are pairs of classes at every level: for every n the class
K mod 3 ^ n is a member of level n + 1, and for n ≥ 1 so is its successor K mod 3 ^ n + 1 (the
successor is below 3 ^ n because K ≡ 0 (mod 3)). -/
theorem quiet_pair_levels (K : Nat) (hq : R1D.quiet (4 ^ K)) (hq1 : R1D.quiet (4 ^ (K + 1)))
    (h3 : K % 3 = 0) :
    (∀ n, K % 3 ^ n ∈ surv (n + 1)) ∧ (∀ n, 1 ≤ n → K % 3 ^ n + 1 ∈ surv (n + 1)) := by
  have hdigit : ∀ n q, q ≤ n → d q (4 ^ (K % 3 ^ n + 1)) = d q (4 ^ (K + 1)) := by
    intro n q hq
    have hmod : (K % 3 ^ n + 1) % 3 ^ n = (K + 1) % 3 ^ n := by
      have hdm := Nat.div_add_mod K (3 ^ n)
      have heq : K + 1 = K % 3 ^ n + 1 + 3 ^ n * (K / 3 ^ n) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    rw [R4A.digits_below_mod' n (K % 3 ^ n + 1) q hq, hmod, ← R4A.digits_below_mod' n (K + 1) q hq]
  have hne : ∀ n, 1 ≤ n → K % 3 ^ n + 1 < 3 ^ n := by
    intro n hn
    apply Classical.byContradiction
    intro h
    have heq : K % 3 ^ n + 1 = 3 ^ n := by omega
    have hmod3 : 3 ^ n % 3 = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact pow3_succ_mod m
    have h2m : K % 3 ^ n % 3 = 2 := by
      have h1m := Nat.add_mod (K % 3 ^ n) 1 3
      rw [heq, hmod3] at h1m
      have hlt : K % 3 ^ n % 3 < 3 := Nat.mod_lt _ (by decide)
      omega
    have hdvd : 3 ∣ 3 ^ n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hd := Nat.pow_dvd_pow 3 (show 1 ≤ m + 1 by omega)
      rwa [Nat.pow_one] at hd
    have hrm : K % 3 = 2 := by
      rw [← Nat.mod_mod_of_dvd K hdvd]
      exact h2m
    omega
  refine ⟨fun n => (surv_mem n _).mpr ⟨Nat.mod_lt _ (three_pow_pos n), fun q hq' => ?_⟩,
    fun n hn => (surv_mem n _).mpr ⟨hne n hn, fun q hq' => ?_⟩⟩
  · rw [← R4A.digits_below_mod' n K q (by omega)]
    exact hq q
  · rw [hdigit n q (by omega)]
    exact hq1 q

/-- THE PORTRAIT OF AN ADJACENT PAIR OF SHADOWS.  If 4 ^ K and 4 ^ (K + 1) are both quiet and
K ≥ 1, then:
  * K ≡ 0 (mod 3) and the digit of column 1 of 4 ^ K is 0;
  * 4 ^ K carries no two adjacent digits 1 (R1B), and for every p the digit of 4 ^ (K + 1) in
    column p + 1 is the sum of the digits of 4 ^ K in columns p + 1 and p (R1B);
  * K mod 3 ^ n and K mod 3 ^ n + 1 are members of level n + 1 for every n ≥ 1;
  * 4 ^ (K − 1), 4 ^ (K + 2) (R4C: no three consecutive quiet powers), 4 ^ (K + 3) (R4C: a quiet
    power with K ≡ 0 (mod 3) is followed by a loud power at distance 3) and 4 ^ (K + dd),
    4 ^ (K + 1 + dd) for the dead distances dd ∈ {6, 10, 13, 17, 21} of R6B are loud;
  * K ≢ 5, 6, 7 (mod 9), hence K ≡ 0 or 3 (mod 9) (R14A: the digit 2 in row two and the shared
    digit 2 in row two exclude the residues 5, 6, 7 and 5, 6);
  * the digits of 4 ^ (K + 1) are tiled by the blocks 0 and 11 (R9B: the pass accepts 4 ^ (K + 1));
  * 4 ^ K has no Happy cell (R10A) and no column carries the digit 2 in both powers. -/
theorem pair_portrait (K : Nat) (hK : 1 ≤ K) (hq : R1D.quiet (4 ^ K)) (hq1 : R1D.quiet (4 ^ (K + 1))) :
    K % 3 = 0 ∧
    d 1 (4 ^ K) = 0 ∧
    (∀ p, ¬ (d p (4 ^ K) = 1 ∧ d (p + 1) (4 ^ K) = 1)) ∧
    (∀ p, d (p + 1) (4 ^ (K + 1)) = d (p + 1) (4 ^ K) + d p (4 ^ K)) ∧
    ((∀ n, K % 3 ^ n ∈ surv (n + 1)) ∧ (∀ n, 1 ≤ n → K % 3 ^ n + 1 ∈ surv (n + 1))) ∧
    ¬ R1D.quiet (4 ^ (K - 1)) ∧ ¬ R1D.quiet (4 ^ (K + 2)) ∧ ¬ R1D.quiet (4 ^ (K + 3)) ∧
    (∀ dd, dd = 6 ∨ dd = 10 ∨ dd = 13 ∨ dd = 17 ∨ dd = 21 →
      ¬ R1D.quiet (4 ^ (K + dd)) ∧ ¬ R1D.quiet (4 ^ (K + 1 + dd))) ∧
    (K % 9 ≠ 5 ∧ K % 9 ≠ 6 ∧ K % 9 ≠ 7) ∧ (K % 9 = 0 ∨ K % 9 = 3) ∧
    R9B.Tiled01 (4 ^ (K + 1)) ∧
    (∀ p, ¬ R10A.HappyCell (R10A.carry4 (4 ^ K) p) (d p (4 ^ K))) ∧
    (∀ p, ¬ (d p (4 ^ K) = 2 ∧ d p (4 ^ (K + 1)) = 2)) := by
  have hs : R1B.quiet (4 * 4 ^ K) := by
    rw [four_mul_pow K]
    exact hq1
  have hnoadj : ∀ p, ¬ (d p (4 ^ K) = 1 ∧ d (p + 1) (4 ^ K) = 1) :=
    (R1B.quiet_mul_four_iff (4 ^ K) hq).mp hs
  have hd1 : d 1 (4 ^ K) = 0 := by
    have h1 : d 1 (4 ^ K) ≠ 1 := fun h => hnoadj 0 ⟨digit_zero_pow4 K, h⟩
    have h2 : d 1 (4 ^ K) ≠ 2 := hq 1
    have h3 := digit_lt 1 (4 ^ K)
    omega
  have h3 : K % 3 = 0 := mod_three_of_digit_one K hd1
  have hlevels := quiet_pair_levels K hq hq1 h3
  have hkm : K - 1 + 1 = K := by omega
  have hkm2 : K - 1 + 2 = K + 1 := by omega
  have h9lt : K % 9 < 9 := Nat.mod_lt K (by decide)
  have hNo : ¬ ∃ p : Nat, 1 ≤ p ∧ R14A.digit3 (4 ^ K) p = 2 ∧ R14A.digit3 (4 ^ (K + 1)) p = 2 :=
    fun ⟨p, _, h, _⟩ => hq p h
  have h56 : K % 9 ≠ 5 ∧ K % 9 ≠ 6 := R14A.no_common_two_forbids_mod9_five_six K hNo
  have h93 : K % 9 % 3 = 0 := by
    rw [Nat.mod_mod_of_dvd K (by decide)]
    exact h3
  have h4 : 4 ^ (K + 1) % 4 = 0 := by
    rw [Nat.pow_succ]
    omega
  refine ⟨h3, hd1, hnoadj, fun p => ?_, hlevels, ?_, fun h => R4C.no_gap_two_powers K ⟨hq, h⟩,
    R4C.loud_succ_three K h3 hq, ?_, ⟨h56.1, h56.2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h := R1B.digit_mul_four (4 ^ K) hq p
    rw [four_mul_pow K] at h
    exact h
  · intro h
    exact R4C.three_powers_false (K - 1) ⟨h, by rw [hkm]; exact hq, by rw [hkm2]; exact hq1⟩
  · intro dd hdd
    rcases hdd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun h => R6B.no_shadow_pair 6 R6B.dead_six K ⟨hq, h⟩,
        fun h => R6B.no_shadow_pair 6 R6B.dead_six (K + 1) ⟨hq1, h⟩⟩
    · exact ⟨fun h => R6B.no_shadow_pair 10 R6B.dead_ten K ⟨hq, h⟩,
        fun h => R6B.no_shadow_pair 10 R6B.dead_ten (K + 1) ⟨hq1, h⟩⟩
    · exact ⟨fun h => R6B.no_shadow_pair 13 R6B.dead_thirteen K ⟨hq, h⟩,
        fun h => R6B.no_shadow_pair 13 R6B.dead_thirteen (K + 1) ⟨hq1, h⟩⟩
    · exact ⟨fun h => R6B.no_shadow_pair 17 R6B.dead_seventeen K ⟨hq, h⟩,
        fun h => R6B.no_shadow_pair 17 R6B.dead_seventeen (K + 1) ⟨hq1, h⟩⟩
    · exact ⟨fun h => R6B.no_shadow_pair 21 R6B.dead_twentyone K ⟨hq, h⟩,
        fun h => R6B.no_shadow_pair 21 R6B.dead_twentyone (K + 1) ⟨hq1, h⟩⟩
  · intro h
    exact hq 2 ((R14A.row_two_single_iff K).mpr (Or.inr (Or.inr h)))
  · omega
  · have hQ1 : R9B.Quiet (4 ^ (K + 1)) := (R9B.quiet_iff_Quiet _).mp hq1
    have hQK : R9B.Quiet (4 ^ (K + 1 - 1)) := by
      rw [Nat.add_sub_cancel]
      exact (R9B.quiet_iff_Quiet _).mp hq
    exact (R9B.quiet_pass_language_div4 (4 ^ (K + 1)) hQ1 h4).mp
      ((R9B.quiet_pass_power_iff (K + 1) (by omega) hQ1).mpr hQK)
  · intro p h
    exact hq p ((R10A.happy_iff_shared_digit (4 ^ K) p).mp h).1
  · intro p h
    exact hq p h.1

/-! ### 4. Receipts -/

/-- The search for the first digit 2 of 4 ^ K from column s on, over c columns, by modular
arithmetic; the result is s + c when there is none. -/
def killFrom (K : Nat) : Nat → Nat → Nat
  | s, 0 => s
  | s, c + 1 => if R4C2.digitMod K s = 2 then s else killFrom K (s + 1) c

/-- The search does not go below its starting column. -/
theorem killFrom_ge (K s c : Nat) : s ≤ killFrom K s c := by
  induction c generalizing s with
  | zero => exact Nat.le_refl s
  | succ c ih =>
    simp only [killFrom]
    split
    · exact Nat.le_refl s
    · exact Nat.le_trans (Nat.le_succ s) (ih (s + 1))

/-- A hit of the search below the cap is a digit 2 of 4 ^ K. -/
theorem killFrom_lt (K s c : Nat) (h : killFrom K s c < s + c) : d (killFrom K s c) (4 ^ K) = 2 := by
  induction c generalizing s with
  | zero =>
    simp only [killFrom] at h
    omega
  | succ c ih =>
    simp only [killFrom]
    by_cases hc : R4C2.digitMod K s = 2
    · rw [if_pos hc, ← R4C2.digitMod_eq]
      exact hc
    · rw [if_neg hc]
      refine ih (s + 1) ?_
      have hk : killFrom K s (c + 1) = killFrom K (s + 1) c := by
        simp only [killFrom, if_neg hc]
      omega

/-- KERNEL RECEIPT: for every K < 501 with K ≥ 1 one of the two powers 4 ^ K, 4 ^ (K + 1) has a
digit 2 below its determining column 2 K (the modular test of the lane, no power 4 ^ K formed). -/
theorem no_adjacent_below_501_kernel : ∀ K : Nat, K < 501 → 1 ≤ K →
    R4C2.quietMod (2 * K) K = false ∨ R4C2.quietMod (2 * (K + 1)) (K + 1) = false := by
  decide

/-- RECEIPT: no two consecutive quiet powers of 4 for 1 ≤ K < 501. -/
theorem no_adjacent_below_501 : ∀ K : Nat, 1 ≤ K → K < 501 →
    ¬ (R1D.quiet (4 ^ K) ∧ R1D.quiet (4 ^ (K + 1))) := by
  intro K hK hKlt hpair
  rcases no_adjacent_below_501_kernel K hKlt hK with h | h
  · have h' : R4C2.quietMod (2 * K) K ≠ true := by
      rw [h]
      decide
    exact absurd ((R1C.quiet_iff_finite K hK).mp hpair.1)
      fun hn => h' ((R4C2.quietMod_iff (2 * K) K).mpr hn)
  · have h' : R4C2.quietMod (2 * (K + 1)) (K + 1) ≠ true := by
      rw [h]
      decide
    exact absurd ((R1C.quiet_iff_finite (K + 1) (by omega)).mp hpair.2)
      fun hn => h' ((R4C2.quietMod_iff (2 * (K + 1)) (K + 1)).mpr hn)

/-- KERNEL RECEIPT: the deepest adjacent pair below 3 ^ 16 (exact arithmetic, r15d_research.py):
K = 10905609 and K + 1 = 10905610 are both quiet below column 28, and the first digits 2 sit in
columns 28 and 36. -/
theorem record_pair_sixteen : (∀ p, p < 28 → R4C2.digitMod 10905609 p ≠ 2) ∧
    R4C2.digitMod 10905609 28 = 2 ∧ (∀ p, p < 36 → R4C2.digitMod 10905610 p ≠ 2) ∧
    R4C2.digitMod 10905610 36 = 2 := by
  decide

/-- The adjacent pairs of level 13: the classes r < 3 ^ 12 whose powers 4 ^ r and 4 ^ (r + 1) are
both quiet in the columns 0..12, in ascending order (the paid pair (0, 1) first).  The literal is
produced by `../scripts/r15d_research.py`; `pairs_thirteen` receives it. -/
def pairsThirteen : List Nat :=
[    0, 1227, 5346, 7398, 7788, 8460, 9840, 9975, 11457, 13215, 16038, 17508,
    20532, 22464, 28755, 30387, 32400, 33627, 36948, 38016, 38151, 39378, 39486, 39888,
    40188, 43209, 45639, 47178, 47979, 48114, 50313, 55269, 58644, 64395, 67509, 68889,
    69024, 78597, 78732, 79581, 81648, 86220, 88572, 88707, 91449, 95997, 97200, 99237,
    99264, 99507, 100197, 102258, 102882, 103626, 105825, 105948, 109872, 114453, 118620, 128802,
    129153, 132042, 134001, 135714, 136431, 137793, 137901, 144207, 144342, 145593, 151830, 157176,
    158556, 161931, 168921, 177012, 177147, 178239, 178374, 181614, 184635, 184800, 184935, 187551,
    188175, 190362, 193185, 193383, 194763, 198612, 199611, 203391, 204228, 204363, 204642, 210879,
    215163, 217035, 222786, 225585, 227460, 227568, 232416, 236196, 243984, 244809, 244944, 249411,
    254214, 255591, 255744, 258660, 258795, 263367, 264339, 265719, 265854, 269094, 276084, 276411,
    276789, 277344, 280773, 281835, 282972, 283095, 286509, 288279, 289935, 291195, 291465, 291600,
    291798, 294030, 299088, 302643, 305949, 306192, 309189, 312753, 313578, 314940, 315048, 317844,
    321354, 324000, 334323, 339822, 342021, 343224, 343359, 350649, 353889, 354159, 355386, 358761,
    359640, 361782, 361947, 362754, 364134, 364269, 364698, 364998, 365322, 365751, 368238, 370530,
    372627, 373989, 374097, 374826, 375759, 380403, 381375, 381510, 384681, 386694, 387921, 391242,
    392445, 393672, 393780, 394482, 397503, 401472, 402732, 404715, 413208, 420831, 420996, 421956,
    422091, 423747, 424371, 431361, 432738, 433026, 434808, 440559, 441486, 446241, 453801, 453936,
    457176, 463764, 464166, 465426, 467082, 468342, 468945, 471177, 472914, 476235, 479790, 483339,
    483447, 488295, 489900, 490008, 490410, 491787, 498636, 499887, 501147, 506124, 512985, 520371,
    520506, 526131, 527391, 527994, 531036,]

/-- The number of adjacent pairs of level 13 (fib 13). -/
theorem pairs_thirteen_length : pairsThirteen.length = 233 := by
  rfl

/-- KERNEL RECEIPT: the pairs of level 13 are exactly the classes of the level-12 table of R11B
(the members of `surv 13`) whose successor passes the modular test of level 13.  The kernel
evaluates 4096 modular tests of 13 digits. -/
theorem pairs_thirteen : (R11B.levelUp 12).filter (fun r => R4C2.quietMod 13 (r + 1)) = pairsThirteen := by
  decide

/-- A list all of whose entries pass a decidable test satisfies the property. -/
theorem all_decide_imp {α : Type} (p : α → Prop) [DecidablePred p] : ∀ (l : List α),
    l.all (fun x => decide (p x)) = true → ∀ x ∈ l, p x := by
  intro l
  induction l with
  | nil => intro _ x hx; cases hx
  | cons a l ih =>
    intro h x hx
    have hcons : (decide (p a) && l.all (fun x => decide (p x))) = true := h
    cases h1 : decide (p a) with
    | true =>
      rw [h1] at hcons
      have h2 : l.all (fun x => decide (p x)) = true := hcons
      have ha : p a := of_decide_eq_true h1
      rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]; exact ha
      · exact ih h2 x hx
    | false =>
      rw [h1] at hcons
      simp at hcons

/-- One member of the pair (r, r + 1) has its first digit 2 at a column at most 23 (reducible, so
that the kernel test `decide (pairDies r)` finds the instance of the disjunction). -/
@[reducible] def pairDies (r : Nat) : Prop := killFrom r 13 64 ≤ 23 ∨ killFrom (r + 1) 13 64 ≤ 23

/-- KERNEL RECEIPT: one member of every pair of level 13 other than the paid pair has its first
digit 2 at a column at most 23.  REFUTED FORM: both members at a column at most 23 is false
(r = 161931: kill columns 31 and 18). -/
theorem pairs_thirteen_die :
    ((pairsThirteen.filter (fun r => decide (0 < r))).all (fun r => decide (pairDies r))) = true := by
  decide

/-- RECEIPT: for every pair of level 13 other than the paid pair one of the two members has its
first digit 2 at a column at most 23. -/
theorem pairs_thirteen_die' : ∀ r ∈ pairsThirteen, r ≠ 0 →
    killFrom r 13 64 ≤ 23 ∨ killFrom (r + 1) 13 64 ≤ 23 := by
  intro r hr hr0
  exact all_decide_imp pairDies (pairsThirteen.filter (fun r => decide (0 < r))) pairs_thirteen_die r
    (List.mem_filter.mpr ⟨hr, decide_eq_true_iff.mpr (show 0 < r by omega)⟩)

/-- The kill columns of both members of every pair of level 13, in the order of the list; the cap
77 = 13 + 64 marks a member without a digit 2 below column 77 (the paid pair). -/
def killsThirteen : List (Nat × Nat) :=
[    (77, 77), (13, 13), (14, 14), (14, 14), (20, 19), (16, 17), (14, 14), (17, 15),
    (15, 13), (14, 17), (13, 13), (16, 19), (15, 13), (13, 13), (14, 14), (14, 14),
    (20, 13), (14, 14), (14, 13), (13, 13), (13, 18), (14, 13), (13, 19), (15, 15),
    (15, 13), (14, 13), (13, 13), (15, 20), (23, 17), (14, 14), (14, 14), (22, 15),
    (17, 16), (13, 13), (13, 13), (14, 14), (15, 19), (13, 13), (13, 14), (21, 19),
    (15, 16), (17, 17), (16, 16), (14, 14), (15, 22), (14, 15), (20, 14), (21, 17),
    (14, 17), (15, 13), (14, 14), (17, 17), (15, 13), (14, 21), (14, 14), (16, 18),
    (17, 19), (13, 13), (18, 13), (23, 23), (22, 17), (16, 16), (13, 15), (13, 16),
    (13, 13), (16, 14), (13, 13), (14, 15), (15, 15), (13, 14), (16, 23), (14, 16),
    (16, 24), (31, 18), (13, 13), (13, 13), (13, 15), (14, 20), (17, 13), (16, 14),
    (13, 13), (14, 14), (13, 16), (13, 13), (13, 13), (14, 14), (14, 13), (13, 13),
    (13, 13), (18, 18), (16, 13), (13, 13), (17, 19), (14, 14), (17, 14), (13, 13),
    (19, 13), (14, 14), (14, 13), (18, 16), (13, 15), (14, 14), (13, 14), (14, 15),
    (13, 13), (17, 19), (15, 15), (14, 14), (21, 14), (17, 22), (18, 13), (14, 14),
    (13, 14), (13, 17), (14, 14), (13, 17), (13, 16), (23, 19), (13, 13), (14, 14),
    (14, 20), (13, 27), (20, 15), (21, 15), (13, 20), (13, 22), (13, 13), (14, 14),
    (16, 16), (18, 14), (15, 15), (21, 13), (19, 20), (14, 21), (17, 14), (14, 14),
    (13, 22), (13, 13), (13, 27), (21, 22), (14, 13), (22, 22), (14, 13), (15, 15),
    (18, 18), (14, 14), (16, 16), (13, 13), (13, 13), (16, 15), (14, 14), (14, 14),
    (16, 16), (14, 13), (14, 14), (17, 15), (13, 13), (20, 13), (13, 15), (13, 13),
    (13, 13), (13, 13), (18, 13), (13, 13), (14, 13), (14, 14), (13, 13), (17, 13),
    (15, 15), (24, 15), (14, 15), (15, 15), (13, 14), (13, 13), (13, 14), (13, 16),
    (13, 13), (16, 15), (13, 13), (14, 14), (16, 14), (14, 14), (15, 14), (15, 15),
    (15, 15), (13, 13), (13, 16), (13, 16), (15, 15), (14, 14), (13, 13), (13, 15),
    (13, 18), (15, 15), (14, 17), (15, 15), (13, 14), (16, 16), (18, 19), (15, 14),
    (13, 15), (13, 14), (15, 15), (14, 14), (15, 15), (13, 13), (13, 13), (13, 15),
    (13, 14), (16, 27), (14, 14), (15, 17), (21, 21), (15, 15), (13, 24), (14, 13),
    (13, 13), (14, 16), (13, 14), (15, 15), (13, 13), (20, 14), (13, 13), (16, 16),
    (13, 17), (13, 13), (14, 14), (13, 14), (13, 15), (18, 14), (13, 13), (13, 13),
    (14, 14),]

/-- KERNEL RECEIPT: the table of the kill columns of the pairs of level 13.  The deepest pair is
r = 128802 with the kill columns (23, 23); the largest kill column is 31 (r = 161931). -/
theorem pairs_thirteen_kill_table :
    pairsThirteen.map (fun r => (killFrom r 13 64, killFrom (r + 1) 13 64)) = killsThirteen := by
  decide

/-- The members of the list are exactly the pairs of classes of level 13. -/
theorem mem_pairsThirteen_iff (r : Nat) (hr : r < 3 ^ 12) :
    r ∈ pairsThirteen ↔ (r ∈ surv 13 ∧ r + 1 ∈ surv 13) := by
  have h1 : r ∈ pairsThirteen ↔ (r ∈ R11B.levelUp 12 ∧ R4C2.quietMod 13 (r + 1) = true) := by
    rw [← pairs_thirteen]
    exact List.mem_filter
  rw [h1, R11B.mem_twelve, R4C2.quietMod_iff]
  have hm := surv_mem 12 (r + 1)
  constructor
  · rintro ⟨h2, h4⟩
    have hq := (surv_mem 12 r).mp h2
    refine ⟨h2, ?_⟩
    refine hm.mpr ⟨?_, h4⟩
    have hr3 : r % 3 ≠ 2 := fun h => hq.2 1 (by decide) (rung_two r h)
    have hm3 : 3 ^ 12 % 3 = 0 := by decide
    omega
  · rintro ⟨h2, h4⟩
    exact ⟨h2, (hm.mp h4).2⟩

/-- RECEIPT: no two consecutive quiet powers of 4 for 1 ≤ K < 3 ^ 12.  A pair of quiet powers
below 3 ^ 12 would be a pair of classes of level 13, hence an entry of the received list, and
one of its members would carry the digit 2 at a column at most 23. -/
theorem no_adjacent_below_three_pow_twelve : ∀ K : Nat, 1 ≤ K → K < 3 ^ 12 →
    ¬ (R1D.quiet (4 ^ K) ∧ R1D.quiet (4 ^ (K + 1))) := by
  intro K hK hKlt hpair
  obtain ⟨hq, hq1⟩ := hpair
  have hr3 : K % 3 ≠ 2 := fun h => hq 1 (rung_two K h)
  have hm3 : 3 ^ 12 % 3 = 0 := by decide
  have hlt1 : K + 1 < 3 ^ 12 := by omega
  have hmem : K ∈ pairsThirteen :=
    (mem_pairsThirteen_iff K hKlt).mpr ⟨(surv_mem 12 K).mpr ⟨hKlt, fun q hq' => hq q⟩,
      (surv_mem 12 (K + 1)).mpr ⟨hlt1, fun q hq' => hq1 q⟩⟩
  have hd : killFrom K 13 64 ≤ 23 ∨ killFrom (K + 1) 13 64 ≤ 23 := pairs_thirteen_die' K hmem (by omega)
  rcases hd with h | h
  · exact hq (killFrom K 13 64) (killFrom_lt K 13 64 (by omega))
  · exact hq1 (killFrom (K + 1) 13 64) (killFrom_lt (K + 1) 13 64 (by omega))

/-! ### Audit: axioms of the main theorems -/

#print axioms paid_pair
#print axioms no_adjacent_iff_adjacent_ones
#print axioms no_adjacent_iff_cycle_rejection
#print axioms cycle_rejection_of_no_adjacent
#print axioms no_adjacent_of_gate
#print axioms count_pairs_level
#print axioms carry_new_column
#print axioms digit_succ_top
#print axioms lift_mem_iff
#print axioms pair_lift_iff
#print axioms pair_children
#print axioms pair_child_digits
#print axioms pair_parent
#print axioms mod_three_of_digit_one
#print axioms quiet_pair_levels
#print axioms pair_portrait
#print axioms killFrom_ge
#print axioms killFrom_lt
#print axioms no_adjacent_below_501
#print axioms record_pair_sixteen
#print axioms pairs_thirteen_length
#print axioms pairs_thirteen
#print axioms all_decide_imp
#print axioms pairs_thirteen_die
#print axioms pairs_thirteen_die'
#print axioms pairs_thirteen_kill_table
#print axioms mem_pairsThirteen_iff
#print axioms no_adjacent_below_three_pow_twelve

end R15D
