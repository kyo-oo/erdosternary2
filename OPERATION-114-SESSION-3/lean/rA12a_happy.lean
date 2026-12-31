/-
rA12a_happy.lean — SELECTOR ROUND r12a — THE HAPPY CELLS OF 4 ^ K: THE OBSTRUCTION LANGUAGE OF THE CARRY
AUTOMATON, THE UNIVERSAL FAMILIES OF THE CLIMB, THE LINKED-PAIR LAWS AND THE KERNEL RECEIPTS
(Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `quiet_tree`, `r1a_roof`, `r1b_runs`, `r1d_statement`,
`r3a_descent`, `r4a_kill`, `r4b_phi`, `r5b_order`, `r5c_small`, `r7a_generator`, `r8c_omegatail`,
`rA10a_climb`; every imported module sorts before this file).  No placeholders, no new axioms, no
kernel-bypass tactics, no `exponentiation.threshold` option (the kernel receipts evaluate `4 ^ K`
for K < 200 and `3 ^ p` for p < 80, below the default threshold 256).

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed.  The objects of the
monolith are those of rA10a_climb.lean (namespace R10A):
  carry4 N p    := (4 * (N % 3 ^ p)) / 3 ^ p          the carry of 4 * N at column p
  HappyCell C d := d = 2 ∧ (C = 0 ∨ C = 3)
  Climb         := ∀ K ≥ 8, ∃ p ≥ 3, HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K))
  ClimbOfEven   := EvenLoud → Climb                    (open; see rA10a_climb.lean)

Contents.
  Part 0 — the carry at the end of a quiet prefix (`carry4_of_quiet_prefix_digit`): the carry into
  column p ≥ 1 of a number whose digits below p avoid the digit 2 is the digit of column p − 1.
  Part 1 — universal families of the climb (every statement is unconditional):
  `climb_of_shared_two` (a digit 2 shared by 4 ^ K and 4 ^ (K + 1) in a column ≥ 3),
  `climb_of_adjacent_twos` (two digit 2 in adjacent columns ≥ 3),
  `first_two_happy_iff_zero_below` (the first digit 2 of 4 ^ K is Happy exactly when the digit
  below it is 0), `climb_of_first_two_zero_below`, `climb_of_zero_below` (a digit 2 preceded by a 0
  which is not preceded by a digit 2), `climb_of_residue` (K = 3 ^ j * (10 + 27 w) or
  3 ^ j * (13 + 27 w) with j ≥ 2: Happy cell in column j + 3), `climb_of_three_ones` (three
  adjacent digits 1 of 4 ^ K in columns ≥ 2 give two adjacent digit 2 of 4 ^ (K + 1)).
  Part 2 — the obstruction language: `cstep` is the step of the carry transducer, `win N s k` the
  window of the digits of N in the columns s..s + k − 1, `Lang c l` the digit strings that create
  no Happy cell when they are read from the carry c.  `carry4_eq_strCarry` identifies the carry
  with the transducer, `no_happy_window_iff` is the finite-window law per column (proved from
  `carry4_succ`), `no_happy_iff` and `no_happy_iff_finite` are the obstruction theorem of the
  title, `lang_prefix`, `lang_zeros` and `lang_append_zeros` are the closure properties, and
  `obstruction_rejects_60` is the kernel receipt (the membership test `langB` of the language
  rejects the 60 columns 3..62 of every 4 ^ K with 8 ≤ K < 200), from which `climb_of_obstruction`
  derives the climb for 8 ≤ K < 200 through the language (`win_split`, `win_of_lt`).  `Obs` is
  the block form of the language above a non-Happy digit 2 and `lang_of_obs` its inclusion.
  Part 3 — the linked-pair laws: `happy_of_shared_two` (the exact form of the proposed
  `happy_of_succ_loud`: no quietness hypothesis is needed), `shared_first_two_iff` (the first
  digit 2 of 4 ^ K is shared with 4 ^ (K + 1) exactly when the digit below it is 0) and
  `first_two_succ_not_happy` (a digit 2 of 4 ^ (K + 1) below the first digit 2 of 4 ^ K, born
  from two adjacent digits 1, is never Happy).
  Part 4 — receipts: the Happy columns of 4 ^ K for 8 ≤ K ≤ 60 (`happy_columns_60`) and the
  first Happy column of 4 ^ K for 8 ≤ K < 200 (`first_happy_200`).

Research (exact arithmetic, `../scripts/r12a_research.py`, cross-check `r12a_check.py`): the
obstruction language is recognised by the four-state carry automaton with the two transitions
(state 0, digit 2) and (state 3, digit 2) removed; it has 2.4812 ^ n strings of length n from each
state (growth rate 2.481194, the largest root of x ^ 3 − 2 x ^ 2 − 2 x + 2; the transition matrix
has characteristic polynomial (t − 1)(t ^ 3 − 2 t ^ 2 − 2 t + 2)), and above a non-Happy digit 2 it
is the set of strings ("02" ∪ {0, 1} * "12") * {0, 1} * (the gap law of rA10a_climb.lean in
language form; verified by exhaustive enumeration up to length 12).  No power 4 ^ K with
8 ≤ K < 3 ^ 16 lies in the language (6656256 lifts of the 82176 classes modulo 3 ^ 12 that
survive the columns 3..12 were scanned up to column 102); the exit delays are geometric with
ratio 2.4812 / 3 = 0.827 (the delay 1, i.e. two adjacent digit 2, is the most frequent exit with
39386 of 118068 cases, the delay 2 never occurs, the delay 3 has 17436 cases), and the largest
first Happy column below 3 ^ 16 is 96 (K = 33577220).  No structural reason beyond the digit laws
was found: every candidate statement about the top of the power or about pairs of digit 2 fails
at small exponents, and `ClimbOfEven` remains open.

Refuted forms (exact arithmetic, `../scripts/r12a_research.py`; smallest counterexamples):
  * "between two digit-2 columns of 4 ^ K at distance ≥ 2 with a zero digit in between one of
    the two is Happy" — false; smallest counterexample K = 7 (4 ^ 7 = 211110211₃: digit 2 in
    columns 2 and 8, digit 0 in column 3, no Happy cell at all), and with all columns ≥ 3 the
    smallest counterexample with K ≥ 8 is K = 10 (4 ^ 10 = 1222021101011₃: digit 2 in columns 7
    and 9, digit 0 in column 8, both cells carry 1); 531427 of the 531440 exponents 1 ≤ K < 3 ^ 12
    own such a pair in columns ≥ 3.  The pattern "2 0 2" of the obstruction language is the
    smallest obstruction.
  * "the last digit 2 of 4 ^ K is Happy" and "the digit 2 of the largest column is Happy" — false;
    smallest counterexample K = 2 (4 ^ 2 = 121₃, the digit 2 of column 1 carries 1), smallest with
    K ≥ 8: K = 11 (4 ^ 11 = 21220002111121₃: the leading digit 2 of column 13 carries 2 and the only
    Happy cell of 4 ^ 11 is in column 10); 2381779 of the 4782961 exponents 8 ≤ K < 3 ^ 14 are
    counterexamples (decimal top digits of the research script, exact expansion whenever a rounding
    boundary is within 10 ^ − 30; 49 exact recomputations).
  * "the leading digit 2 of 4 ^ K is Happy" — false; smallest counterexample K = 3 (4 ^ 3 = 2101₃),
    smallest with K ≥ 8: K = 11.  "Among the last two digit 2 of 4 ^ K one is Happy" — false;
    smallest counterexample with K ≥ 8: K = 11.
  * the first digit 2 of 4 ^ K is Happy in 177173 of the 531441 cases K < 3 ^ 12 (33.34 %),
    and in exactly half of the cases where it lies in a column ≥ 3 (118124 of 236192): it is
    Happy exactly when the digit below it is 0 (`first_two_happy_iff_zero_below`).
-/

import spine
import quiet_tree
import r1a_roof
import r1b_runs
import r1d_statement
import r3a_descent
import r4a_kill
import r4b_phi
import r5b_order
import r5c_small
import r7a_generator
import r8c_omegatail
import rA10a_climb

-- The kernel receipt `obstruction_rejects_60` nests 192 bounded-quantifier steps of 60 columns
-- each; the recursion depth of the evaluator is raised accordingly (no rule of inference changes).
set_option maxRecDepth 8192

namespace R12A

open R10A

/-! ### 0. The carry at the end of a quiet prefix -/

/-- The carry into column p depends only on the prefix of `N` below column p. -/
theorem carry4_mod (N p : Nat) : carry4 N p = carry4 (N % 3 ^ p) p := by
  unfold carry4
  rw [Nat.mod_mod_of_dvd N (Nat.dvd_refl (3 ^ p))]

/-- THE CARRY AT THE END OF A QUIET PREFIX.  If no digit of `N` below column p (p ≥ 1) is 2, the
carry into column p is the digit of column p − 1 (the prefix is a quiet number, and the carry of
`4 * y` at column i + 1 is `d i y` for a quiet y). -/
theorem carry4_of_quiet_prefix_digit (N p : Nat) (hp : 1 ≤ p) (h : ∀ q < p, d q N ≠ 2) :
    carry4 N p = d (p - 1) N := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have hy : R1B.quiet (N % 3 ^ (p' + 1)) := quiet_mod_of_quiet_prefix N (p' + 1) h
  have hc := carry4_succ_of_quiet (N % 3 ^ (p' + 1)) hy p'
  have hw := R7A.digit_mod_window N (p' + 1) p' (by omega)
  show carry4 N (p' + 1) = d p' N
  rw [carry4_mod]
  exact hc.trans hw

/-! ### 1. Universal families of the climb -/

/-- A DIGIT 2 SHARED BY 4 ^ K AND 4 ^ (K + 1) IS A HAPPY CELL (no quietness hypothesis is needed:
this is the exact form of the proposed linked-pair lemma `happy_of_succ_loud`). -/
theorem happy_of_shared_two (K q : Nat) (h1 : d q (4 ^ K) = 2) (h2 : d q (4 ^ (K + 1)) = 2) :
    HappyCell (carry4 (4 ^ K) q) (d q (4 ^ K)) := by
  apply (happy_iff_shared_digit (4 ^ K) q).2
  refine ⟨h1, ?_⟩
  have hp : 4 * 4 ^ K = 4 ^ (K + 1) := by rw [Nat.pow_succ]; nring
  rw [hp]
  exact h2

/-- FAMILY 1 (SHARED DIGIT 2).  If the digit 2 of column q ≥ 3 of 4 ^ K is also the digit of
column q of 4 ^ (K + 1), the exponent K climbs. -/
theorem climb_of_shared_two (K q : Nat) (hq : 3 ≤ q) (h1 : d q (4 ^ K) = 2)
    (h2 : d q (4 ^ (K + 1)) = 2) : ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K)) :=
  ⟨q, hq, happy_of_shared_two K q h1 h2⟩

/-- The proposed form of the linked-pair lemma, with its redundant quietness hypothesis: the
hypothesis `quietN q K` is not used. -/
theorem happy_of_succ_loud (K q : Nat) (_hq : quietN q K) (h1 : d q (4 ^ K) = 2)
    (h2 : d q (4 ^ (K + 1)) = 2) : HappyCell (carry4 (4 ^ K) q) (d q (4 ^ K)) :=
  happy_of_shared_two K q h1 h2

/-- TWO ADJACENT DIGITS 2.  If the digits of columns p and p + 1 of N are both 2, one of the two
cells is Happy: the carry into p is 0 or 3 (Happy), or it is 1 or 2 and then the carry into p + 1
is 3 (Happy). -/
theorem happy_of_adjacent_twos (N p : Nat) (h1 : d p N = 2) (h2 : d (p + 1) N = 2) :
    HappyCell (carry4 N p) (d p N) ∨ HappyCell (carry4 N (p + 1)) (d (p + 1) N) := by
  rcases Nat.lt_or_ge (carry4 N p) 1 with h0 | h1c
  · left
    show d p N = 2 ∧ (carry4 N p = 0 ∨ carry4 N p = 3)
    exact ⟨h1, Or.inl (by omega)⟩
  · right
    have h3 : carry4 N (p + 1) = 3 := (carry4_succ_eq_three_iff N p).2 ⟨h1c, h1⟩
    show d (p + 1) N = 2 ∧ (carry4 N (p + 1) = 0 ∨ carry4 N (p + 1) = 3)
    exact ⟨h2, Or.inr h3⟩

/-- FAMILY 2 (ADJACENT DIGITS 2).  If the digits of 4 ^ K in two adjacent columns p, p + 1 with
p ≥ 3 are both 2, the exponent K climbs. -/
theorem climb_of_adjacent_twos (K p : Nat) (hp : 3 ≤ p) (h1 : d p (4 ^ K) = 2)
    (h2 : d (p + 1) (4 ^ K) = 2) : ∃ q : Nat, 3 ≤ q ∧ HappyCell (carry4 (4 ^ K) q) (d q (4 ^ K)) := by
  rcases happy_of_adjacent_twos (4 ^ K) p h1 h2 with h | h
  · exact ⟨p, hp, h⟩
  · exact ⟨p + 1, by omega, h⟩

/-- THE FIRST DIGIT 2 IS HAPPY EXACTLY WHEN THE DIGIT BELOW IT IS 0.  If the digits of 4 ^ K
below column q (q ≥ 1) avoid the digit 2 and column q carries it, the carry into q is the digit
of column q − 1, which is 0 or 1: the cell is Happy exactly in the first case. -/
theorem first_two_happy_iff_zero_below (K q : Nat) (hq : 1 ≤ q) (h : ∀ r < q, d r (4 ^ K) ≠ 2)
    (hd : d q (4 ^ K) = 2) :
    HappyCell (carry4 (4 ^ K) q) (d q (4 ^ K)) ↔ d (q - 1) (4 ^ K) = 0 := by
  have hc := carry4_of_quiet_prefix_digit (4 ^ K) q hq h
  have hle := carry4_of_quiet_prefix (4 ^ K) q h
  constructor
  · intro hcell
    unfold HappyCell at hcell
    rcases hcell with ⟨_, hc0 | hc3⟩
    · rw [hc] at hc0
      exact hc0
    · omega
  · intro h0
    show d q (4 ^ K) = 2 ∧ (carry4 (4 ^ K) q = 0 ∨ carry4 (4 ^ K) q = 3)
    rw [hc, h0]
    exact ⟨hd, Or.inl rfl⟩

/-- FAMILY 3 (A ZERO BELOW THE FIRST DIGIT 2).  If the first digit 2 of 4 ^ K sits in a column
q ≥ 3 and the digit of column q − 1 is 0, the cell of column q is Happy and K climbs. -/
theorem climb_of_first_two_zero_below (K q : Nat) (hq : 3 ≤ q) (h : ∀ r < q, d r (4 ^ K) ≠ 2)
    (hd : d q (4 ^ K) = 2) (h0 : d (q - 1) (4 ^ K) = 0) :
    ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K)) :=
  ⟨q, hq, (first_two_happy_iff_zero_below K q (by omega) h hd).2 h0⟩

/-- A DIGIT 2 PRECEDED BY A ZERO.  If the digit of column p ≥ 2 of N is 2, the digit of column
p − 1 is 0 and the digit of column p − 2 is not 2, the cell of column p is Happy: the carry into
p − 1 is at most 2 (it is 3 only after a digit 2), so the carry into p is 0. -/
theorem happy_of_zero_below (N p : Nat) (hp : 2 ≤ p) (h0 : d (p - 1) N = 0) (h1 : d p N = 2)
    (h2 : d (p - 2) N ≠ 2) : HappyCell (carry4 N p) (d p N) := by
  have e1 : p - 1 + 1 = p := by omega
  have e2 : p - 2 + 1 = p - 1 := by omega
  have hs := carry4_succ N (p - 1)
  rw [e1, h0] at hs
  have hne : carry4 N (p - 1) ≠ 3 := by
    intro h3
    have hk := (carry4_succ_eq_three_iff N (p - 2)).1 (by rw [e2]; exact h3)
    exact h2 hk.2
  have hlt := carry4_lt_four N (p - 1)
  show d p N = 2 ∧ (carry4 N p = 0 ∨ carry4 N p = 3)
  exact ⟨h1, Or.inl (by omega)⟩

/-- FAMILY 4 (A ZERO BELOW A DIGIT 2).  If the digit of a column p ≥ 3 of 4 ^ K is 2, the digit
of column p − 1 is 0 and the digit of column p − 2 is not 2, the cell of column p is Happy and K
climbs. -/
theorem climb_of_zero_below (K p : Nat) (hp : 3 ≤ p) (h0 : d (p - 1) (4 ^ K) = 0)
    (h1 : d p (4 ^ K) = 2) (h2 : d (p - 2) (4 ^ K) ≠ 2) :
    ∃ q : Nat, 3 ≤ q ∧ HappyCell (carry4 (4 ^ K) q) (d q (4 ^ K)) :=
  ⟨p, hp, happy_of_zero_below (4 ^ K) p (by omega) h0 h1 h2⟩

/-! ### 2. The obstruction language -/

/-- The step of the carry transducer of the multiplication by 4: the carry after the digit `a`
is read from the carry `c` (`carry4_succ`). -/
def cstep (c a : Nat) : Nat := (c + 4 * a) / 3

/-- The window of the digits of `N` in the k columns s, s + 1, …, s + k − 1 (least significant
first). -/
def win : Nat → Nat → Nat → List Nat
  | _, _, 0 => []
  | N, s, k + 1 => d s N :: win N (s + 1) k

theorem win_zero (N s : Nat) : win N s 0 = [] := rfl

theorem win_succ (N s k : Nat) : win N s (k + 1) = d s N :: win N (s + 1) k := rfl

/-- The carry transducer reading a digit string: `strCarry c l` is the carry after the digits of
`l` are read, least significant first, from the carry c. -/
def strCarry : Nat → List Nat → Nat
  | c, [] => c
  | c, a :: l => strCarry ((c + 4 * a) / 3) l

theorem strCarry_nil (c : Nat) : strCarry c [] = c := rfl

theorem strCarry_cons (c a : Nat) (l : List Nat) :
    strCarry c (a :: l) = strCarry ((c + 4 * a) / 3) l := rfl

/-- THE CARRY IS THE TRANSDUCER.  The carry into column s + k is the transducer reading the window
of the digits of columns s..s + k − 1 from the carry into column s. -/
theorem carry4_eq_strCarry (N : Nat) : ∀ (k s : Nat),
    carry4 N (s + k) = strCarry (carry4 N s) (win N s k) := by
  intro k
  induction k with
  | zero =>
      intro s
      rfl
  | succ k ih =>
      intro s
      have e : s + (k + 1) = s + 1 + k := by omega
      rw [e, ih (s + 1), win_succ, strCarry_cons, ← carry4_succ]

/-- THE OBSTRUCTION LANGUAGE.  `Lang c l`: the digit string `l` (least significant first) creates
no Happy cell when it is read by the carry transducer from the carry `c`; a digit 2 read from the
carry 0 or the carry 3 is a Happy cell and is forbidden. -/
def Lang : Nat → List Nat → Prop
  | _, [] => True
  | c, a :: l => (a ≠ 2 ∨ c = 1 ∨ c = 2) ∧ Lang ((c + 4 * a) / 3) l

theorem Lang_nil (c : Nat) : Lang c [] ↔ True := Iff.rfl

theorem Lang_cons (c a : Nat) (l : List Nat) :
    Lang c (a :: l) ↔ (a ≠ 2 ∨ c = 1 ∨ c = 2) ∧ Lang ((c + 4 * a) / 3) l := Iff.rfl

/-- A cell is not Happy exactly when its digit is not 2 or its carry is 1 or 2 (the carry is
below four). -/
theorem not_happy_iff (N p : Nat) :
    ¬ HappyCell (carry4 N p) (d p N) ↔ d p N ≠ 2 ∨ carry4 N p = 1 ∨ carry4 N p = 2 := by
  have hlt := carry4_lt_four N p
  unfold HappyCell
  omega

/-- THE FINITE-WINDOW LAW PER COLUMN.  The cells of N in the columns s..s + k − 1 are all
non-Happy exactly when the window of the digits of these columns lies in the obstruction language
read from the carry into column s. -/
theorem no_happy_window_iff (N s : Nat) : ∀ k : Nat,
    (∀ p, s ≤ p → p < s + k → ¬ HappyCell (carry4 N p) (d p N)) ↔
      Lang (carry4 N s) (win N s k) := by
  intro k
  induction k generalizing s with
  | zero =>
      constructor
      · intro _
        exact True.intro
      · intro _ p h1 h2
        exact absurd (And.intro h1 h2) (by omega)
  | succ k ih =>
      rw [win_succ, Lang_cons, ← carry4_succ]
      constructor
      · intro h
        exact ⟨(not_happy_iff N s).1 (h s (Nat.le_refl s) (by omega)),
          (ih (s + 1)).1 (fun p h1 h2 => h p (by omega) (by omega))⟩
      · intro hcell p h1 h2
        by_cases hps : p = s
        · subst hps
          exact (not_happy_iff N p).2 hcell.1
        · exact (ih (s + 1)).2 hcell.2 p (by omega) (by omega)

/-- THE OBSTRUCTION THEOREM.  N has no Happy cell in the columns s, s + 1, … exactly when every
window of its digits from column s on lies in the obstruction language read from the carry into
column s. -/
theorem no_happy_iff (N s : Nat) :
    (∀ p, s ≤ p → ¬ HappyCell (carry4 N p) (d p N)) ↔ ∀ k, Lang (carry4 N s) (win N s k) := by
  constructor
  · intro h k
    exact (no_happy_window_iff N s k).1 (fun p h1 _ => h p h1)
  · intro h p hp
    exact ((no_happy_window_iff N s (p - s + 1)).2 (h (p - s + 1))) p hp (by omega)

/-- THE OBSTRUCTION THEOREM, FINITE FORM.  If N < 3 ^ m, the digits of N vanish from column m on,
and N has no Happy cell in the columns s, s + 1, … (s ≤ m) exactly when the window of its digits
in the columns s..m − 1 lies in the obstruction language read from the carry into column s. -/
theorem no_happy_iff_finite (N s m : Nat) (hs : s ≤ m) (hN : N < 3 ^ m) :
    (∀ p, s ≤ p → ¬ HappyCell (carry4 N p) (d p N)) ↔ Lang (carry4 N s) (win N s (m - s)) := by
  rw [← no_happy_window_iff N s (m - s)]
  constructor
  · intro h p h1 _
    exact h p h1
  · intro h p hp
    by_cases hpm : p < m
    · exact h p hp (by omega)
    · have h0 : d p N = 0 := R1A.digits_above_of_lt hN (by omega)
      unfold HappyCell
      intro hcell
      obtain ⟨hd, _⟩ := hcell
      rw [h0] at hd
      exact (by decide : (0 : Nat) ≠ 2) hd

/-- THE OBSTRUCTION AT AN EXPONENT.  For K ≥ 1 the power 4 ^ K is below 3 ^ (2 * K) (so 2 * K − 3
is the length of the window of the columns 3..2 * K − 1 as soon as K ≥ 2), and the climb
fails at K (K ≥ 8) exactly when the digits of 4 ^ K in the columns 3..2 * K − 1 lie in the
obstruction language read from the carry into column 3. -/
theorem climb_fail_iff_lang (K : Nat) (hK : 2 ≤ K) :
    (∀ p, 3 ≤ p → ¬ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K))) ↔
      Lang (carry4 (4 ^ K) 3) (win (4 ^ K) 3 (2 * K - 3)) :=
  no_happy_iff_finite (4 ^ K) 3 (2 * K) (by omega) (R1C.four_pow_lt K (by omega))

/-- The obstruction language is closed under prefixes: a string followed by any string is in the
language only if the string itself is. -/
theorem lang_prefix (l : List Nat) : ∀ (l' : List Nat) (c : Nat), Lang c (l ++ l') → Lang c l := by
  induction l with
  | nil =>
      intro l' c _
      exact True.intro
  | cons a l ih =>
      intro l' c h
      rw [List.cons_append, Lang_cons] at h
      rw [Lang_cons]
      exact ⟨h.1, ih l' _ h.2⟩

/-- The string of `k` zeros. -/
def zeros : Nat → List Nat
  | 0 => []
  | k + 1 => 0 :: zeros k

theorem zeros_succ (k : Nat) : zeros (k + 1) = 0 :: zeros k := rfl

/-- A string of zeros is in the language from every carry: a zero digit never creates a Happy
cell. -/
theorem lang_zeros : ∀ (k c : Nat), Lang c (zeros k)
  | 0, _ => True.intro
  | k + 1, c => by
      rw [zeros_succ, Lang_cons]
      exact ⟨Or.inl (by decide), lang_zeros k ((c + 4 * 0) / 3)⟩

/-- Appending zeros keeps a string in the language. -/
theorem lang_append_zeros (l : List Nat) : ∀ (k : Nat) (c : Nat), Lang c l → Lang c (l ++ zeros k) := by
  induction l with
  | nil =>
      intro k c _
      rw [List.nil_append]
      exact lang_zeros k c
  | cons a l ih =>
      intro k c h
      rw [Lang_cons] at h
      rw [List.cons_append, Lang_cons]
      exact ⟨h.1, ih k _ h.2⟩

/-- The membership test of the obstruction language. -/
def langB : Nat → List Nat → Bool
  | _, [] => true
  | c, a :: l => decide (a ≠ 2 ∨ c = 1 ∨ c = 2) && langB ((c + 4 * a) / 3) l

/-- The membership test decides the language. -/
theorem langB_iff : ∀ (l : List Nat) (c : Nat), langB c l = true ↔ Lang c l
  | [], _ => by
      constructor
      · intro _
        exact True.intro
      · intro _
        rfl
  | a :: l, c => by
      rw [langB, Lang_cons]
      constructor
      · intro h
        have h1 : decide (a ≠ 2 ∨ c = 1 ∨ c = 2) = true := by
          cases hde : decide (a ≠ 2 ∨ c = 1 ∨ c = 2) with
          | true => rfl
          | false =>
              rw [hde, Bool.false_and] at h
              exact Bool.noConfusion h
        have h2 : langB ((c + 4 * a) / 3) l = true := by
          rw [h1] at h
          cases hb : langB ((c + 4 * a) / 3) l with
          | true => rfl
          | false =>
              rw [hb, Bool.true_and] at h
              exact Bool.noConfusion h
        exact ⟨decide_eq_true_iff.1 h1, (langB_iff l _).1 h2⟩
      · intro h
        rw [decide_eq_true_iff.2 h.1, (langB_iff l _).2 h.2]
        rfl

/-- KERNEL RECEIPT (the obstruction automaton).  For every 8 ≤ K < 200 the string of the 60
digits of 4 ^ K in the columns 3..62 is rejected by the membership test of the obstruction
language read from the carry into column 3. -/
theorem obstruction_rejects_60 : ∀ K : Nat, K < 200 →
    K < 8 ∨ (!langB (carry4 (4 ^ K) 3) (win (4 ^ K) 3 60)) = true := by
  decide

/-- The receipt in language form. -/
theorem obstruction_rejects (K : Nat) (hK : 8 ≤ K) (h200 : K < 200) :
    ¬ Lang (carry4 (4 ^ K) 3) (win (4 ^ K) 3 60) := by
  intro h
  have hb : langB (carry4 (4 ^ K) 3) (win (4 ^ K) 3 60) = true :=
    (langB_iff (win (4 ^ K) 3 60) (carry4 (4 ^ K) 3)).2 h
  rcases obstruction_rejects_60 K h200 with h8 | h8
  · exact absurd h8 (by omega)
  · rw [hb] at h8
    exact absurd h8 (by decide)

/-! FAMILY 5 (EXPONENT RESIDUES 10 · 3 ^ j AND 13 · 3 ^ j).  For j ≥ 2 the exponents
K = 3 ^ j · (10 + 27 w) and K = 3 ^ j · (13 + 27 w) are multiples of 3 ^ j, so 4 ^ K is
1 modulo 3 ^ (j + 1): its digits in the columns 1..j are 0 and the carry into column j + 1 is 0.
By the exact spine (`theorem_I'` of spine.lean) the digits in the columns j + 1, j + 2, j + 3 are
the digits 0, 1, 2 of (10 + 27 w) · e j, resp. (13 + 27 w) · e j; as e j ≡ 16 (mod 27) these are
the digits of 25 = 121₃, resp. of 19 = 201₃.  So the cells (j + 1, j + 2, j + 3) carry the digits
(1, 2, 2), resp. (1, 0, 2), and the carry into column j + 3 is 3, resp. 0: the cell of column j + 3
is Happy. -/

/-- The digits in the columns 0..2 of `u * e j` for `u ≡ m (mod 27)` and `j ≥ 2`: they are those of
`r`, where `r ≡ 16 m (mod 27)` (e j ≡ 16 modulo 27). -/
theorem cong_mul_e (j u m r : Nat) (hj : 2 ≤ j) (hu : u % 27 = m) (hr : m * 16 % 27 = r % 27) :
    ∀ i, i ≤ 2 → d i (u * e j) = d i r := by
  intro i hi
  have h3 : (3 : Nat) ^ 3 = 27 := by decide
  apply digit_eq_of_mod (k := 3) (p := i) (by omega)
  rw [h3, Nat.mul_mod, R5B.e_mod_27 j hj, hu, hr]

/-- The digits of 4 ^ (3 ^ j · u) in the columns j + 1, j + 2, j + 3 for u ≡ m (mod 27), j ≥ 2:
they are the digits 0, 1, 2 of r with r ≡ 16 m (mod 27). -/
theorem digits_of_residue (j u m r : Nat) (hj : 2 ≤ j) (hu : u % 27 = m) (hr : m * 16 % 27 = r % 27) :
    d (j + 1) (4 ^ (3 ^ j * u)) = d 0 r ∧ d (j + 2) (4 ^ (3 ^ j * u)) = d 1 r ∧
      d (j + 3) (4 ^ (3 ^ j * u)) = d 2 r := by
  have hlt : 4 ^ 0 < 3 ^ (j + 1) := by
    rw [Nat.pow_zero, Nat.pow_succ]
    have hpos := three_pow_pos j
    omega
  have hI : ∀ i, i ≤ j → d (j + 1 + i) (4 ^ (3 ^ j * u)) = d i (u * e j) := by
    intro i hi
    have h := theorem_I' 0 u j i hlt hi
    rw [Nat.zero_add, Nat.pow_zero, Nat.one_mul] at h
    exact h
  have hcong := cong_mul_e j u m r hj hu hr
  refine ⟨?_, ?_, ?_⟩
  · have h0 : d (j + 1 + 0) (4 ^ (3 ^ j * u)) = d 0 (u * e j) := hI 0 (by omega)
    rw [hcong 0 (by omega)] at h0
    exact h0
  · have h1 : d (j + 1 + 1) (4 ^ (3 ^ j * u)) = d 1 (u * e j) := hI 1 (by omega)
    rw [hcong 1 (by omega)] at h1
    exact h1
  · have h2 : d (j + 1 + 2) (4 ^ (3 ^ j * u)) = d 2 (u * e j) := hI 2 (by omega)
    rw [hcong 2 (by omega)] at h2
    exact h2

/-- The carry into column j + 1 of 4 ^ (3 ^ j · u) is 0 (the power is 1 modulo 3 ^ (j + 1), so the
fourfold prefix is 4, below 3 ^ (j + 1) for j ≥ 1). -/
theorem carry4_residue_zero (j u : Nat) (hj : 2 ≤ j) : carry4 (4 ^ (3 ^ j * u)) (j + 1) = 0 := by
  have h := R1A.roof_mod 0 u j
  rw [Nat.zero_add] at h
  have h1 : 1 < 3 ^ (j + 1) := by
    rw [Nat.pow_succ]
    have hpos := three_pow_pos j
    omega
  have hm : 4 ^ (3 ^ j * u) % 3 ^ (j + 1) = 1 := by
    rw [h, Nat.pow_zero]
    exact Nat.mod_eq_of_lt h1
  have h27 : (3 : Nat) ^ 3 = 27 := by decide
  have hle := R1A.three_pow_le (show 3 ≤ j + 1 by omega)
  unfold carry4
  rw [hm]
  exact Nat.div_eq_of_lt (by omega)

/-- The core of family 5: digits 1, a, 2 in the columns j + 1..j + 3 (a ∈ {0, 2}) and carry 0 into
column j + 1 make the cell of column j + 3 Happy. -/
theorem happy_of_residue_core (j u a : Nat) (hd1 : d (j + 1) (4 ^ (3 ^ j * u)) = 1)
    (hd2 : d (j + 2) (4 ^ (3 ^ j * u)) = a) (hd3 : d (j + 3) (4 ^ (3 ^ j * u)) = 2)
    (hc1 : carry4 (4 ^ (3 ^ j * u)) (j + 1) = 0) (ha : a = 0 ∨ a = 2) :
    HappyCell (carry4 (4 ^ (3 ^ j * u)) (j + 3)) (d (j + 3) (4 ^ (3 ^ j * u))) := by
  have h2 := carry4_succ (4 ^ (3 ^ j * u)) (j + 1)
  rw [show j + 1 + 1 = j + 2 from by omega, hc1, hd1] at h2
  have hc2 : carry4 (4 ^ (3 ^ j * u)) (j + 2) = 1 := by rw [h2]
  have h3 := carry4_succ (4 ^ (3 ^ j * u)) (j + 2)
  rw [show j + 2 + 1 = j + 3 from by omega, hc2, hd2] at h3
  show d (j + 3) (4 ^ (3 ^ j * u)) = 2 ∧
    (carry4 (4 ^ (3 ^ j * u)) (j + 3) = 0 ∨ carry4 (4 ^ (3 ^ j * u)) (j + 3) = 3)
  refine ⟨hd3, ?_⟩
  rcases ha with rfl | rfl
  · exact Or.inl (by rw [h3])
  · exact Or.inr (by rw [h3])

/-- FAMILY 5.  For j ≥ 2 the cell of column j + 3 of 4 ^ (3 ^ j · (b + 27 w)) is Happy when
b = 10 or b = 13 (digits 1, 2, 2 with carry 3 into the column, resp. digits 1, 0, 2 with carry 0). -/
theorem happy_of_residue (j w b : Nat) (hj : 2 ≤ j) (hb : b = 10 ∨ b = 13) :
    HappyCell (carry4 (4 ^ (3 ^ j * (b + 27 * w))) (j + 3)) (d (j + 3) (4 ^ (3 ^ j * (b + 27 * w)))) := by
  rcases hb with rfl | rfl
  · have hu : (10 + 27 * w) % 27 = 10 := by rw [Nat.add_mul_mod_self_left]
    have hd := digits_of_residue j (10 + 27 * w) 10 25 hj hu (by decide)
    have hd25 : d 0 25 = 1 ∧ d 1 25 = 2 ∧ d 2 25 = 2 := by decide
    have hc := carry4_residue_zero j (10 + 27 * w) (by omega)
    exact happy_of_residue_core j (10 + 27 * w) 2 (hd.1.trans hd25.1) (hd.2.1.trans hd25.2.1)
      (hd.2.2.trans hd25.2.2) hc (Or.inr rfl)
  · have hu : (13 + 27 * w) % 27 = 13 := by rw [Nat.add_mul_mod_self_left]
    have hd := digits_of_residue j (13 + 27 * w) 13 19 hj hu (by decide)
    have hd19 : d 0 19 = 1 ∧ d 1 19 = 0 ∧ d 2 19 = 2 := by decide
    have hc := carry4_residue_zero j (13 + 27 * w) (by omega)
    exact happy_of_residue_core j (13 + 27 * w) 0 (hd.1.trans hd19.1) (hd.2.1.trans hd19.2.1)
      (hd.2.2.trans hd19.2.2) hc (Or.inl rfl)

/-- FAMILY 5 (CLIMB).  Every exponent K = 3 ^ j · (10 + 27 w) or K = 3 ^ j · (13 + 27 w) with j ≥ 2
climbs, with the Happy cell of column j + 3 ≥ 5. -/
theorem climb_of_residue (j w b : Nat) (hj : 2 ≤ j) (hb : b = 10 ∨ b = 13) : ∃ p : Nat, 3 ≤ p ∧
    HappyCell (carry4 (4 ^ (3 ^ j * (b + 27 * w))) p) (d p (4 ^ (3 ^ j * (b + 27 * w)))) :=
  ⟨j + 3, by omega, happy_of_residue j w b hj hb⟩

/-- FAMILY 6 (THREE ADJACENT DIGITS 1).  If 4 ^ K has no digit 2 in the columns 0..i + 2 (i ≥ 2)
and carries the digit 1 in the columns i, i + 1, i + 2, then by the lane's finite multiplication law
(`R4B.digit_succ`) the power 4 ^ (K + 1) = 4 · 4 ^ K carries the digit 2 in the columns i + 1 and
i + 2, and the exponent K + 1 climbs (family 2). -/
theorem climb_of_three_ones (K i : Nat) (hi : 2 ≤ i) (hq : ∀ p, p < i + 3 → d p (4 ^ K) ≠ 2)
    (h1 : d i (4 ^ K) = 1) (h2 : d (i + 1) (4 ^ K) = 1) (h3 : d (i + 2) (4 ^ K) = 1) :
    ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ (K + 1)) p) (d p (4 ^ (K + 1))) := by
  have hq' : quietN (i + 2 + 1) K := by
    intro p hp
    exact hq p (by omega)
  have e1 := R4B.digit_succ (i + 2) K hq' i (by omega)
  have e2 := R4B.digit_succ (i + 2) K hq' (i + 1) (by omega)
  rw [h1, h2] at e1
  rw [show i + 1 + 1 = i + 2 from by omega, h2, h3] at e2
  apply climb_of_adjacent_twos (K + 1) (i + 1) (by omega)
  · rw [e1]
  · rw [show i + 1 + 1 = i + 2 from by omega, e2]

/-- The window of k + m digits is the window of the k lowest digits followed by the window of the
m next digits. -/
theorem win_split (N : Nat) : ∀ (k s m : Nat), win N s (k + m) = win N s k ++ win N (s + k) m := by
  intro k
  induction k with
  | zero =>
      intro s m
      simp only [Nat.zero_add, Nat.add_zero, win_zero, List.nil_append]
  | succ k ih =>
      intro s m
      rw [show k + 1 + m = k + m + 1 from by omega, win_succ, win_succ, ih (s + 1) m,
        List.cons_append, show s + (k + 1) = s + 1 + k from by omega]

/-- Above the top of N every window is a string of zeros. -/
theorem win_of_lt (N : Nat) : ∀ (k s : Nat), N < 3 ^ s → win N s k = zeros k := by
  intro k
  induction k with
  | zero =>
      intro s _
      rfl
  | succ k ih =>
      intro s hs
      have h0 : d s N = 0 := R1A.digit_zero_of_lt hs
      show d s N :: win N (s + 1) k = 0 :: zeros k
      rw [h0]
      exact congrArg (fun l => 0 :: l) (ih (s + 1) (Nat.lt_of_lt_of_le hs (R1A.three_pow_le (Nat.le_succ s))))

/-- THE OBSTRUCTION LANGUAGE DECIDES THE CLIMB ON THE KERNEL RANGE.  From the receipt
`obstruction_rejects` (the 60 columns 3..62 of 4 ^ K are rejected) follows the climb for every
8 ≤ K < 200: by `climb_fail_iff_lang` a failure would put the window of the columns 3..2 * K − 1
of 4 ^ K in the language; its prefix of 60 digits (K ≥ 32), resp. the window completed by zeros
(K < 32), would then be in the language too (`lang_prefix`, `lang_append_zeros`). -/
theorem climb_of_obstruction (K : Nat) (hK : 8 ≤ K) (h200 : K < 200) :
    ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K)) := by
  refine Classical.byContradiction fun hc => ?_
  have hno : ∀ p, 3 ≤ p → ¬ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K)) := fun p hp hh => hc ⟨p, hp, hh⟩
  have hlang := (climb_fail_iff_lang K (by omega)).1 hno
  have hrej := obstruction_rejects K hK h200
  by_cases h60 : 2 * K - 3 ≤ 60
  · have e : 2 * K - 3 + (60 - (2 * K - 3)) = 60 := by omega
    have hs : win (4 ^ K) 3 60 = win (4 ^ K) 3 (2 * K - 3) ++ win (4 ^ K) (3 + (2 * K - 3)) (60 - (2 * K - 3)) := by
      calc win (4 ^ K) 3 60 = win (4 ^ K) 3 (2 * K - 3 + (60 - (2 * K - 3))) := by rw [e]
        _ = win (4 ^ K) 3 (2 * K - 3) ++ win (4 ^ K) (3 + (2 * K - 3)) (60 - (2 * K - 3)) :=
          win_split (4 ^ K) (2 * K - 3) 3 (60 - (2 * K - 3))
    have e2 : 3 + (2 * K - 3) = 2 * K := by omega
    rw [e2] at hs
    have hz : win (4 ^ K) (2 * K) (60 - (2 * K - 3)) = zeros (60 - (2 * K - 3)) :=
      win_of_lt (4 ^ K) (60 - (2 * K - 3)) (2 * K) (R1C.four_pow_lt K (by omega))
    rw [hz] at hs
    rw [hs] at hrej
    exact hrej (lang_append_zeros _ _ _ hlang)
  · have e : 60 + ((2 * K - 3) - 60) = 2 * K - 3 := by omega
    have hs : win (4 ^ K) 3 (2 * K - 3) = win (4 ^ K) 3 60 ++ win (4 ^ K) (3 + 60) ((2 * K - 3) - 60) := by
      calc win (4 ^ K) 3 (2 * K - 3) = win (4 ^ K) 3 (60 + ((2 * K - 3) - 60)) := by rw [e]
        _ = win (4 ^ K) 3 60 ++ win (4 ^ K) (3 + 60) ((2 * K - 3) - 60) :=
          win_split (4 ^ K) 60 3 ((2 * K - 3) - 60)
    rw [hs] at hlang
    exact hrej (lang_prefix _ _ _ hlang)

/-! ### 2b. The block form of the obstruction language above a non-Happy digit 2 -/

/-- Reading digits 0 and 1 creates no Happy cell, whatever the carry. -/
theorem lang_of_digits : ∀ (l : List Nat), (∀ a ∈ l, a = 0 ∨ a = 1) → ∀ c : Nat, Lang c l := by
  intro l
  induction l with
  | nil =>
      intro _ _
      exact True.intro
  | cons a l ih =>
      intro h c
      rw [Lang_cons]
      obtain ⟨ha, _⟩ := h a (List.mem_cons_self a l)
      exact ⟨Or.inl (by omega), ih (fun b hb => h b (List.mem_cons_of_mem a hb)) _⟩

/-- Reading a string of digits 0 and 1, then the digits 1 and 2, from a carry below four ends in
the carry 3 and creates no Happy cell: after the digit 1 the carry is 1 or 2, so the digit 2 is
allowed, and it carries 3 into the next column. -/
theorem lang_ones_two : ∀ (u : List Nat), (∀ a ∈ u, a = 0 ∨ a = 1) → ∀ c : Nat, c < 4 →
    ∀ l : List Nat, Lang 3 l → Lang c (u ++ 1 :: 2 :: l) := by
  intro u
  induction u with
  | nil =>
      intro _ c hc l hl
      rw [List.nil_append, Lang_cons, Lang_cons]
      have e : ((c + 4 * 1) / 3 + 4 * 2) / 3 = 3 := by omega
      rw [e]
      exact ⟨Or.inl (by decide), Or.inr (Or.inl (by omega)), hl⟩
  | cons a u ih =>
      intro h c hc l hl
      rw [List.cons_append, Lang_cons]
      obtain ⟨ha, _⟩ := h a (List.mem_cons_self a u)
      exact ⟨Or.inl (by omega),
        ih (fun b hb => h b (List.mem_cons_of_mem a hb)) ((c + 4 * a) / 3) (by omega) l hl⟩

/-- THE BLOCK FORM of the obstruction language above a non-Happy digit 2 (the carry into the next
column is 3): a sequence of blocks "0 2" and "u 1 2" (u a string of digits 0 and 1), ending with a
tail of digits 0 and 1.  This is the gap law of rA10a_climb.lean in language form (every digit 2
is preceded by a 1 or by the pair "2 0"); the converse — every string of the language from the
carry 3 has this form — is verified by exhaustive enumeration in `../scripts/r12a_research.py`. -/
inductive Obs : List Nat → Prop
  | nil : Obs []
  | zeroTwo {l : List Nat} : Obs l → Obs (0 :: 2 :: l)
  | onesTwo {u l : List Nat} : (∀ a ∈ u, a = 0 ∨ a = 1) → Obs l → Obs (u ++ 1 :: 2 :: l)
  | tail {l : List Nat} : (∀ a ∈ l, a = 0 ∨ a = 1) → Obs l

/-- Every string of the block form lies in the obstruction language from the carry 3. -/
theorem lang_of_obs : ∀ {l : List Nat}, Obs l → Lang 3 l := by
  intro l h
  induction h with
  | nil => exact True.intro
  | zeroTwo _ ih =>
      rw [Lang_cons, Lang_cons]
      have e : ((3 + 4 * 0) / 3 + 4 * 2) / 3 = 3 := by decide
      rw [e]
      exact ⟨Or.inl (by decide), Or.inr (Or.inl (by decide)), ih⟩
  | onesTwo hu _ ih =>
      exact lang_ones_two u hu 3 (by decide) l ih
  | tail hl => exact lang_of_digits l hl 3

/-! ### 3. The linked-pair laws -/

/-- THE FIRST DIGIT 2 OF 4 ^ K IS SHARED WITH 4 ^ (K + 1) EXACTLY WHEN THE DIGIT BELOW IT IS 0.  If
the digits of 4 ^ K below column q (q ≥ 1) avoid the digit 2 and column q carries it, then column q
of 4 ^ (K + 1) carries the digit 2 exactly when the digit of column q − 1 of 4 ^ K is 0 (which is
also exactly when the cell of column q of 4 ^ K is Happy). -/
theorem shared_first_two_iff (K q : Nat) (hq : 1 ≤ q) (h : ∀ r < q, d r (4 ^ K) ≠ 2)
    (hd : d q (4 ^ K) = 2) : d q (4 ^ (K + 1)) = 2 ↔ d (q - 1) (4 ^ K) = 0 := by
  have hp : 4 * (4 ^ K) = 4 ^ (K + 1) := by rw [Nat.pow_succ]; nring
  have hh := happy_iff_shared_digit (4 ^ K) q
  rw [hp, first_two_happy_iff_zero_below K q hq h hd] at hh
  constructor
  · intro h2
    exact hh.2 ⟨hd, h2⟩
  · intro h0
    exact (hh.1 h0).2

/-- A DIGIT 2 OF 4 ^ (K + 1) BELOW THE FIRST DIGIT 2 OF 4 ^ K IS NEVER HAPPY.  Let the first digit
2 of 4 ^ K sit in column q (q ≥ 2) and let 4 ^ (K + 1) carry the digit 2 in column j + 1 < q with
no digit 2 below.  By the finite multiplication law the digits of 4 ^ (K + 1) below column q are
the sums of adjacent digits of 4 ^ K, so the digits of columns j and j + 1 of 4 ^ K are both 1 and
the carry into column j + 1 of 4 ^ (K + 1) — the digit of column j of 4 ^ (K + 1) — is 1 or 2. -/
theorem first_two_succ_not_happy (K q j : Nat) (hq : 2 ≤ q) (h : ∀ r < q, d r (4 ^ K) ≠ 2)
    (hj : j + 1 < q) (hj1 : ∀ r < j + 1, d r (4 ^ (K + 1)) ≠ 2)
    (hd1 : d (j + 1) (4 ^ (K + 1)) = 2) :
    ¬ HappyCell (carry4 (4 ^ (K + 1)) (j + 1)) (d (j + 1) (4 ^ (K + 1))) := by
  have hq' : quietN (q - 1 + 1) K := by
    rw [show q - 1 + 1 = q from by omega]
    exact h
  have e1 := R4B.digit_succ (q - 1) K hq' j (by omega)
  rw [hd1] at e1
  have hl1 := R1B.digit_lt (j + 1) (4 ^ K)
  have hl0 := R1B.digit_lt j (4 ^ K)
  have hn1 : d (j + 1) (4 ^ K) ≠ 2 := h (j + 1) (by omega)
  have hn0 : d j (4 ^ K) ≠ 2 := h j (by omega)
  -- the digits of columns j and j + 1 of 4 ^ K are both 1
  have hc := carry4_of_quiet_prefix_digit (4 ^ (K + 1)) (j + 1) (by omega) hj1
  rw [show j + 1 - 1 = j from by omega] at hc
  -- the digit of column j of 4 ^ (K + 1) is 1 or 2
  have hval : d j (4 ^ (K + 1)) = 1 ∨ d j (4 ^ (K + 1)) = 2 := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hj0, digit_zero_pow4]
      exact Or.inl rfl
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have e0 := R4B.digit_succ (q - 1) K hq' j' (by omega)
      have hl' := R1B.digit_lt j' (4 ^ K)
      have hn' : d j' (4 ^ K) ≠ 2 := h j' (by omega)
      omega
  intro hcell
  unfold HappyCell at hcell
  obtain ⟨_, hc0 | hc3⟩ := hcell
  · rw [hc] at hc0
    omega
  · rw [hc] at hc3
    omega

/-! ### 4. Receipts -/

/-- The Happy columns of 4 ^ K for 8 ≤ K ≤ 60 (all columns; empty for other exponents). -/
def happyTable : Nat → List Nat
  | 8 => [4, 6, 7] | 9 => [7] | 10 => [10, 11] | 11 => [10] | 12 => [10] | 13 => [14] | 14 => [2, 3, 8, 9, 14, 17] | 15 => [2, 8, 15, 18] | 16 => [8, 11, 13, 18] | 17 => [11, 19] | 18 => [3, 19, 22] | 19 => [3, 5, 14, 22, 23] | 20 => [4, 5, 6, 9, 12, 22] | 21 => [5, 6, 22, 25] | 22 => [6, 11, 14, 25] | 23 => [2, 6, 12, 18, 25] | 24 => [2, 6, 18, 20, 25] | 25 => [3, 7, 19, 20, 25] | 26 => [12, 20, 23] | 27 => [11, 13, 16, 20, 23, 31] | 28 => [11, 20, 24, 28, 29, 32] | 29 => [10, 18, 24, 26, 28, 35] | 30 => [6, 13, 25, 26, 27, 28, 35] | 31 => [13, 20, 25, 27, 28, 31, 35] | 32 => [2, 16, 25, 28, 31, 34, 36] | 33 => [2, 7, 10, 16, 17, 41] | 34 => [8, 11, 16, 21, 27, 33, 41] | 35 => [11, 20, 22, 28, 34, 37] | 36 => [12, 15, 19] | 37 => [7, 12, 39, 46] | 38 => [5, 43, 47] | 39 => [20, 28, 29, 34, 35, 36, 37, 38, 42] | 40 => [10, 16, 20, 26, 29, 34, 36, 37, 38, 49] | 41 => [2, 3, 4, 19, 24, 26, 29, 34, 37, 38, 49, 51] | 42 => [2, 4, 19, 22, 25, 26, 27, 38, 43, 49, 50, 51, 52] | 43 => [19, 22, 26, 27, 41, 46, 47, 50, 51, 52] | 44 => [16, 17, 27, 41, 46, 50, 52] | 45 => [3, 5, 12, 16, 21, 27, 29, 33, 34, 35, 36, 37, 41, 46] | 46 => [3, 10, 15, 20, 22, 27, 29, 34, 35, 36, 37, 46, 48] | 47 => [15, 19, 27, 34, 36, 37, 47, 48] | 48 => [5, 7, 8, 9, 15, 18, 24, 27, 31, 37, 40, 48] | 49 => [8, 9, 18, 23, 27, 28, 40, 41, 48, 53] | 50 => [2, 9, 12, 18, 21, 23, 27, 41, 47, 49, 58, 60] | 51 => [2, 4, 6, 7, 12, 14, 18, 20, 22, 23, 39, 47] | 52 => [3, 4, 7, 13, 14, 18, 19, 20, 23, 39, 47, 52, 62, 64] | 53 => [4, 13, 19, 20, 32, 33, 40, 48, 53, 60] | 54 => [4, 9, 19, 25, 30, 33, 38] | 55 => [4, 6, 19, 30, 33, 35, 44, 67] | 56 => [4, 6, 30, 31, 34, 35, 44, 46, 67, 70] | 57 => [4, 30, 34, 44, 46, 51, 61, 62, 67, 71] | 58 => [4, 8, 10, 11, 12, 13, 27, 44, 51, 58, 59, 62, 67, 71] | 59 => [2, 7, 11, 12, 13, 19, 24, 27, 38, 44, 48, 51, 55, 58, 62, 72] | 60 => [2, 12, 13, 19, 27, 28, 38, 42, 44, 46, 51, 54, 58, 65, 72, 75]
  | _ => []

/-- KERNEL RECEIPT (53 exponents).  For 8 ≤ K ≤ 60 the columns below 80 carrying a Happy cell of
4 ^ K are exactly the entries of the table `happyTable K`. -/
theorem happy_columns_60 : ∀ K : Nat, K < 61 → K < 8 ∨ ∀ p : Nat, p < 80 →
    (HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K)) ↔ p ∈ happyTable K) := by
  decide

/-- The receipt in usable form. -/
theorem happy_columns (K : Nat) (hK : 8 ≤ K) (h61 : K ≤ 60) : ∀ p : Nat, p < 80 →
    (HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K)) ↔ p ∈ happyTable K) := by
  rcases happy_columns_60 K (by omega) with h | h
  · exact absurd h (by omega)
  · exact h

/-- The first Happy column (at least 3) of 4 ^ K for 8 ≤ K < 200 (0 for other exponents). -/
def firstHappy : Nat → Nat
  | 8 => 4 | 9 => 7 | 10 => 10 | 11 => 10 | 12 => 10 | 13 => 14 | 14 => 3 | 15 => 8 | 16 => 8 | 17 => 11 | 18 => 3 | 19 => 3 | 20 => 4 | 21 => 5 | 22 => 6 | 23 => 6 | 24 => 6 | 25 => 3 | 26 => 12 | 27 => 11 | 28 => 11 | 29 => 10 | 30 => 6 | 31 => 13 | 32 => 16 | 33 => 7 | 34 => 8 | 35 => 11 | 36 => 12 | 37 => 7 | 38 => 5 | 39 => 20 | 40 => 10 | 41 => 3 | 42 => 4 | 43 => 19 | 44 => 16 | 45 => 3 | 46 => 3 | 47 => 15 | 48 => 5 | 49 => 8 | 50 => 9 | 51 => 4 | 52 => 3 | 53 => 4 | 54 => 4 | 55 => 4 | 56 => 4 | 57 => 4 | 58 => 4 | 59 => 7 | 60 => 12 | 61 => 5 | 62 => 13 | 63 => 10 | 64 => 16 | 65 => 16 | 66 => 4 | 67 => 9 | 68 => 3 | 69 => 9 | 70 => 5 | 71 => 5 | 72 => 3 | 73 => 3 | 74 => 6 | 75 => 11 | 76 => 4 | 77 => 5 | 78 => 5 | 79 => 3 | 80 => 6 | 81 => 9 | 82 => 9 | 83 => 9 | 84 => 7 | 85 => 5 | 86 => 5 | 87 => 5 | 88 => 9 | 89 => 4 | 90 => 5 | 91 => 5 | 92 => 14 | 93 => 13 | 94 => 10 | 95 => 3 | 96 => 9 | 97 => 12 | 98 => 12 | 99 => 3 | 100 => 3 | 101 => 4 | 102 => 20 | 103 => 27 | 104 => 9 | 105 => 9 | 106 => 3 | 107 => 7 | 108 => 11 | 109 => 12 | 110 => 6 | 111 => 6 | 112 => 6 | 113 => 6 | 114 => 5 | 115 => 5 | 116 => 5 | 117 => 5 | 118 => 6 | 119 => 10 | 120 => 10 | 121 => 20 | 122 => 3 | 123 => 4 | 124 => 5 | 125 => 11 | 126 => 3 | 127 => 3 | 128 => 6 | 129 => 6 | 130 => 6 | 131 => 6 | 132 => 4 | 133 => 3 | 134 => 4 | 135 => 4 | 136 => 4 | 137 => 4 | 138 => 4 | 139 => 4 | 140 => 18 | 141 => 8 | 142 => 6 | 143 => 6 | 144 => 9 | 145 => 5 | 146 => 5 | 147 => 4 | 148 => 7 | 149 => 3 | 150 => 6 | 151 => 6 | 152 => 7 | 153 => 3 | 154 => 3 | 155 => 10 | 156 => 10 | 157 => 4 | 158 => 13 | 159 => 13 | 160 => 3 | 161 => 12 | 162 => 5 | 163 => 5 | 164 => 5 | 165 => 28 | 166 => 16 | 167 => 17 | 168 => 17 | 169 => 6 | 170 => 4 | 171 => 10 | 172 => 6 | 173 => 6 | 174 => 5 | 175 => 5 | 176 => 3 | 177 => 7 | 178 => 6 | 179 => 5 | 180 => 3 | 181 => 3 | 182 => 4 | 183 => 29 | 184 => 8 | 185 => 5 | 186 => 8 | 187 => 3 | 188 => 8 | 189 => 13 | 190 => 10 | 191 => 8 | 192 => 9 | 193 => 10 | 194 => 10 | 195 => 6 | 196 => 7 | 197 => 7 | 198 => 7 | 199 => 7
  | _ => 0

/-- KERNEL RECEIPT (192 exponents).  For 8 ≤ K < 200 the column `firstHappy K` is at least 3, its
cell is Happy, and no column between 3 and it carries a Happy cell. -/
theorem first_happy_200 : ∀ K : Nat, K < 200 → K < 8 ∨
    (3 ≤ firstHappy K ∧ HappyCell (carry4 (4 ^ K) (firstHappy K)) (d (firstHappy K) (4 ^ K)) ∧
      ∀ p : Nat, p < firstHappy K - 3 → ¬ HappyCell (carry4 (4 ^ K) (p + 3)) (d (p + 3) (4 ^ K))) := by
  decide

/-- The receipt in usable form. -/
theorem first_happy (K : Nat) (hK : 8 ≤ K) (h200 : K < 200) :
    3 ≤ firstHappy K ∧ HappyCell (carry4 (4 ^ K) (firstHappy K)) (d (firstHappy K) (4 ^ K)) ∧
      ∀ p : Nat, 3 ≤ p → p < firstHappy K → ¬ HappyCell (carry4 (4 ^ K) p) (d p (4 ^ K)) := by
  rcases first_happy_200 K h200 with h | h
  · exact absurd h (by omega)
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, fun p hp1 hp2 => ?_⟩
    have e : p - 3 + 3 = p := by omega
    have hn := h3 (p - 3) (by omega)
    rw [e] at hn
    exact hn

#print axioms cong_mul_e
#print axioms digits_of_residue
#print axioms carry4_residue_zero
#print axioms happy_of_residue_core
#print axioms happy_of_residue
#print axioms climb_of_residue
#print axioms climb_of_three_ones
#print axioms shared_first_two_iff
#print axioms first_two_succ_not_happy
#print axioms happy_columns_60
#print axioms happy_columns
#print axioms first_happy_200
#print axioms first_happy

#print axioms carry4_mod
#print axioms carry4_of_quiet_prefix_digit
#print axioms happy_of_shared_two
#print axioms climb_of_shared_two
#print axioms happy_of_succ_loud
#print axioms happy_of_adjacent_twos
#print axioms climb_of_adjacent_twos
#print axioms first_two_happy_iff_zero_below
#print axioms climb_of_first_two_zero_below
#print axioms happy_of_zero_below
#print axioms climb_of_zero_below
#print axioms win_zero
#print axioms win_succ
#print axioms strCarry_nil
#print axioms strCarry_cons
#print axioms carry4_eq_strCarry
#print axioms Lang_nil
#print axioms Lang_cons
#print axioms not_happy_iff
#print axioms no_happy_window_iff
#print axioms no_happy_iff
#print axioms no_happy_iff_finite
#print axioms climb_fail_iff_lang
#print axioms lang_prefix
#print axioms zeros_succ
#print axioms lang_zeros
#print axioms lang_append_zeros
#print axioms langB_iff
#print axioms obstruction_rejects_60
#print axioms obstruction_rejects
#print axioms win_split
#print axioms win_of_lt
#print axioms climb_of_obstruction
#print axioms lang_of_digits
#print axioms lang_ones_two
#print axioms lang_of_obs

end R12A
