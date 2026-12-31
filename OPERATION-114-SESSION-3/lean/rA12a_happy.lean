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
  rejects the 60 columns 3..62 of every 4 ^ K with 8 ≤ K < 200).
  Part 3 — the linked-pair laws: `happy_of_shared_two` (the exact form of the proposed
  `happy_of_succ_loud`: no quietness hypothesis is needed), `shared_first_two_iff` (the first
  digit 2 of 4 ^ K is shared with 4 ^ (K + 1) exactly when the digit below it is 0) and
  `first_two_succ_not_happy` (a digit 2 of 4 ^ (K + 1) below the first digit 2 of 4 ^ K, born
  from two adjacent digits 1, is never Happy).
  Part 4 — receipts: the Happy columns of 4 ^ K for 8 ≤ K ≤ 60 (`happy_columns_60`) and the
  first Happy column of 4 ^ K for 8 ≤ K < 200 (`first_happy_200`).

Research (exact arithmetic, `../scripts/r12a_research.py` and `r12a_check.py`): the obstruction
language is recognised by the four-state carry automaton with the two transitions
(state 0, digit 2) and (state 3, digit 2) removed; it has growth rate 2.4812 (the largest root of
x ^ 3 − 2 x ^ 2 − 2 x + 2), and above a non-Happy digit 2 it is the set of strings
("02" ∪ {0, 1} * "12") * {0, 1} * (the gap law of rA10a_climb.lean in language form).  No power
4 ^ K with 8 ≤ K < 3 ^ 16 lies in it; the exit delays are geometric with ratio 2.4812 / 3.

Refuted forms (exact arithmetic; smallest counterexamples):
  * "between two digit-2 columns of 4 ^ K at distance ≥ 2 with a zero digit in between one of
    the two is Happy" — false; smallest counterexample K = 7 (4 ^ 7 = 211110211₃, digit 2 in
    columns 2 and 8, digit 0 in column 3, no Happy cell at all), and for K ≥ 8 the smallest
    counterexample is K = 13 (4 ^ 13 = 11200021111001111₃: digit 2 in columns 10 and 14, digit 0
    in column 11, the cell of column 10 is not Happy).
  * "the last digit 2 of 4 ^ K is Happy" and "the digit 2 of the largest column is Happy" —
    false; smallest counterexample K = 7 (the digit 2 of column 8 has carry 1), for K ≥ 8 the
    smallest counterexample is K = 26 (4 ^ 26 = 210212120220220211102011121012021₃: the digit 2
    of column 32 has carry 2).
  * "the leading digit 2 of 4 ^ K is Happy" — false; smallest counterexample K = 7 (the leading
    digit 2 has carry 1), for K ≥ 8 the smallest counterexample is K = 26.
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
  rw [carry4_mod, hc, R7A.digit_mod_window N (p' + 1) p' (by omega)]

/-! ### 1. Universal families of the climb -/

/-- A DIGIT 2 SHARED BY 4 ^ K AND 4 ^ (K + 1) IS A HAPPY CELL (no quietness hypothesis is needed:
this is the exact form of the proposed linked-pair lemma `happy_of_succ_loud`). -/
theorem happy_of_shared_two (K q : Nat) (h1 : d q (4 ^ K) = 2) (h2 : d q (4 ^ (K + 1)) = 2) :
    HappyCell (carry4 (4 ^ K) q) (d q (4 ^ K)) := by
  apply (happy_iff_shared_digit (4 ^ K) q).2
  refine ⟨h1, ?_⟩
  have hp : 4 ^ (K + 1) = 4 * 4 ^ K := by rw [Nat.pow_succ]; nring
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
        exact absurd ⟨h1, h2⟩ (by omega)
  | succ k ih =>
      rw [win_succ, Lang_cons, ← carry4_succ]
      constructor
      · intro h
        exact ⟨(not_happy_iff N s).1 (h s (Nat.le_refl s) (by omega)),
          (ih (s + 1)).2 (fun p h1 h2 => h p (by omega) (by omega))⟩
      · intro hcell p h1 h2
        by_cases hps : p = s
        · subst hps
          exact (not_happy_iff N p).2 hcell.1
        · exact (ih (s + 1)).1 hcell.2 p (by omega) (by omega)

/-- THE OBSTRUCTION THEOREM.  N has no Happy cell in the columns s, s + 1, … exactly when every
window of its digits from column s on lies in the obstruction language read from the carry into
column s. -/
theorem no_happy_iff (N s : Nat) :
    (∀ p, s ≤ p → ¬ HappyCell (carry4 N p) (d p N)) ↔ ∀ k, Lang (carry4 N s) (win N s k) := by
  constructor
  · intro h k
    exact (no_happy_window_iff N s k).2 (fun p h1 _ => h p h1)
  · intro h p hp
    exact ((no_happy_window_iff N s (p - s + 1)).1 (h (p - s + 1))) p hp (by omega)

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
      rw [List.cons_append, Lang_cons] at h ⊢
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
      rw [List.cons_append, Lang_cons] at h ⊢
      exact ⟨h.1, ih k _ h.2⟩

/-- The membership test of the obstruction language. -/
def langB : Nat → List Nat → Bool
  | _, [] => true
  | c, a :: l => (a != 2 || c == 1 || c == 2) && langB ((c + 4 * a) / 3) l

/-- The membership test decides the language. -/
theorem langB_iff : ∀ (l : List Nat) (c : Nat), langB c l = true ↔ Lang c l
  | [], _ => Iff.rfl
  | a :: l, c => by
      rw [langB, Lang_cons]
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, langB_iff l]

/-- KERNEL RECEIPT (the obstruction automaton).  For every 8 ≤ K < 200 the string of the 60
digits of 4 ^ K in the columns 3..62 is rejected by the obstruction language read from the carry
into column 3. -/
theorem obstruction_rejects_60 : ∀ K : Nat, 8 ≤ K → K < 200 →
    langB (carry4 (4 ^ K) 3) (win (4 ^ K) 3 60) = false := by
  decide

/-- The receipt in language form. -/
theorem obstruction_rejects_60' (K : Nat) (hK : 8 ≤ K) (h200 : K < 200) :
    ¬ Lang (carry4 (4 ^ K) 3) (win (4 ^ K) 3 60) := by
  intro h
  have hb := (langB_iff (win (4 ^ K) 3 60) (carry4 (4 ^ K) 3)).2 h
  have hf := obstruction_rejects_60 K hK h200
  rw [hf] at hb
  exact Bool.noConfusion hb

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
#print axioms obstruction_rejects_60'

end R12A
