/-
rA13a_stream.lean — SELECTOR ROUND r13a — THE SPINE WINDOW AND THE u*-STREAM OF THE MONOLITH IN
CORE LEAN (Operation 114, session 3).

Lean 4.33.0-rc2 core only (imports `spine`, `r4d_element`, `r6a_selector`, `rA11a_ustar`, all of them
earlier lane modules: the capital `A` sorts after every digit, and `rA13a_stream.lean` sorts after
`rA11a_ustar.lean`).  No placeholders, no new axioms, no kernel-bypass tactics, no
`exponentiation.threshold` option.  Kernel evaluation (`decide`) only on closed constants whose
powers have exponents below the default threshold (`4 ^ 13`, `e 1`, `e 3 = (4 ^ 27 − 1) / 81`).

This file ports Section 4 and Section 5 of `GSTUSTARSpine.lean` (the spine window, the break law,
the stream predicate and the reduction theorem) and the static laws of `GSTUSTARSocket.lean`
(§2: `multiple_ifs`, `strata_descent`; §3: `decimation_recursion`) to the lane.  Every proof body
of the monolith is a placeholder; here every statement is proved, in the monolith's form.

Digit convention (as in spine.lean): `d p x = x / 3 ^ p % 3`, LSB-indexed (the monolith's `digit3 x p`).
The monolith's `lteCoeff s` is the cascade unit `e s` of spine.lean (`R8C.lteCoeff_eq`), and the
monolith's `uStarMulDigit n i = digit3 (n * lteCoeff i) i` is `R11A.uStarMulDigit n i = d i (n * e i)`.
The socket's objects are those of `R11A`: `ustar`, `ustarInv`, `MsetList` (the monolith's `Mset d`,
as the list of its members, without repetitions), `InStrata`.

Contents.
  Part 0 — digit shifts: multiplying by `3 ^ v` shifts the digits `v` columns up (`digit_shift_pow`,
    `digit_lt_pow`, `uStarMulDigit_mul_pow`, `uStarMulDigit_lt_pow`, `uStarMulDigit_mul_three`).
  Part 1 — the spine window (the monolith's `spine_window_read`): for a paid anchor
    `4 ^ c < 3 ^ (k + 1)` rows `k + 1 .. 2 k + 1` of `4 ^ (c + 3 ^ k * j)` are the digits `0 .. k`
    of the u*-multiple `j * 4 ^ c * u*`.  The monolith's hypothesis `3 ∤ j` is not needed
    (`spine_window_read_all`); the hypothesis `4 ^ c < 3 ^ (k + 1)` is (`refuted_window_without_roof`,
    smallest counterexample `(c, k, j, i) = (1, 0, 0, 0)`).
  Part 2 — the break law (the monolith's `spine_break_law`): with `v = v3 j`, the u*-read holds
    through every row `k + 1 + i` with `i ≤ k + 2 v` and the first mismatch is exactly at row
    `2 k + 2 + 2 v`.  The break row is read exactly (`spine_break_row`: it is digit `k + 1 + 2 v` of
    the core plus 2 modulo 3 — the monolith's boundary term), and it is a trap door
    (`spine_break_trap`: digit 2 exactly when that core digit is 0).  The floor `1 ≤ k + v3 j` is
    needed: without it the law fails first at `(c, k, j) = (0, 0, 2)` (`refuted_break_without_floor`);
    the monolith's comment cites `(0, 0, 5)`, a later instance of the same failure.
  Part 3 — the stream (the monolith's `uStarStream`, `shadow_iff_ustar_stream_clean`): `uStarStream m`
    says that every digit of `4 ^ m` is a Cantor digit; `m` is a shadow exactly when its stream is
    clean (a digit below 3 is at most 1 exactly when it is not 2; the equivalence needs no bound on
    `m`).  `uStarStream` at an anchor is the lane's `R6A.UstarClean`.
  Part 4 — the stream and the socket: the window of an anchor is the level-`k + 1` stratum of the
    core `j * 4 ^ c` (`window_clean_iff_core_in_mset`): rows `0 .. 2 k + 1` of `4 ^ (c + 3 ^ k * j)`
    are clean exactly when `j * 4 ^ c` rides `MsetList (k + 1)`; a shadow puts its core in the
    stratum (`shadow_core_in_mset`); a core that rides the strata at every level has a clean window
    (`window_of_in_strata`), and its ride is the clean u*-stream of the core
    (`in_strata_core_iff_clean`).  The level-by-level extension of the window beyond row `2 k + 1`
    is REFUTED (`refuted_window_extension`, smallest instance `(c, k, j) = (0, 0, 1)`; at a covered
    anchor `refuted_window_extension_covered`: `m = 10 = 1 + 3 ^ 2`, anchor `(1, 2, 1)`, rows
    `0 .. 6` of `4 ^ 10` clean while digit 3 of the core `4` is 2).  So the ride of the
    core at the levels above `k + 1` is not a consequence of the clean rows of the power, and no
    equivalence between `Shadow m` and `InStrata (j * 4 ^ c)` is claimed or proved here.
  Part 5 — the socket's static laws: `multiple_ifs` (the level-local IFS
    `M_{n+1} = 3 M_n ⊔ (u*⁻¹ + 3 M_n)` with its two residue classes), `strata_descent` and its
    converse (`InStrata j ↔ InStrata (j / 3)` for `3 ∣ j`), `decimation_recursion` (the monolith's
    level-local law `digit_w (j · u*) = (q_w + γ_w (a_w)) % 3`).
  Part 6 — receipts: the streams of the paid exponents 0, 1, 4 are clean; the stream of 13 (the
    seam exponent, covered anchor `(1, 1, 4)`) is clean in rows 0 .. 9 and carries the digit 2 in
    row 10; the head contact for the exponents below 13.

Exact-arithmetic cross-check: `../scripts/r13a_check.py` (the window and break laws on all paid
anchors with `c ∈ {0, 1, 4}`, `k ≤ 12`, `j < 3 ^ 6`; the stream and window statements on all
`m < 3 ^ 12`; the socket laws on the levels `n ≤ 8` and all `j < 3 ^ 8`).
-/

import spine
import r4d_element
import r6a_selector
import rA11a_ustar

set_option maxHeartbeats 4000000

namespace R13A

/-! ### Part 0 — digit shifts by powers of three -/

/-- Digit 0 of three times a number is 0. -/
theorem digit_zero_mul_three (x : Nat) : d 0 (3 * x) = 0 := by
  unfold d
  rw [Nat.pow_zero, Nat.div_one, Nat.mul_mod_right]

/-- Multiplying by three shifts every digit one column up: digit `i + 1` of `3 * x` is digit `i` of `x`. -/
theorem digit_succ_mul_three (x i : Nat) : d (i + 1) (3 * x) = d i x := by
  have h := R7A.digit_shift_up x 0 i (by decide)
  rw [Nat.add_zero] at h
  exact h

/-- Multiplying by `3 ^ v` shifts every digit `v` columns up: digit `v + i` of `3 ^ v * x` is digit
`i` of `x`. -/
theorem digit_shift_pow (v x i : Nat) : d (v + i) (3 ^ v * x) = d i x := by
  induction v with
  | zero => simp
  | succ v ih =>
      have hp : 3 ^ (v + 1) * x = 3 * (3 ^ v * x) := by rw [Nat.pow_succ]; nring
      have hidx : v + 1 + i = v + i + 1 := by omega
      rw [hp, hidx, digit_succ_mul_three, ih]

/-- The digits below column `v` of `3 ^ v * x` vanish. -/
theorem digit_lt_pow (v x i : Nat) (h : i < v) : d i (3 ^ v * x) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, v = i + 1 + w := ⟨v - i - 1, by omega⟩
  have h1 : 3 ^ (w + 1) = 3 ^ w * 3 := Nat.pow_succ 3 w
  have h2 : i + 1 + w = i + (w + 1) := by omega
  have hp : 3 ^ v * x = 3 ^ i * (3 * (3 ^ w * x)) := by
    rw [hw, h2, Nat.pow_add, h1]
    nring
  rw [hp]
  unfold d
  rw [Nat.mul_div_cancel_left _ (three_pow_pos i), Nat.mul_mod_right]

/-- Digit `i` of `x * u*` is digit `i + 1` of `3 * x * u*`. -/
theorem uStarMulDigit_mul_three (x i : Nat) :
    R11A.uStarMulDigit (3 * x) (i + 1) = R11A.uStarMulDigit x i := by
  unfold R11A.uStarMulDigit
  rw [show 3 * x * e (i + 1) = 3 * (x * e (i + 1)) from by nring, digit_succ_mul_three]
  exact R11A.uStarMulDigit_level x i (i + 1) (by omega)

/-- Digit 0 of `3 * x * u*` is 0. -/
theorem uStarMulDigit_mul_three_zero (x : Nat) : R11A.uStarMulDigit (3 * x) 0 = 0 := by
  unfold R11A.uStarMulDigit
  have he0 : e 0 = 1 := rfl
  rw [he0, Nat.mul_one]
  exact digit_zero_mul_three x

/-- Multiplying by `3 ^ v` shifts the u*-multiple digits: digit `v + i` of `3 ^ v * x * u*` is digit
`i` of `x * u*`. -/
theorem uStarMulDigit_mul_pow (v x i : Nat) :
    R11A.uStarMulDigit (3 ^ v * x) (v + i) = R11A.uStarMulDigit x i := by
  unfold R11A.uStarMulDigit
  rw [show 3 ^ v * x * e (v + i) = 3 ^ v * (x * e (v + i)) from by nring, digit_shift_pow]
  exact R11A.uStarMulDigit_level x i (v + i) (by omega)

/-- The u*-multiple digits of `3 ^ v * x` below column `v` vanish. -/
theorem uStarMulDigit_lt_pow (v x i : Nat) (h : i < v) : R11A.uStarMulDigit (3 ^ v * x) i = 0 := by
  unfold R11A.uStarMulDigit
  rw [show 3 ^ v * x * e i = 3 ^ v * (x * e i) from by nring]
  exact digit_lt_pow v (x * e i) i h

/-! ### Part 1 — the spine window (the monolith's `spine_window_read`) -/

/-- THE SPINE-WINDOW LAW, for every `j`.  If the anchor is paid (`4 ^ c < 3 ^ (k + 1)`), then for
every `i ≤ k` row `k + 1 + i` of `4 ^ (c + 3 ^ k * j)` is digit `i` of the u*-multiple
`j * 4 ^ c * u*` (Theorem I of spine.lean and the level independence of the u*-multiple read). -/
theorem spine_window_read_all (c k j : Nat) (h : 4 ^ c < 3 ^ (k + 1)) (i : Nat) (hi : i ≤ k) :
    d (k + 1 + i) (4 ^ (c + 3 ^ k * j)) = R11A.uStarMulDigit (j * 4 ^ c) i := by
  rw [theorem_I' c j k i h hi, R11A.uStarMulDigit_level (4 ^ c * j) i k hi]
  unfold R11A.uStarMulDigit
  exact congrArg (d i) (by nring)

/-- THE SPINE-WINDOW LAW (the monolith's `spine_window_read`).  For a paid anchor and a core `j`
not divisible by 3, rows `k + 1 .. 2 k + 1` of `4 ^ (c + 3 ^ k * j)` are a carry-free read of the
digits `0 .. k` of the u*-multiple `j * 4 ^ c * u*`.  The hypothesis on `j` is the monolith's; the
law holds without it (`spine_window_read_all`). -/
theorem spine_window_read (c k j : Nat) (h : 4 ^ c < 3 ^ (k + 1)) (_hj : j % 3 ≠ 0) :
    ∀ i ≤ k, d (k + 1 + i) (4 ^ (c + 3 ^ k * j)) = R11A.uStarMulDigit (j * 4 ^ c) i :=
  spine_window_read_all c k j h

/-- REFUTED FORM (exact arithmetic; smallest counterexample `(c, k, j, i) = (1, 0, 0, 0)`).  The
spine-window law without its hypothesis `4 ^ c < 3 ^ (k + 1)` is false: at `(c, k, j) = (1, 0, 0)`
the anchor is not paid (`4 ^ 1 = 4 ≥ 3`), row 1 of `4 ^ (1 + 3 ^ 0 * 0) = 11₃` is 1 while digit 0
of the core `0 * 4 ^ 1 * u*` is 0. -/
theorem refuted_window_without_roof :
    ¬ (∀ c k j i : Nat, i ≤ k → d (k + 1 + i) (4 ^ (c + 3 ^ k * j)) = R11A.uStarMulDigit (j * 4 ^ c) i) := by
  intro h
  have h1 := h 1 0 0 0 (by decide)
  have h2 : d (0 + 1 + 0) (4 ^ (1 + 3 ^ 0 * 0)) = 1 := by decide
  have h3 : R11A.uStarMulDigit (0 * 4 ^ 1) 0 = 0 := by decide
  omega

/-! ### Part 2 — the break law (the monolith's `spine_break_law`) -/

/-- THE BREAK ROW AT AN EXPLICIT SPLIT, EXACT (the monolith's boundary term: row `2 k + 2 + 2 v`
reads digit `k + 1 + 2 v` of the core shifted by 2 modulo 3).  Write `j = 3 ^ v * j'` with
`3 ∤ j'`, let the anchor be paid (`4 ^ c < 3 ^ (k + 1)`) and let `1 ≤ k + v`.  Then row
`2 k + 2 + 2 v` of `4 ^ (c + 3 ^ k * j)` is digit `k + 1 + 2 v` of the core `j * 4 ^ c * u*` plus 2,
modulo 3 (Theorem II of spine.lean at the scale `k + v`). -/
theorem spine_break_row_of_split (c k v j' : Nat) (h : 4 ^ c < 3 ^ (k + 1)) (hs : 1 ≤ k + v)
    (hj' : j' % 3 ≠ 0) :
    d (2 * k + 2 + 2 * v) (4 ^ (c + 3 ^ k * (3 ^ v * j')))
      = (R11A.uStarMulDigit (3 ^ v * j' * 4 ^ c) (k + 1 + 2 * v) + 2) % 3 := by
  have hlt : 4 ^ c < 3 ^ (k + v + 1) := by
    have hle : 3 ^ (k + 1) ≤ 3 ^ (k + v + 1) := R1A.three_pow_le (by omega)
    omega
  have hmul : 3 ^ k * (3 ^ v * j') = 3 ^ (k + v) * j' := by
    rw [Nat.pow_add]
    nring
  have hpow : 4 ^ (c + 3 ^ k * (3 ^ v * j')) = 4 ^ (c + 3 ^ (k + v) * j') := by rw [hmul]
  rw [hpow]
  have hII := theorem_II c j' (k + v) hs hj' hlt
  have hidx : 2 * k + 2 + 2 * v = 2 * (k + v) + 2 := by omega
  rw [hidx]
  have hR : R11A.uStarMulDigit (3 ^ v * j' * 4 ^ c) (k + 1 + 2 * v)
      = d (k + v + 1) (4 ^ c * j' * e (k + v + 1)) := by
    have hidx2 : k + 1 + 2 * v = v + (k + v + 1) := by omega
    rw [hidx2, show 3 ^ v * j' * 4 ^ c = 3 ^ v * (j' * 4 ^ c) from by nring, uStarMulDigit_mul_pow]
    unfold R11A.uStarMulDigit
    exact congrArg (d (k + v + 1)) (by nring)
  rw [hR, hII]

/-- THE BREAK LAW AT AN EXPLICIT SPLIT.  Write `j = 3 ^ v * j'` with `3 ∤ j'`, let the anchor be
paid (`4 ^ c < 3 ^ (k + 1)`) and let `1 ≤ k + v`.  Then the u*-read of `4 ^ (c + 3 ^ k * j)` holds
through every row `k + 1 + i` with `i ≤ k + 2 v` (rows `k + 1 .. k + v` are the zero head, the
others are the window at the scale `k + v`), and it breaks exactly at row `2 k + 2 + 2 v`: there
the digit of the power differs from digit `k + 1 + 2 v` of the core `j * 4 ^ c * u*`. -/
theorem spine_break_law_of_split (c k v j' : Nat) (h : 4 ^ c < 3 ^ (k + 1)) (hs : 1 ≤ k + v)
    (hj' : j' % 3 ≠ 0) :
    (∀ i ≤ k + 2 * v,
        d (k + 1 + i) (4 ^ (c + 3 ^ k * (3 ^ v * j'))) = R11A.uStarMulDigit (3 ^ v * j' * 4 ^ c) i) ∧
      d (2 * k + 2 + 2 * v) (4 ^ (c + 3 ^ k * (3 ^ v * j')))
        ≠ R11A.uStarMulDigit (3 ^ v * j' * 4 ^ c) (k + 1 + 2 * v) := by
  have hrow := spine_break_row_of_split c k v j' h hs hj'
  have hlt : 4 ^ c < 3 ^ (k + v + 1) := by
    have hle : 3 ^ (k + 1) ≤ 3 ^ (k + v + 1) := R1A.three_pow_le (by omega)
    omega
  have hmul : 3 ^ k * (3 ^ v * j') = 3 ^ (k + v) * j' := by
    rw [Nat.pow_add]
    nring
  have hpow : 4 ^ (c + 3 ^ k * (3 ^ v * j')) = 4 ^ (c + 3 ^ (k + v) * j') := by rw [hmul]
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_ge i v with hlt' | _hge
    · have hrow0 : k + 1 + i ≤ k + v := by omega
      rw [hpow, theorem_I_low c j' (k + v) (k + 1 + i) hrow0,
        R1A.digit_zero_of_lt (show 4 ^ c < 3 ^ (k + 1 + i) from
          Nat.lt_of_lt_of_le h (R1A.three_pow_le (by omega)))]
      rw [show 3 ^ v * j' * 4 ^ c = 3 ^ v * (j' * 4 ^ c) from by nring]
      exact (uStarMulDigit_lt_pow v (j' * 4 ^ c) i hlt').symm
    · obtain ⟨i', rfl⟩ : ∃ i', i = v + i' := ⟨i - v, by omega⟩
      have hi' : i' ≤ k + v := by omega
      have hidx : k + 1 + (v + i') = k + v + 1 + i' := by omega
      rw [hpow, hidx, theorem_I' c j' (k + v) i' hlt hi']
      have hR : R11A.uStarMulDigit (3 ^ v * j' * 4 ^ c) (v + i') = d i' (4 ^ c * j' * e (k + v)) := by
        rw [show 3 ^ v * j' * 4 ^ c = 3 ^ v * (j' * 4 ^ c) from by nring, uStarMulDigit_mul_pow,
          R11A.uStarMulDigit_level (4 ^ c * j') i' (k + v) hi']
        unfold R11A.uStarMulDigit
        exact congrArg (d i') (by nring)
      rw [hR]
  · rw [hrow]
    have hl := R11A.uStarMulDigit_lt (3 ^ v * j' * 4 ^ c) (k + 1 + 2 * v)
    omega

/-- THE BREAK ROW (the monolith's boundary term, in its exact form).  For a paid anchor, a positive
core `j` and the floor `1 ≤ k + v3 j`: row `2 k + 2 + 2 v3 j` of `4 ^ (c + 3 ^ k * j)` is digit
`k + 1 + 2 v3 j` of the u*-multiple `j * 4 ^ c * u*` plus 2, modulo 3. -/
theorem spine_break_row (c k j : Nat) (h : 4 ^ c < 3 ^ (k + 1)) (hj : 0 < j)
    (hk : 1 ≤ k + v3 j) :
    d (2 * k + 2 + 2 * v3 j) (4 ^ (c + 3 ^ k * j))
      = (R11A.uStarMulDigit (j * 4 ^ c) (k + 1 + 2 * v3 j) + 2) % 3 := by
  obtain ⟨hj', hj3⟩ := v3_spec j hj
  have hr := spine_break_row_of_split c k (v3 j) (j / 3 ^ v3 j) h hk hj3
  rw [← hj'] at hr
  exact hr

/-- THE BREAK LAW (the monolith's `spine_break_law`).  For a paid anchor, a positive core `j` and
the floor `1 ≤ k + v3 j`: the u*-read of `4 ^ (c + 3 ^ k * j)` holds through every row
`k + 1 + i` with `i ≤ k + 2 v3 j`, and its first mismatch with the u*-multiple `j * 4 ^ c * u*` is
exactly at row `2 k + 2 + 2 v3 j`. -/
theorem spine_break_law (c k j : Nat) (h : 4 ^ c < 3 ^ (k + 1)) (hj : 0 < j)
    (hk : 1 ≤ k + v3 j) :
    (∀ i ≤ k + 2 * v3 j,
        d (k + 1 + i) (4 ^ (c + 3 ^ k * j)) = R11A.uStarMulDigit (j * 4 ^ c) i) ∧
      d (2 * k + 2 + 2 * v3 j) (4 ^ (c + 3 ^ k * j))
        ≠ R11A.uStarMulDigit (j * 4 ^ c) (k + 1 + 2 * v3 j) := by
  obtain ⟨hj', hj3⟩ := v3_spec j hj
  have hs := spine_break_law_of_split c k (v3 j) (j / 3 ^ v3 j) h hk hj3
  rw [← hj'] at hs
  exact hs

/-- REFUTED FORM (exact arithmetic; smallest counterexample `(c, k, j) = (0, 0, 2)`).  The break
law without its floor `1 ≤ k + v3 j` is false: at `(c, k, j) = (0, 0, 2)` the exponent is `2`,
`4 ^ 2 = 121₃`, row 2 is 1 and digit 1 of the core `2 * u*` is 1 as well, so the read does not
break at row `2 k + 2 = 2`.  (The monolith's comment cites `(0, 0, 5)`; the failure starts at
`j = 2`.) -/
theorem refuted_break_without_floor :
    d 2 (4 ^ (0 + 3 ^ 0 * 2)) = R11A.uStarMulDigit (2 * 4 ^ 0) 1 := by decide

/-- THE TRAP DOOR AT THE BREAK ROW.  Under the hypotheses of the break law, row `2 k + 2 + 2 v3 j`
of `4 ^ (c + 3 ^ k * j)` carries the digit 2 exactly when digit `k + 1 + 2 v3 j` of the core
`j * 4 ^ c * u*` is 0. -/
theorem spine_break_trap (c k j : Nat) (h : 4 ^ c < 3 ^ (k + 1)) (hj : 0 < j)
    (hk : 1 ≤ k + v3 j) :
    d (2 * k + 2 + 2 * v3 j) (4 ^ (c + 3 ^ k * j)) = 2 ↔
      R11A.uStarMulDigit (j * 4 ^ c) (k + 1 + 2 * v3 j) = 0 := by
  rw [spine_break_row c k j h hj hk]
  have hlt := R11A.uStarMulDigit_lt (j * 4 ^ c) (k + 1 + 2 * v3 j)
  omega

/-! ### Part 3 — the stream (the monolith's `uStarStream` and `shadow_iff_ustar_stream_clean`) -/

/-- THE FULL STREAM PREDICATE (the monolith's `uStarStream`): every digit of `4 ^ m` is a Cantor
digit (`≤ 1`). -/
def uStarStream (m : Nat) : Prop := ∀ p : Nat, d p (4 ^ m) ≤ 1

/-- THE REDUCTION THEOREM (the monolith's `shadow_iff_ustar_stream_clean`): `m` is a shadow
exactly when its stream is clean — a digit below 3 is at most 1 exactly when it is not 2.  The
equivalence holds for every `m` (the monolith states it for `5 ≤ m`). -/
theorem shadow_iff_ustar_stream_clean (m : Nat) : R4D.Shadow m ↔ uStarStream m := by
  constructor
  · intro hsh p
    have hsh' : ∀ p, d p (4 ^ m) ≠ 2 := hsh
    have hne : d p (4 ^ m) ≠ 2 := hsh' p
    have hlt : d p (4 ^ m) < 3 := digit_lt p (4 ^ m)
    omega
  · intro hs
    have hs' : ∀ p, d p (4 ^ m) ≤ 1 := hs
    intro p
    have hle : d p (4 ^ m) ≤ 1 := hs' p
    have hlt : d p (4 ^ m) < 3 := digit_lt p (4 ^ m)
    omega

/-- The reduction theorem in the monolith's form, with its bound on `m`. -/
theorem shadow_iff_ustar_stream_clean_five (m : Nat) (_hm : 5 ≤ m) : R4D.Shadow m ↔ uStarStream m :=
  shadow_iff_ustar_stream_clean m

/-- The stream at an anchor is the lane's clean-stream predicate `R6A.UstarClean`. -/
theorem uStarStream_iff_UstarClean (c k j : Nat) :
    uStarStream (c + 3 ^ k * j) ↔ R6A.UstarClean c k j :=
  Iff.rfl

/-! ### Part 4 — the stream and the socket: the window is the level-`k + 1` stratum of the core -/

/-- The paid anchors have clean powers: `4 ^ c` is quiet for `c ∈ {0, 1, 4}`. -/
theorem quiet_pow4_anchor (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 4) : R4D.quiet (4 ^ c) := by
  rcases hc with rfl | rfl | rfl
  · exact R4D.shadow_zero
  · exact R4D.shadow_one
  · exact R4D.shadow_four

/-- A CLEAN WINDOW PUTS THE CORE IN THE STRATUM.  If the anchor is paid and rows `k + 1 .. 2 k + 1`
of `4 ^ (c + 3 ^ k * j)` carry no digit 2, then the core `j * 4 ^ c` rides `MsetList (k + 1)`. -/
theorem core_in_mset_of_window (c k j : Nat) (h : 4 ^ c < 3 ^ (k + 1))
    (hwin : ∀ i : Nat, i ≤ k → d (k + 1 + i) (4 ^ (c + 3 ^ k * j)) ≠ 2) :
    j * 4 ^ c % 3 ^ (k + 1) ∈ R11A.MsetList (k + 1) := by
  rw [R11A.mem_MsetList_iff (k + 1) (by omega) (j * 4 ^ c)]
  intro i hi
  have hne := hwin i (by omega)
  rw [spine_window_read_all c k j h i (by omega)] at hne
  have hlt := R11A.uStarMulDigit_lt (j * 4 ^ c) i
  omega

/-- A CORE IN THE STRATUM HAS A CLEAN WINDOW.  If `4 ^ c` is quiet, the anchor is paid and the core
`j * 4 ^ c` rides `MsetList (k + 1)`, then rows `0 .. 2 k + 1` of `4 ^ (c + 3 ^ k * j)` carry no
digit 2 (rows `0 .. k` are the rows of `4 ^ c`). -/
theorem window_of_core_in_mset (c k j : Nat) (hc : R4D.quiet (4 ^ c)) (h : 4 ^ c < 3 ^ (k + 1))
    (hm : j * 4 ^ c % 3 ^ (k + 1) ∈ R11A.MsetList (k + 1)) :
    ∀ p : Nat, p ≤ 2 * k + 1 → d p (4 ^ (c + 3 ^ k * j)) ≠ 2 := by
  have hc' : ∀ p, d p (4 ^ c) ≠ 2 := hc
  have hcore := (R11A.mem_MsetList_iff (k + 1) (by omega) (j * 4 ^ c)).mp hm
  intro p hp
  rcases Nat.lt_or_ge p (k + 1) with hlt | hge
  · rw [theorem_I_low c j k p (by omega)]
    exact hc' p
  · obtain ⟨i, rfl⟩ : ∃ i, p = k + 1 + i := ⟨p - (k + 1), by omega⟩
    have hik : i ≤ k := by omega
    rw [spine_window_read_all c k j h i hik]
    have hle := hcore i (by omega)
    have hlt3 := R11A.uStarMulDigit_lt (j * 4 ^ c) i
    omega

/-- THE WINDOW IS THE LEVEL-`k + 1` STRATUM OF THE CORE.  For a quiet anchor `4 ^ c` and a paid
anchor scale, rows `0 .. 2 k + 1` of `4 ^ (c + 3 ^ k * j)` are clean exactly when the core
`j * 4 ^ c` rides the socket set `MsetList (k + 1)`. -/
theorem window_clean_iff_core_in_mset (c k j : Nat) (hc : R4D.quiet (4 ^ c)) (h : 4 ^ c < 3 ^ (k + 1)) :
    (∀ p : Nat, p ≤ 2 * k + 1 → d p (4 ^ (c + 3 ^ k * j)) ≠ 2) ↔
      j * 4 ^ c % 3 ^ (k + 1) ∈ R11A.MsetList (k + 1) := by
  constructor
  · intro hwin
    exact core_in_mset_of_window c k j h (fun i hi => hwin (k + 1 + i) (by omega))
  · exact window_of_core_in_mset c k j hc h

/-- A SHADOW PUTS ITS CORE IN THE STRATUM (the lane's `R11A.shadow_core_in_strata_of_shadow`).  If
`m = c + 3 ^ k * j` is a covered anchor decomposition of a shadow `m`, the core `j * 4 ^ c` rides
`MsetList (k + 1)`. -/
theorem shadow_core_in_mset (m c k j : Nat) (hcov : R11A.CoveredAnchor m c k j) (hsh : R4D.Shadow m) :
    j * 4 ^ c % 3 ^ (k + 1) ∈ R11A.MsetList (k + 1) :=
  R11A.shadow_core_in_strata_of_shadow m c k j hcov hsh

/-- A CORE RIDING THE STRATA HAS A CLEAN WINDOW.  If `4 ^ c` is quiet, the anchor is paid and the
core `j * 4 ^ c` rides the strata at every level, then rows `0 .. 2 k + 1` of `4 ^ (c + 3 ^ k * j)`
carry no digit 2. -/
theorem window_of_in_strata (c k j : Nat) (hc : R4D.quiet (4 ^ c)) (h : 4 ^ c < 3 ^ (k + 1))
    (hs : R11A.InStrata (j * 4 ^ c)) : ∀ p : Nat, p ≤ 2 * k + 1 → d p (4 ^ (c + 3 ^ k * j)) ≠ 2 :=
  window_of_core_in_mset c k j hc h (hs (k + 1))

/-- THE STRATA RIDE OF THE CORE IS ITS CLEAN u*-STREAM (the monolith's `in_strata_iff_clean`, at a
core `j * 4 ^ c`): `j * 4 ^ c` rides the strata exactly when no digit of `j * 4 ^ c * u*` is 2. -/
theorem in_strata_core_iff_clean (c j : Nat) :
    R11A.InStrata (j * 4 ^ c) ↔ ∀ w : Nat, R11A.uStarMulDigit (j * 4 ^ c) w ≠ 2 :=
  R11A.in_strata_iff_clean (j * 4 ^ c)

/-- A RIDER HAS NO DIGIT 2 IN ITS u*-MULTIPLE. -/
theorem uStarMulDigit_of_in_strata (c j w : Nat) (hs : R11A.InStrata (j * 4 ^ c)) :
    R11A.uStarMulDigit (j * 4 ^ c) w ≠ 2 :=
  (in_strata_core_iff_clean c j).mp hs w

/-- A RIDER HAS A CLEAN WINDOW, IN CANTOR FORM.  If `j * 4 ^ c` rides the strata, the anchor is
paid and `4 ^ c` is quiet, then rows `0 .. 2 k + 1` of `4 ^ (c + 3 ^ k * j)` are Cantor digits. -/
theorem window_cantor_of_in_strata (c k j : Nat) (hc : R4D.quiet (4 ^ c)) (h : 4 ^ c < 3 ^ (k + 1))
    (hs : R11A.InStrata (j * 4 ^ c)) (p : Nat) (hp : p ≤ 2 * k + 1) : d p (4 ^ (c + 3 ^ k * j)) ≤ 1 := by
  have hne := window_of_in_strata c k j hc h hs p hp
  have hlt : d p (4 ^ (c + 3 ^ k * j)) < 3 := digit_lt p _
  omega

/-- REFUTED FORM (exact arithmetic; smallest counterexample `(c, k, j) = (0, 0, 1)`, the
exponent 1).  "Clean rows `0 .. 2 k + 2` of `4 ^ (c + 3 ^ k * j)` force the core `j * 4 ^ c` to be
Cantor-clean through digit `k + 1`" is false: rows `0 .. 2` of `4 ^ (0 + 3 ^ 0 * 1) = 11₃` are clean,
while digit 1 of the core `1 * 4 ^ 0 * u*` is 2.  The smallest counterexample at a covered anchor is
`(1, 2, 1)`, the exponent `10 = 1 + 3 ^ 2` (rows `0 .. 6` of `4 ^ 10 = 1110101 1₃` are clean, digit 3
of the core `4` is 2; `../scripts/r13a_check.py`).  The window law stops at row `2 k + 1`; above it
the power carries the corrections of the stream. -/
theorem refuted_window_extension :
    ¬ (∀ c k j : Nat, 4 ^ c < 3 ^ (k + 1) →
      (∀ p : Nat, p ≤ 2 * k + 2 → d p (4 ^ (c + 3 ^ k * j)) ≤ 1) →
      ∀ i : Nat, i ≤ k + 1 → R11A.uStarMulDigit (j * 4 ^ c) i ≤ 1) := by
  intro h
  have h1 : 4 ^ 0 < 3 ^ (0 + 1) := by decide
  have h2 : ∀ p : Nat, p ≤ 2 * 0 + 2 → d p (4 ^ (0 + 3 ^ 0 * 1)) ≤ 1 := by decide
  have h3 := h 0 0 1 h1 h2 1 (by decide)
  have h4 : R11A.uStarMulDigit (1 * 4 ^ 0) 1 = 2 := by decide
  omega

/-- THE COVERED-ANCHOR INSTANCE of the refuted level extension: at `m = 10 = 1 + 3 ^ 2` (covered
anchor `(1, 2, 1)`) rows `0 .. 6` of `4 ^ 10` are clean while digit 3 of the core `4` is 2. -/
theorem refuted_window_extension_covered :
    (∀ p : Nat, p ≤ 2 * 2 + 2 → d p (4 ^ (1 + 3 ^ 2 * 1)) ≤ 1) ∧ R11A.uStarMulDigit (1 * 4 ^ 1) 3 = 2 := by
  decide

/-! ### Part 5 — the socket's static laws -/

/-- The inverse of `u*` does not change from one level to the next below the lower modulus:
`ustarInv n` and `ustarInv (n + 1)` agree modulo `3 ^ n`. -/
theorem ustarInv_succ_congr (n : Nat) : R11A.ustarInv n % 3 ^ n = R11A.ustarInv (n + 1) % 3 ^ n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, Nat.pow_zero, Nat.mod_one, Nat.mod_one]
  · have h1 := R11A.ustarInv_spec n hn
    have h2 := R11A.ustarInv_spec (n + 1) (by omega)
    have hlt1 : 1 < 3 ^ n := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
      exact R5B.three_pow_succ_gt_one t
    have hdvd : 3 ^ n ∣ 3 ^ (n + 1) := Nat.pow_dvd_pow 3 (by omega)
    have hmod : R11A.ustar (n + 1) * R11A.ustarInv (n + 1) % 3 ^ n = 1 := by
      have h := Nat.mod_mod_of_dvd (R11A.ustar (n + 1) * R11A.ustarInv (n + 1)) hdvd
      rw [h2.2, Nat.mod_eq_of_lt hlt1] at h
      exact h.symm
    have hcoh : R11A.ustar n % 3 ^ n = R11A.ustar (n + 1) % 3 ^ n := by
      rw [R11A.ustar_eq_uStarMod n hn, R11A.ustar_eq_uStarMod (n + 1) (by omega)]
      calc R11A.uStarMod n % 3 ^ n = R11A.uStarMod n := Nat.mod_eq_of_lt (R11A.uStarMod_lt n)
        _ = R11A.uStarMod (n + 1) % 3 ^ n := (R11A.uStarMod_coherent n).symm
    have h3 : R11A.ustar n * R11A.ustarInv (n + 1) % 3 ^ n = 1 := by
      rw [Nat.mul_mod, hcoh, ← Nat.mul_mod]
      exact hmod
    exact R11A.mul_inv_unique (R11A.ustar n) (3 ^ n) (R11A.ustarInv n) (R11A.ustarInv (n + 1)) h1.2 h3

/-- THE INVERSES OF TWO CONSECUTIVE LEVELS AGREE BELOW THE LOWER MODULUS, after multiplication by
any number: `ustarInv n * c` and `ustarInv (n + 1) * c` agree modulo `3 ^ n`. -/
theorem ustarInv_succ_mul_congr (n c : Nat) :
    R11A.ustarInv n * c % 3 ^ n = R11A.ustarInv (n + 1) * c % 3 ^ n := by
  calc R11A.ustarInv n * c % 3 ^ n = (R11A.ustarInv n % 3 ^ n * (c % 3 ^ n)) % 3 ^ n := Nat.mul_mod _ _ _
    _ = (R11A.ustarInv (n + 1) % 3 ^ n * (c % 3 ^ n)) % 3 ^ n := by rw [ustarInv_succ_congr n]
    _ = R11A.ustarInv (n + 1) * c % 3 ^ n := (Nat.mul_mod _ _ _).symm

/-- Reducing a number modulo `3 ^ n` before multiplying by three does not change its residue modulo
`3 ^ (n + 1)`. -/
theorem mul_three_mod (x n : Nat) : 3 * x % 3 ^ (n + 1) = 3 * (x % 3 ^ n) % 3 ^ (n + 1) := by
  have hdm := Nat.div_add_mod x (3 ^ n)
  have hps : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
  have h3x : 3 * x = 3 * (x % 3 ^ n) + 3 ^ (n + 1) * (x / 3 ^ n) := by
    calc 3 * x = 3 * (3 ^ n * (x / 3 ^ n) + x % 3 ^ n) := by rw [hdm]
      _ = 3 * (x % 3 ^ n) + 3 ^ n * 3 * (x / 3 ^ n) := by nring
      _ = 3 * (x % 3 ^ n) + 3 ^ (n + 1) * (x / 3 ^ n) := by rw [hps]
  rw [h3x, Nat.add_mul_mod_self_left]

/-- Multiplying by three raises a congruence from `3 ^ n` to `3 ^ (n + 1)`. -/
theorem mul_three_congr (a b n : Nat) (h : a % 3 ^ n = b % 3 ^ n) :
    3 * a % 3 ^ (n + 1) = 3 * b % 3 ^ (n + 1) := by
  rw [mul_three_mod a n, mul_three_mod b n, h]

/-- Adding the same number to both sides keeps the residue (the differing summand on the left). -/
theorem add_congr_right (a a' b m : Nat) (h : a % m = a' % m) : (a + b) % m = (a' + b) % m := by
  rw [Nat.add_mod a b m, Nat.add_mod a' b m, h]

/-- Adding the same number to both sides keeps the residue (the differing summand on the right). -/
theorem add_congr_left (a b b' m : Nat) (h : b % m = b' % m) : (a + b) % m = (a + b') % m := by
  rw [Nat.add_mod a b m, Nat.add_mod a b' m, h]

/-- A member of the clean list of level `n` yields the member `3 * c` of the next level. -/
theorem cleanList_three (n c : Nat) (hc : c ∈ R7A.cleanList n) : 3 * c ∈ R7A.cleanList (n + 1) := by
  rw [R7A.cleanList_succ]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-- A member of the clean list of level `n` yields the member `3 * c + 1` of the next level. -/
theorem cleanList_three_one (n c : Nat) (hc : c ∈ R7A.cleanList n) : 3 * c + 1 ∈ R7A.cleanList (n + 1) := by
  rw [R7A.cleanList_succ]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-- A member `c'` of the clean list of level `n + 1` is `3 * c''` or `3 * c'' + 1` for a member
`c''` of the clean list of level `n` (namely `c'' = c' / 3`). -/
theorem cleanList_div_three (n c' : Nat) (hc' : c' ∈ R7A.cleanList (n + 1)) :
    ∃ c'' : Nat, c'' ∈ R7A.cleanList n ∧ (c' = 3 * c'' ∨ c' = 3 * c'' + 1) := by
  have hb := R7A.cleanList_bound (n + 1) c' hc'
  have hpow : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
  have hmem : c' / 3 ∈ R7A.cleanList n := by
    rw [R7A.cleanList_mem_iff]
    refine ⟨by omega, ?_⟩
    intro q hq
    rw [R4B.digit_shift_down]
    exact hb.2 (q + 1) (by omega)
  have hd := Nat.div_add_mod c' 3
  have hlt : c' % 3 < 3 := Nat.mod_lt _ (by decide)
  have hne : d 0 c' ≠ 2 := hb.2 0 (by omega)
  have hz : d 0 c' = c' % 3 := by
    unfold d
    rw [Nat.pow_zero, Nat.div_one]
  exact ⟨c' / 3, hmem, by omega⟩

/-- The residue of the inverse of `u*` at a level `n + 1` is 1. -/
theorem ustarInv_mod_three (n : Nat) : R11A.ustarInv (n + 1) % 3 = 1 := by
  have hs := R11A.ustarInv_spec (n + 1) (by omega)
  have hdvd : (3 : Nat) ∣ 3 ^ (n + 1) := by
    have h : (3 : Nat) ^ 1 ∣ 3 ^ (n + 1) := Nat.pow_dvd_pow 3 (by omega)
    rw [Nat.pow_one] at h
    exact h
  have h0 : R11A.ustar (n + 1) * R11A.ustarInv (n + 1) % 3 = 1 := by
    have h := Nat.mod_mod_of_dvd (R11A.ustar (n + 1) * R11A.ustarInv (n + 1)) hdvd
    rw [hs.2, Nat.mod_eq_of_lt (by decide)] at h
    exact h.symm
  rw [Nat.mul_mod, R11A.ustar_mod_three (n + 1) (by omega), Nat.one_mul, Nat.mod_mod] at h0
  exact h0

/-- THE MULTIPLE IFS (the monolith's `multiple_ifs`).  At every level the socket set splits into the
two map images `x ↦ 3 x` and `x ↦ u*⁻¹ + 3 x`: `y` lies in `MsetList (n + 1)` exactly when `y = 3 x`
or `y = (ustarInv (n + 1) + 3 x) % 3 ^ (n + 1)` for some `x ∈ MsetList n`; the first image lies in
the residue class 0 modulo 3 and the second in the residue class 1. -/
theorem multiple_ifs (n : Nat) :
    (∀ y : Nat, y ∈ R11A.MsetList (n + 1) ↔
      (∃ x : Nat, x ∈ R11A.MsetList n ∧ y = 3 * x) ∨
        (∃ x : Nat, x ∈ R11A.MsetList n ∧ y = (R11A.ustarInv (n + 1) + 3 * x) % 3 ^ (n + 1))) ∧
    (∀ x : Nat, x ∈ R11A.MsetList n → 3 * x % 3 = 0) ∧
    (∀ x : Nat, x ∈ R11A.MsetList n → (R11A.ustarInv (n + 1) + 3 * x) % 3 ^ (n + 1) % 3 = 1) := by
  have hpow : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
  -- both images of a member lie in the socket set of the next level
  have himg : ∀ x : Nat, x ∈ R11A.MsetList n →
      3 * x ∈ R11A.MsetList (n + 1) ∧
        (R11A.ustarInv (n + 1) + 3 * x) % 3 ^ (n + 1) ∈ R11A.MsetList (n + 1) := by
    intro x hx
    unfold R11A.MsetList at hx ⊢
    obtain ⟨c, hc, hxc⟩ := List.mem_map.mp hx
    have hxc' : R11A.ustarInv n * c % 3 ^ n = x := hxc
    have hxlt : x < 3 ^ n := by
      have hmod : R11A.ustarInv n * c % 3 ^ n < 3 ^ n := Nat.mod_lt _ (three_pow_pos n)
      omega
    have h3x : 3 * x < 3 ^ (n + 1) := by omega
    have hmod3 : 3 * x % 3 ^ (n + 1) = 3 * x := Nat.mod_eq_of_lt h3x
    have hcore : 3 * (R11A.ustarInv (n + 1) * c) % 3 ^ (n + 1)
        = 3 * (R11A.ustarInv n * c % 3 ^ n) % 3 ^ (n + 1) := by
      rw [← mul_three_mod (R11A.ustarInv n * c) n]
      exact mul_three_congr _ _ n (ustarInv_succ_mul_congr n c).symm
    have himg0 : 3 * x = R11A.ustarInv (n + 1) * (3 * c) % 3 ^ (n + 1) := by
      rw [← hmod3, ← hxc',
        show R11A.ustarInv (n + 1) * (3 * c) = 3 * (R11A.ustarInv (n + 1) * c) from by nring]
      exact hcore.symm
    have himg1 : (R11A.ustarInv (n + 1) + 3 * x) % 3 ^ (n + 1)
        = R11A.ustarInv (n + 1) * (3 * c + 1) % 3 ^ (n + 1) := by
      rw [show R11A.ustarInv (n + 1) * (3 * c + 1)
          = R11A.ustarInv (n + 1) + 3 * (R11A.ustarInv (n + 1) * c) from by nring]
      rw [← hxc']
      exact add_congr_left _ _ _ _ hcore.symm
    exact ⟨List.mem_map.mpr ⟨3 * c, cleanList_three n c hc, himg0.symm⟩,
      List.mem_map.mpr ⟨3 * c + 1, cleanList_three_one n c hc, himg1.symm⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      unfold R11A.MsetList at hy
      obtain ⟨c', hc', hyc'⟩ := List.mem_map.mp hy
      have hyc'' : R11A.ustarInv (n + 1) * c' % 3 ^ (n + 1) = y := hyc'
      obtain ⟨c'', hc'', hsplit⟩ := cleanList_div_three n c' hc'
      have hcore : 3 * (R11A.ustarInv (n + 1) * c'') % 3 ^ (n + 1)
          = 3 * (R11A.ustarInv n * c'') % 3 ^ (n + 1) :=
        mul_three_congr _ _ n (ustarInv_succ_mul_congr n c'').symm
      have hxlt : R11A.ustarInv n * c'' % 3 ^ n < 3 ^ n := Nat.mod_lt _ (three_pow_pos n)
      have hxmem : R11A.ustarInv n * c'' % 3 ^ n ∈ R11A.MsetList n :=
        List.mem_map.mpr ⟨c'', hc'', rfl⟩
      rcases hsplit with hs0 | hs1
      · refine Or.inl ⟨_, hxmem, ?_⟩
        rw [← hyc'', hs0,
          show R11A.ustarInv (n + 1) * (3 * c'') = 3 * (R11A.ustarInv (n + 1) * c'') from by nring]
        calc 3 * (R11A.ustarInv (n + 1) * c'') % 3 ^ (n + 1)
            = 3 * (R11A.ustarInv n * c'') % 3 ^ (n + 1) := hcore
          _ = 3 * (R11A.ustarInv n * c'' % 3 ^ n) % 3 ^ (n + 1) := mul_three_mod _ n
          _ = 3 * (R11A.ustarInv n * c'' % 3 ^ n) := Nat.mod_eq_of_lt (by omega)
      · refine Or.inr ⟨_, hxmem, ?_⟩
        rw [← hyc'', hs1,
          show R11A.ustarInv (n + 1) * (3 * c'' + 1)
            = R11A.ustarInv (n + 1) + 3 * (R11A.ustarInv (n + 1) * c'') from by nring]
        apply add_congr_left
        calc 3 * (R11A.ustarInv (n + 1) * c'') % 3 ^ (n + 1)
            = 3 * (R11A.ustarInv n * c'') % 3 ^ (n + 1) := hcore
          _ = 3 * (R11A.ustarInv n * c'' % 3 ^ n) % 3 ^ (n + 1) := mul_three_mod _ n
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact (himg x hx).1
      · exact (himg x hx).2
  · intro x _
    exact Nat.mul_mod_right 3 x
  · intro x _
    have hdvd : (3 : Nat) ∣ 3 ^ (n + 1) := by
      have h : (3 : Nat) ^ 1 ∣ 3 ^ (n + 1) := Nat.pow_dvd_pow 3 (by omega)
      rw [Nat.pow_one] at h
      exact h
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod,
      ustarInv_mod_three n]

/-- THE STRATA RIDE UNDER MULTIPLICATION BY THREE.  `3 * x` rides the strata exactly when `x` does:
digit `i + 1` of `3 * x * u*` is digit `i` of `x * u*`, and digit 0 of `3 * x * u*` is 0. -/
theorem in_strata_mul_three (x : Nat) : R11A.InStrata (3 * x) ↔ R11A.InStrata x := by
  rw [R11A.in_strata_iff_clean, R11A.in_strata_iff_clean]
  constructor
  · intro h w
    have h' := h (w + 1)
    rw [uStarMulDigit_mul_three] at h'
    exact h'
  · intro h w
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, uStarMulDigit_mul_three_zero]
      decide
    · obtain ⟨i, rfl⟩ : ∃ i, w = i + 1 := ⟨w - 1, by omega⟩
      rw [uStarMulDigit_mul_three]
      exact h i

/-- THE DESCENT LAW AND ITS CONVERSE.  If `3 ∣ j`, then `j` rides the strata exactly when `j / 3`
does. -/
theorem strata_descent_iff (j : Nat) (hj : j % 3 = 0) : R11A.InStrata j ↔ R11A.InStrata (j / 3) := by
  have hd : 3 * (j / 3) = j := by
    have h := Nat.div_add_mod j 3
    omega
  have key : R11A.InStrata j ↔ R11A.InStrata (3 * (j / 3)) := by rw [hd]
  rw [key, in_strata_mul_three (j / 3)]

/-- THE DESCENT LAW (the monolith's `strata_descent`): a strata rider divisible by 3 descends —
`j / 3` rides too. -/
theorem strata_descent (j : Nat) (h : R11A.InStrata j) (hj : j % 3 = 0) : R11A.InStrata (j / 3) :=
  (strata_descent_iff j hj).mp h

/-- THE ASCENT LAW (the converse of the monolith's `strata_descent`): if `3 ∣ j` and `j / 3` rides
the strata, so does `j`. -/
theorem strata_ascent (j : Nat) (h : R11A.InStrata (j / 3)) (hj : j % 3 = 0) : R11A.InStrata j :=
  (strata_descent_iff j hj).mpr h

/-- Digit `w` of `j · u*`, read level-locally (the monolith's `udigit`). -/
def udigit (j w : Nat) : Nat := d w (R11A.ustar (w + 1) * j)

/-- The level-local read is the u*-multiple digit. -/
theorem udigit_eq (j w : Nat) : udigit j w = R11A.uStarMulDigit j w :=
  R11A.digit_mul_ustar (w + 1) w j (by omega) (by omega)

/-- THE DECIMATION RECURSION (the monolith's `decimation_recursion`, with its coupling
`γ_w (a) = udigit a w`): with the anchor `a_w = j % 3 ^ w` and the decimated quotient
`q_w = j / 3 ^ w`, digit `w` of `j · u*` is `(q_w + γ_w (a_w)) % 3`. -/
theorem decimation_recursion (j w : Nat) :
    udigit j w = (j / 3 ^ w + udigit (j % 3 ^ w) w) % 3 := by
  rw [udigit_eq, udigit_eq]
  unfold R11A.uStarMulDigit
  have hdm := Nat.div_add_mod j (3 ^ w)
  have hsplit : j * e w = j % 3 ^ w * e w + 3 ^ w * (j / 3 ^ w * e w) := by
    calc j * e w = (3 ^ w * (j / 3 ^ w) + j % 3 ^ w) * e w := by rw [hdm]
      _ = j % 3 ^ w * e w + 3 ^ w * (j / 3 ^ w * e w) := by nring
  have hdiv : j * e w / 3 ^ w = j % 3 ^ w * e w / 3 ^ w + j / 3 ^ w * e w := by
    rw [hsplit]
    exact Nat.add_mul_div_left _ _ (three_pow_pos w)
  unfold d
  rw [hdiv]
  rw [Nat.add_mod (j % 3 ^ w * e w / 3 ^ w) (j / 3 ^ w * e w) 3, Nat.mul_mod (j / 3 ^ w) (e w) 3,
    e_mod_three w, Nat.mul_one, Nat.mod_mod]
  rw [Nat.add_mod (j / 3 ^ w) (j % 3 ^ w * e w / 3 ^ w % 3) 3, Nat.mod_mod]
  omega

/-! ### Part 6 — receipts -/

/-- The streams of the paid exponents are clean (`4 ^ 0 = 1`, `4 ^ 1 = 11₃`, `4 ^ 4 = 100111₃`). -/
theorem stream_receipts_paid : uStarStream 0 ∧ uStarStream 1 ∧ uStarStream 4 :=
  ⟨(shadow_iff_ustar_stream_clean 0).mp R4D.shadow_zero,
    (shadow_iff_ustar_stream_clean 1).mp R4D.shadow_one,
    (shadow_iff_ustar_stream_clean 4).mp R4D.shadow_four⟩

/-- THE STREAM DIGITS OF THE PAID EXPONENTS 1 AND 4, as lists (`4 ^ 1 = 11₃`,
`4 ^ 4 = 100111₃`; the stream of 0 is the single digit 1). -/
theorem stream_digits_paid :
    (List.range 3).map (fun p => d p (4 ^ 1)) = [1, 1, 0] ∧
      (List.range 8).map (fun p => d p (4 ^ 4)) = [1, 1, 1, 0, 0, 1, 0, 0] := by
  decide

/-- THE STREAM OF THE SEAM EXPONENT 13 (covered anchor `(1, 1, 4)`): rows 0 .. 9 are Cantor digits
and row 10 carries the digit 2 (`4 ^ 13 = 1111001111 2 0 …₃`). -/
theorem stream_thirteen : (∀ p, p < 10 → d p (4 ^ 13) ≤ 1) ∧ d 10 (4 ^ 13) = 2 := by decide

/-- The stream of 13 is not clean: 13 is not a shadow. -/
theorem not_stream_thirteen : ¬ uStarStream 13 := by
  intro hs
  have h10 := hs 10
  have h2 := stream_thirteen.2
  omega

/-- The rows 0 .. 11 of `4 ^ 13`, as a list. -/
theorem stream_thirteen_digits :
    (List.range 12).map (fun p => d p (4 ^ 13)) = [1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 2, 0] := by
  decide

/-- The window of 13 at its covered anchor `(1, 1, 4)`: rows 2 and 3 are the digits 0 and 1 of the
core `4 * 4 = 16`, and the read breaks at row `2 k + 2 = 4`. -/
theorem stream_thirteen_window :
    d 2 (4 ^ 13) = R11A.uStarMulDigit 16 0 ∧ d 3 (4 ^ 13) = R11A.uStarMulDigit 16 1 ∧
      d 4 (4 ^ 13) ≠ R11A.uStarMulDigit 16 2 := by decide

/-- HEAD CONTACT for the exponents below 13: row 1 of `4 ^ m` is digit 0 of the u*-multiple
`m * u*` (the lane's `R11A.head_contact` holds for every `m`). -/
theorem head_contact_receipts : ∀ m, m < 13 → d 1 (4 ^ m) = R11A.uStarMulDigit m 0 := by decide

end R13A

/-! ### Audit: axioms of the theorems of this file -/

#print axioms R13A.digit_zero_mul_three
#print axioms R13A.digit_succ_mul_three
#print axioms R13A.digit_shift_pow
#print axioms R13A.digit_lt_pow
#print axioms R13A.uStarMulDigit_mul_three
#print axioms R13A.uStarMulDigit_mul_three_zero
#print axioms R13A.uStarMulDigit_mul_pow
#print axioms R13A.uStarMulDigit_lt_pow
#print axioms R13A.spine_window_read_all
#print axioms R13A.spine_window_read
#print axioms R13A.refuted_window_without_roof
#print axioms R13A.spine_break_row_of_split
#print axioms R13A.spine_break_law_of_split
#print axioms R13A.spine_break_row
#print axioms R13A.spine_break_law
#print axioms R13A.refuted_break_without_floor
#print axioms R13A.spine_break_trap
#print axioms R13A.shadow_iff_ustar_stream_clean
#print axioms R13A.shadow_iff_ustar_stream_clean_five
#print axioms R13A.uStarStream_iff_UstarClean
#print axioms R13A.quiet_pow4_anchor
#print axioms R13A.core_in_mset_of_window
#print axioms R13A.window_of_core_in_mset
#print axioms R13A.window_clean_iff_core_in_mset
#print axioms R13A.shadow_core_in_mset
#print axioms R13A.window_of_in_strata
#print axioms R13A.in_strata_core_iff_clean
#print axioms R13A.uStarMulDigit_of_in_strata
#print axioms R13A.window_cantor_of_in_strata
#print axioms R13A.refuted_window_extension
#print axioms R13A.refuted_window_extension_covered
#print axioms R13A.ustarInv_succ_congr
#print axioms R13A.ustarInv_succ_mul_congr
#print axioms R13A.mul_three_mod
#print axioms R13A.mul_three_congr
#print axioms R13A.add_congr_right
#print axioms R13A.add_congr_left
#print axioms R13A.cleanList_three
#print axioms R13A.cleanList_three_one
#print axioms R13A.cleanList_div_three
#print axioms R13A.ustarInv_mod_three
#print axioms R13A.multiple_ifs
#print axioms R13A.in_strata_mul_three
#print axioms R13A.strata_descent_iff
#print axioms R13A.strata_descent
#print axioms R13A.strata_ascent
#print axioms R13A.udigit_eq
#print axioms R13A.decimation_recursion
#print axioms R13A.stream_receipts_paid
#print axioms R13A.stream_digits_paid
#print axioms R13A.stream_thirteen
#print axioms R13A.not_stream_thirteen
#print axioms R13A.stream_thirteen_digits
#print axioms R13A.stream_thirteen_window
#print axioms R13A.head_contact_receipts
