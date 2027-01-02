-- Operation 114, seat N01D (round R1, session 3): THE ZONE LAW OF THE SECOND TREE — SHEET ZERO `4 · Z`.
-- Repository mathematics only (GST framework): the repunit state `Z_m` of BX1RepunitReductionLaw
-- (`op114_bx1_Z`, `op114_bx1_rows_one`, `op114_bx1_has_two_one_iff`, `op114_bx1_has_two_of_digit`,
-- `op114_bx1_dvd_sub_iff_mod`), the unit
-- `E_j = Z_(3^j) / 3^j` and the digit shift of B2SpineLaw (`op114_b2_E`, `op114_b2_E_mod_three`,
-- `op114_b2_E_stable`, `op114_b2_E_residue_two`, `op114_b2_E_zero`, `op114_b2_digit_shift`), the chart sum
-- `T(u, j, k, E)` and the zone law of B4ZoneLaw (`op114_b4_T`, `op114_b4_sum_one`, `op114_b4_choose_one`,
-- `op114_b4_T_two`, `op114_b4_Z_eq_T`, `op114_b4_row_law`, `op114_b4_choose_two_mod_three`), the coefficient
-- `op114_a2_choose` of A2BinomialLaw, the digit-of-sum law `sz2_digit_add_pow` of SZ2QuietPassLaw and the digit
-- congruence `my49_digit3_congr` of MY49QuietTilingLaw.
-- B4ZoneLaw proves the zone law for the chart `Z_(u·3^j)` of the FIRST tree (statement (A)).  This file is its
-- mirror on the sheet `4 · Z_(u·3^j)`, the chart of the SECOND tree — the sheet-zero piece (B)
-- `op114_bx1_B : ∀ m, 2 ≤ m → hasTernaryTwo (4 * Z m) = true` of the target reads rows `≥ 2` of the powers
-- `4 ^ (3m+1)` as the rows of `4 · Z_m` (BX1 `op114_bx1_rows_one`).
-- Every theorem is preceded by a `-- LABEL: NEW (...)` line naming what it combines.
-- Tactics: exact, apply, refine, obtain/rcases, intro, rw, unfold, show, calc, ring and omega (permitted
-- tactics, inside proofs only), decide on closed numerals (the residues `E_1 % 27`, `E_3 % 243`, `E_3 % 729`;
-- the kernel computes `E_3 = Z_27 / 27` from the recursion of `Z`, no exponent above 81 is written).  No
-- Mathlib lemma is named.  No sorry / admit / axiom / native_decide / set_option.
-- CONTENTS:
--   §1 THE ZONE LAW OF THE SECOND TREE: `4 · Z_(u·3^j) = 4 · T(u, j, u, E_j)` (exact); for every order k the
--      row law `4 · Z_(u·3^j) ≡ 4 · T(u, j, k, E_j) (mod 3^((k+1)·(j+2) − 2))`, the zone rows
--      `digit3 (4 · Z_(u·3^j)) r = digit3 (4 · T(u, j, k, E_j)) r` for `r < (k+1)·(j+2) − 2`, and the same
--      rows on the power `4 ^ (3·(u·3^j)+1)` (rows `r + 2`)
--   §2 THE SPINE OF THE SECOND TREE: rows `< j` of `4 · Z_(u·3^j)` are zero (the zone of order zero) and
--      rows `j .. 2j+1` are the trits `0 .. j+1` of `4 · u · E_j` (the zone of order one);
--      THE DEATH-ROW THEOREM of the spine and its target instances
--   §3 THE FIRST NONLINEAR ROW OF THE SECOND TREE: `digit3 (4 · Z_(u·3^j)) (2j+2) =
--      (digit3 (4 · u · E_j) (j+2) + C(u,2)) % 3` — the quadratic term `4 · C(u,2) · E_j^2` enters at this row
--      and its correction is `C(u,2)` (the factor 4 of the sheet and the square of the unit are 1 modulo 3):
--      the first nonlinear row has the SAME correction in both trees; the linear continuation for
--      `u ≡ 0, 1 (mod 3)`, the death-row theorem at row `2j+2`, and the target instances
--   §4 THE SOCKET ROWS OF THE UNIT FAMILIES 4, 7, 12, 13 IN THE SECOND TREE: the socket words
--      `28 · E_j ≡ 7 (mod 9)`, `52 · E_j ≡ 22 (mod 27)`, `16 · E_j ≡ 175 (mod 243)`, `48 · E_j ≡ 525 (mod 729)`
--      are proved from the residue laws of `E` (kernel numerals `E_1 % 27 = 16`, `E_3 % 243 = 178`), and give
--      the death rows `j+1` (u = 7, every j), `j+2` (u = 13, j ≥ 1), `j+4` (u = 4, j ≥ 3), `j+5` (u = 12, j ≥ 4)
--      and the first nonlinear row `2j+2 = 8` (u = 12, j = 3); the target instances on all four families
-- CALCULATION (scripts/swarm/calc/N01DBTreeZoneLaw.py, python3 -I, u < 40, j < 7, k ≤ u + 2):
--   the exact zone law, the row law, the zone rows, the power zone rows, the spine, the first nonlinear row,
--   the linear continuation and the death-row theorems: 0 mismatches.  Death rows of `4 · Z_(u·3^j)`
--   (first row with a trit 2; `none` = no such row below `3j + 8`):
--     j  | u = 4 | u = 7 | u = 12 | u = 13 | 2j+2
--     0  | none  |   1    |    4    |   7    |  2
--     1  |   4    |   2    |    7    |   3    |  4
--     2  |   7    |   3    |    7    |   4    |  6
--     3  |   7    |   4    |    8    |   5    |  8
--     4  |   8    |   5    |    9    |   6    | 10
--     5  |   9    |   6    |   10    |   7    | 12
--     6  |   10   |   7    |   11    |   8    | 14
--     7  |   11   |   8    |   12    |   9    | 16
--   residues: `E_j % 9 = 7` (all j), `E_j % 27 = 16` (j ≥ 1), `E_j % 243 = 178` (j ≥ 3);
--   `28 · E_j % 9 = 7`, `52 · E_j % 27 = 22` (j ≥ 1), `16 · E_j % 243 = 175` (j ≥ 3), `48 · E_j % 729 = 525`
--   (j ≥ 3); `C(u,2) % 3 = 0` for u = 4, 7, 12, 13.  At `j = 2` the families u = 4 and u = 12 die at row
--   `2j+3 = 7`, one row above the first nonlinear row: these two rows are outside the socket of this file.
-- DUPLICATE CHECK (branch head 08f8d5d8; `bash $S/dupcheck.sh "<regex>"`):
--   "4 \* op114_bx1_Z|4 \* Z|four_Z|op114_c3_four"  ->  C3 `op114_c3_four_Z_three_one`, `op114_c3_dead_B`,
--       `op114_c3_four_Z_dvd`, `op114_c3_transfer_three_B`, `op114_c3_stable_B`, `op114_c3_first_row_B`,
--       `op114_c3_exact_three_B`, `op114_c3_kill_three_B`, `op114_c3_lift_B`; R8 `op114_r8_four_Z_low`,
--       `op114_r8_four_Z_prefix`; C4 `op114_c4_path_quiet_B`; BX1 `op114_bx1_display_one`, `op114_bx1_Y_eq`,
--       `op114_bx1_rows_one`, `op114_bx1_B_count`, `op114_bx1_quiet_four_periodic`, `op114_bx1_two_sided`.
--   "digit3 \(4 \* op114_bx1_Z|digit3 \(4 \* op114_b2_E"  ->  C3 `op114_c3_dead_B` only.
--   "op114_b4_"  ->  B4ZoneLaw only (the first tree); no file combines B4 with the sheet.
--   "4 \* op114_bx1_Z|4 \* Z|four_Z|op114_b2_E|op114_b4_T|socket|digit3 \(4 \*" against the law files
--       N2SurviveCellLaw … N6ExoticSpaceLaw (`op114_n2_` … `op114_n6_`)  ->  no hit (their "sheets" are the
--       sheets of the Ω world `gstNavigationConstant s (1 + 3^k m)`, not the repunit chart).
--   Nearest existing statements: C3 `op114_c3_stable_B (m s r) (hm : 3^s ∣ m) (hr : r ≤ 2s+2) :
--     sz2QuietBelow (4 · Z_(3m)) (r+1) ↔ sz2QuietBelow (4 · Z_m) r` and C3 `op114_c3_first_row_B (m s) :
--     digit3 (4 · Z_m · P_m) (2s+2) = (digit3 (4 · Z_m) (2s+2) + 1) % 3` — the single step `m ↦ 3m` of the
--     second tree (one chart step, the perturbed state); R8 `op114_r8_four_Z_low (k m) :
--     (4 · Z_(1 + 3^k m)) % 3^k = 28 % 3^k` — the forced prefix of the general index; B4 `op114_b4_row_law`,
--     `op114_b4_zone_rows`, `op114_b4_row_two_j_two` — the zone law of the FIRST tree only.
--   Why new: every theorem here is about the sheet `4 · Z_(u·3^j)` at EVERY unit u, EVERY chart j, EVERY
--   order k and every row of the zone (the general zone law of the second tree), not the step `m ↦ 3m` or the
--   prefix `1 + 3^k m`; the spine rows, the first nonlinear row, the socket words and the four families of the
--   second tree are stated nowhere on the branch.
-- NOT IN THIS FILE: the trits of `E_j` above `j+1` for a general unit (the socket), the zones above order two
-- for the surviving families, the rows `2j+3` of the families u = 4 and u = 12 at `j = 2`, the general index.
-- THE TARGET (every `4^K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE: the zone law gives every row of
-- `4 · Z_(u·3^j)` from the trits of the partial chart sums; which trits of `4 · u · E_j` are 2 is the socket.
import ErdosTernary2
import MY49QuietTilingLaw
import BX1RepunitReductionLaw
import A2BinomialLaw
import B2SpineLaw
import B4ZoneLaw
import SZ2QuietPassLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 1. The zone law of the second tree: the row law of the sheet at every row -/

/-- THE ZONE LAW OF THE SECOND TREE (exact form): the sheet of the state is the sheet of the chart sum at
full order, `4 · Z_(u·3^j) = 4 · T(u, j, u, E_j)`.
LABEL: NEW (B4 `op114_b4_Z_eq_T` on the sheet `4 · Z`; the entry point of the second tree). -/
-- LABEL: NEW (op114_b4_Z_eq_T on the sheet 4 · Z)
theorem op114_n01d_four_Z_eq_T (u j : Nat) :
    4 * op114_bx1_Z (u * 3 ^ j) = 4 * op114_b4_T u j u (op114_b2_E j) := by
  rw [op114_b4_Z_eq_T u j]

/-- THE ROW LAW OF THE SECOND TREE AT EVERY ORDER k: for every k,
`4 · Z_(u·3^j) ≡ 4 · T(u, j, k, E_j) (mod 3^((k+1)·(j+2) − 2))`; the term of order i enters at row `(j+2)·i − 2`.
LABEL: NEW (B4 `op114_b4_row_law` × `Nat.mul_mod` on both sides). -/
-- LABEL: NEW (op114_b4_row_law + Nat.mul_mod)
theorem op114_n01d_four_row_law (u j k : Nat) :
    (4 * op114_bx1_Z (u * 3 ^ j)) % 3 ^ ((k + 1) * (j + 2) - 2) =
      (4 * op114_b4_T u j k (op114_b2_E j)) % 3 ^ ((k + 1) * (j + 2) - 2) := by
  rw [Nat.mul_mod 4 (op114_bx1_Z (u * 3 ^ j)) (3 ^ ((k + 1) * (j + 2) - 2)),
    Nat.mul_mod 4 (op114_b4_T u j k (op114_b2_E j)) (3 ^ ((k + 1) * (j + 2) - 2)),
    op114_b4_row_law u j k]

/-- THE ZONE ROWS OF THE SECOND TREE: for `r < (k+1)·(j+2) − 2`, row `r` of `4 · Z_(u·3^j)` is row `r` of the
sheet of the partial chart sum `4 · T(u, j, k, E_j)`.
LABEL: NEW (op114_n01d_four_row_law + MY49 `my49_digit3_congr`). -/
-- LABEL: NEW (op114_n01d_four_row_law + MY49 my49_digit3_congr)
theorem op114_n01d_four_zone_rows (u j k r : Nat) (h : r < (k + 1) * (j + 2) - 2) :
    digit3 (4 * op114_bx1_Z (u * 3 ^ j)) r = digit3 (4 * op114_b4_T u j k (op114_b2_E j)) r :=
  my49_digit3_congr _ _ ((k + 1) * (j + 2) - 2) r (op114_n01d_four_row_law u j k) h

/-- THE ZONE LAW ON THE POWER: rows `r + 2` of `4 ^ (3·(u·3^j)+1)` are the rows `r` of the sheet of the
partial chart sum (`r < (k+1)·(j+2) − 2`) — the statement (B) on the chart, row by row.
LABEL: NEW (op114_n01d_four_zone_rows × BX1 `op114_bx1_rows_one`). -/
-- LABEL: NEW (op114_n01d_four_zone_rows + BX1 op114_bx1_rows_one)
theorem op114_n01d_power_zone_rows (u j k r : Nat) (h : r < (k + 1) * (j + 2) - 2) :
    digit3 (4 ^ (3 * (u * 3 ^ j) + 1)) (r + 2) = digit3 (4 * op114_b4_T u j k (op114_b2_E j)) r := by
  rw [(op114_bx1_rows_one (u * 3 ^ j)).2.2 r]
  exact op114_n01d_four_zone_rows u j k r h

/-! ## 2. The spine of the second tree -/

/-- The chart sum of order one on the sheet: `4 · T(u, j, 1, E) = 3^j · (4 · u · E)`.
LABEL: NEW (B4 `op114_b4_sum_one` + `op114_b4_choose_one`). -/
-- LABEL: NEW (op114_b4_sum_one + op114_b4_choose_one)
theorem op114_n01d_four_T_one (u j E : Nat) :
    4 * op114_b4_T u j 1 E = 3 ^ j * (4 * u * E) := by
  unfold op114_b4_T
  rw [op114_b4_sum_one]
  unfold op114_b4_term
  rw [op114_b4_choose_one]
  have e1 : (j + 2) * 1 - 2 = j := by omega
  have p1 : E ^ 1 = E := Nat.pow_one E
  rw [e1, p1]
  ring

/-- Rows `0 .. j-1` of `4 · Z_(u·3^j)` are zero — the zone of order zero (`T(u, j, 0, E) = 0`, rows `< j`).
LABEL: NEW (op114_n01d_four_zone_rows at order k = 0). -/
-- LABEL: NEW (op114_n01d_four_zone_rows at order k = 0)
theorem op114_n01d_rows_zero (u j q : Nat) (h : q < j) :
    digit3 (4 * op114_bx1_Z (u * 3 ^ j)) q = 0 := by
  have hrow := op114_n01d_four_zone_rows u j 0 q (by omega)
  have h0 : op114_b4_T u j 0 (op114_b2_E j) = 0 := rfl
  have hz : digit3 (0 : Nat) q = 0 := by
    unfold digit3
    rw [Nat.zero_div, Nat.zero_mod]
  rw [hrow, h0, Nat.mul_zero]
  exact hz

/-- THE SPINE OF THE SECOND TREE: for `q < j + 2`, row `j + q` of `4 · Z_(u·3^j)` is trit `q` of `4 · u · E_j`
(rows `j .. 2j+1` of the sheet are the trits `0 .. j+1` of the quadruple of the unit multiple).
LABEL: NEW (op114_n01d_four_zone_rows at order k = 1 + op114_n01d_four_T_one + B2 `op114_b2_digit_shift`). -/
-- LABEL: NEW (op114_n01d_four_zone_rows at order k = 1 + op114_n01d_four_T_one + op114_b2_digit_shift)
theorem op114_n01d_spine_rows (u j q : Nat) (h : q < j + 2) :
    digit3 (4 * op114_bx1_Z (u * 3 ^ j)) (j + q) = digit3 (4 * u * op114_b2_E j) q := by
  have hrow := op114_n01d_four_zone_rows u j 1 (j + q) (by omega)
  rw [hrow, op114_n01d_four_T_one u j (op114_b2_E j), op114_b2_digit_shift j q (4 * u * op114_b2_E j)]

/-- THE DEATH-ROW THEOREM OF THE SPINE OF THE SECOND TREE: if the trits `0 .. D-1` of `4 · u · E_j` are not 2
and trit `D` is 2 with `D < j + 2`, then `4 · Z_(u·3^j)` has no digit 2 below row `j + D` (it is quiet below
row `j + D`, `sz2QuietBelow` by definition) and has digit 2 AT row `j + D`.
LABEL: NEW (op114_n01d_rows_zero + op114_n01d_spine_rows; the second-tree form of B2 `op114_b2_death_row`). -/
-- LABEL: NEW (op114_n01d_rows_zero + op114_n01d_spine_rows)
theorem op114_n01d_death_row (u j D : Nat) (hD : D < j + 2)
    (hq : ∀ q < D, digit3 (4 * u * op114_b2_E j) q ≠ 2)
    (h2 : digit3 (4 * u * op114_b2_E j) D = 2) :
    (∀ q < j + D, digit3 (4 * op114_bx1_Z (u * 3 ^ j)) q ≠ 2) ∧
      digit3 (4 * op114_bx1_Z (u * 3 ^ j)) (j + D) = 2 := by
  refine ⟨fun q hq' => ?_, ?_⟩
  · rcases Nat.lt_or_ge q j with hj | hj
    · rw [op114_n01d_rows_zero u j q hj]
      decide
    · obtain ⟨q', rfl⟩ : ∃ q', q = j + q' := ⟨q - j, by omega⟩
      rw [op114_n01d_spine_rows u j q' (by omega)]
      exact hq q' (by omega)
  · rw [op114_n01d_spine_rows u j D hD]
    exact h2

/-- The death row of the spine gives a digit 2 of the sheet, hence `hasTernaryTwo`.
LABEL: NEW (op114_n01d_death_row + BX1 `op114_bx1_has_two_of_digit`). -/
-- LABEL: NEW (op114_n01d_death_row + BX1 op114_bx1_has_two_of_digit)
theorem op114_n01d_has_two_of_death_row (u j D : Nat) (hD : D < j + 2)
    (hq : ∀ q < D, digit3 (4 * u * op114_b2_E j) q ≠ 2)
    (h2 : digit3 (4 * u * op114_b2_E j) D = 2) :
    hasTernaryTwo (4 * op114_bx1_Z (u * 3 ^ j)) = true :=
  op114_bx1_has_two_of_digit _ (j + D) (op114_n01d_death_row u j D hD hq h2).2

/-- THE TARGET INSTANCE AT THE SOCKET OF THE SECOND TREE: if the unit `u` dies in the socket of its chart at
trit `D < j + 2`, then `4 ^ (3 · (u · 3^j) + 1)` has a ternary digit 2.
LABEL: NEW (op114_n01d_has_two_of_death_row + BX1 `op114_bx1_has_two_one_iff`). -/
-- LABEL: NEW (op114_n01d_has_two_of_death_row + BX1 op114_bx1_has_two_one_iff)
theorem op114_n01d_target_of_death_row (u j D : Nat) (hD : D < j + 2)
    (hq : ∀ q < D, digit3 (4 * u * op114_b2_E j) q ≠ 2)
    (h2 : digit3 (4 * u * op114_b2_E j) D = 2) :
    hasTernaryTwo (4 ^ (3 * (u * 3 ^ j) + 1)) = true :=
  (op114_bx1_has_two_one_iff (u * 3 ^ j)).2 (op114_n01d_has_two_of_death_row u j D hD hq h2)

/-! ## 3. The first nonlinear row `2j+2` of the second tree -/

/-- The chart sum of order two on the sheet:
`4 · T(u, j, 2, E) = 3^j · (4 · u · E) + (4 · C(u,2) · E^2) · 3^(2j+2)` — the quadratic term enters at row `2j+2`.
LABEL: NEW (B4 `op114_b4_T_two`). -/
-- LABEL: NEW (op114_b4_T_two)
theorem op114_n01d_four_T_two (u j E : Nat) :
    4 * op114_b4_T u j 2 E = 3 ^ j * (4 * u * E) + 4 * op114_a2_choose u 2 * E ^ 2 * 3 ^ (2 * j + 2) := by
  rw [op114_b4_T_two]
  ring

/-- THE FIRST NONLINEAR ROW OF THE SECOND TREE: row `2j+2` of `4 · Z_(u·3^j)` is
`(trit (j+2) of 4 · u · E_j) + C(u,2)` modulo 3.  The quadratic term of the sheet is `4 · C(u,2) · E_j^2` and its
correction is `C(u,2)`: `4 ≡ 1` and `E_j^2 ≡ 1 (mod 3)`.  The first nonlinear row has the same correction in
both trees (B4 `op114_b4_row_two_j_two`).
LABEL: NEW (op114_n01d_four_zone_rows at order k = 2 + op114_n01d_four_T_two + SZ2 `sz2_digit_add_pow` +
B2 `op114_b2_digit_shift` + B2 `op114_b2_E_mod_three`). -/
-- LABEL: NEW (op114_n01d_four_zone_rows at order k = 2 + op114_n01d_four_T_two + sz2_digit_add_pow + op114_b2_digit_shift + op114_b2_E_mod_three)
theorem op114_n01d_row_two_j_two (u j : Nat) :
    digit3 (4 * op114_bx1_Z (u * 3 ^ j)) (2 * j + 2) =
      (digit3 (4 * u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 := by
  have hrow := op114_n01d_four_zone_rows u j 2 (2 * j + 2) (by omega)
  rw [hrow, op114_n01d_four_T_two u j (op114_b2_E j),
    show 2 * j + 2 = j + (j + 2) by omega, sz2_digit_add_pow, op114_b2_digit_shift]
  have hE : op114_b2_E j % 3 = 1 := op114_b2_E_mod_three j
  have hE2 : op114_b2_E j ^ 2 % 3 = 1 := by
    rw [Nat.pow_two, Nat.mul_mod, hE]
  have hC : 4 * op114_a2_choose u 2 * op114_b2_E j ^ 2 % 3 = op114_a2_choose u 2 % 3 := by
    have h4 : (4 : Nat) % 3 = 1 := by decide
    rw [Nat.mul_mod (4 * op114_a2_choose u 2) (op114_b2_E j ^ 2) 3, hE2, Nat.mul_one,
      Nat.mul_mod 4 (op114_a2_choose u 2) 3, h4, Nat.one_mul, Nat.mod_mod, Nat.mod_mod]
  rw [Nat.add_mod (digit3 (4 * u * op114_b2_E j) (j + 2)) (4 * op114_a2_choose u 2 * op114_b2_E j ^ 2) 3,
    hC, ← Nat.add_mod]

/-- THE LINEAR CONTINUATION AT ROW `2j+2` OF THE SECOND TREE: for `u ≡ 0, 1 (mod 3)` the quadratic term is
invisible and row `2j+2` of `4 · Z_(u·3^j)` is the next trit `j+2` of `4 · u · E_j` — the socket of the
second tree continues one row past the spine for two of the three residue classes of `u`.
LABEL: NEW (op114_n01d_row_two_j_two + B4 `op114_b4_choose_two_mod_three`). -/
-- LABEL: NEW (op114_n01d_row_two_j_two + op114_b4_choose_two_mod_three)
theorem op114_n01d_row_two_j_two_linear (u j : Nat) (h : u % 3 = 0 ∨ u % 3 = 1) :
    digit3 (4 * op114_bx1_Z (u * 3 ^ j)) (2 * j + 2) = digit3 (4 * u * op114_b2_E j) (j + 2) := by
  rw [op114_n01d_row_two_j_two u j, Nat.add_mod, op114_b4_choose_two_mod_three u h, Nat.add_zero]
  unfold digit3
  rw [Nat.mod_mod, Nat.mod_mod]

/-- THE DEATH-ROW THEOREM AT THE FIRST NONLINEAR ROW OF THE SECOND TREE: if the trits `0 .. j+1` of `4 · u · E_j`
are not 2 and `(trit (j+2) + C(u,2)) % 3 = 2`, then `4 · Z_(u·3^j)` has no digit 2 below row `2j+2` and has
digit 2 AT row `2j+2`.
LABEL: NEW (op114_n01d_rows_zero + op114_n01d_spine_rows + op114_n01d_row_two_j_two). -/
-- LABEL: NEW (op114_n01d_rows_zero + op114_n01d_spine_rows + op114_n01d_row_two_j_two)
theorem op114_n01d_death_row_two_j_two (u j : Nat)
    (hq : ∀ q < j + 2, digit3 (4 * u * op114_b2_E j) q ≠ 2)
    (h2 : (digit3 (4 * u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 = 2) :
    (∀ q < 2 * j + 2, digit3 (4 * op114_bx1_Z (u * 3 ^ j)) q ≠ 2) ∧
      digit3 (4 * op114_bx1_Z (u * 3 ^ j)) (2 * j + 2) = 2 := by
  refine ⟨fun q hq' => ?_, ?_⟩
  · rcases Nat.lt_or_ge q j with hj | hj
    · rw [op114_n01d_rows_zero u j q hj]
      decide
    · obtain ⟨q', rfl⟩ : ∃ q', q = j + q' := ⟨q - j, by omega⟩
      rw [op114_n01d_spine_rows u j q' (by omega)]
      exact hq q' (by omega)
  · rw [op114_n01d_row_two_j_two u j]
    exact h2

/-- The death row at `2j+2` gives a digit 2 of the sheet, hence `hasTernaryTwo`.
LABEL: NEW (op114_n01d_death_row_two_j_two + BX1 `op114_bx1_has_two_of_digit`). -/
-- LABEL: NEW (op114_n01d_death_row_two_j_two + BX1 op114_bx1_has_two_of_digit)
theorem op114_n01d_has_two_of_row_two_j_two (u j : Nat)
    (hq : ∀ q < j + 2, digit3 (4 * u * op114_b2_E j) q ≠ 2)
    (h2 : (digit3 (4 * u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 = 2) :
    hasTernaryTwo (4 * op114_bx1_Z (u * 3 ^ j)) = true :=
  op114_bx1_has_two_of_digit _ (2 * j + 2) (op114_n01d_death_row_two_j_two u j hq h2).2

/-- THE TARGET INSTANCE AT THE FIRST NONLINEAR ROW OF THE SECOND TREE: `4 ^ (3 · (u · 3^j) + 1)` has a ternary
digit 2 whenever the unit `u` dies at row `2j+2` of its chart in the second tree.
LABEL: NEW (op114_n01d_has_two_of_row_two_j_two + BX1 `op114_bx1_has_two_one_iff`). -/
-- LABEL: NEW (op114_n01d_has_two_of_row_two_j_two + BX1 op114_bx1_has_two_one_iff)
theorem op114_n01d_target_of_row_two_j_two (u j : Nat)
    (hq : ∀ q < j + 2, digit3 (4 * u * op114_b2_E j) q ≠ 2)
    (h2 : (digit3 (4 * u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 = 2) :
    hasTernaryTwo (4 ^ (3 * (u * 3 ^ j) + 1)) = true :=
  (op114_bx1_has_two_one_iff (u * 3 ^ j)).2 (op114_n01d_has_two_of_row_two_j_two u j hq h2)

/-! ## 4. The socket rows of the unit families 4, 7, 12, 13 in the second tree -/

/-- `E_j ≡ 7 (mod 9)` for every `j`: the residue law of B2 for `j ≥ 1` and the numeral `E_0 = 7` at `j = 0`.
LABEL: NEW (bridge: B2 `op114_b2_E_residue_two` extended to `j = 0` by B2 `op114_b2_E_zero`). -/
-- LABEL: NEW (bridge: op114_b2_E_residue_two extended to j = 0 by op114_b2_E_zero)
theorem op114_n01d_E_residue_nine (j : Nat) : op114_b2_E j % 9 = 7 := by
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · have h7 : op114_b2_E 0 % 9 = (7 : Nat) % 9 := by rw [op114_b2_E_zero]
    rw [h0]
    exact h7.trans (Nat.mod_eq_of_lt (by decide))
  · exact op114_b2_E_residue_two j h0

/-- `E_j ≡ 16 (mod 27)` for `j ≥ 1`: the stability of `E` at level 1 and the kernel numeral `E_1 % 27 = 16`.
LABEL: NEW (B2 `op114_b2_E_stable` at level 1 + kernel numerals). -/
-- LABEL: NEW (op114_b2_E_stable at level 1 + kernel numerals)
theorem op114_n01d_E_stable_one (j : Nat) (h : 1 ≤ j) : op114_b2_E j % 27 = 16 := by
  have hs := op114_b2_E_stable 1 j h
  rw [show (3 : Nat) ^ (1 + 2) = 27 from by decide] at hs
  rw [hs]
  decide

/-- `E_j ≡ 178 (mod 243)` for `j ≥ 3`: the stability of `E` at level 3 and the kernel numeral `E_3 % 243 = 178`.
LABEL: NEW (B2 `op114_b2_E_stable` at level 3 + kernel numerals). -/
-- LABEL: NEW (op114_b2_E_stable at level 3 + kernel numerals)
theorem op114_n01d_E_stable_three (j : Nat) (h : 3 ≤ j) : op114_b2_E j % 243 = 178 := by
  have hs := op114_b2_E_stable 3 j h
  rw [show (3 : Nat) ^ (3 + 2) = 243 from by decide] at hs
  rw [hs]
  decide

/-- Socket words: if `x ≡ W (mod 3^n)`, `D ≤ n` and the trits `0 .. D-1` of the word `W` are not 2, then the
rows `0 .. D-1` of `x` are not 2.
LABEL: NEW (MY49 `my49_digit3_congr`). -/
-- LABEL: NEW (MY49 my49_digit3_congr)
theorem op114_n01d_socket_quiet (x W n D : Nat) (hn : D ≤ n) (h : x % 3 ^ n = W % 3 ^ n)
    (hW : ∀ q < D, digit3 W q ≠ 2) : ∀ q < D, digit3 x q ≠ 2 := by
  intro q hq hd
  exact hW q hq ((my49_digit3_congr x W n q h (Nat.lt_of_lt_of_le hq hn)).symm.trans hd)

/-- THE SOCKET OF THE UNIT 7: the trits `0, 1` of `4 · 7 · E_j = 28 · E_j` are `1, 2` for every `j`
(`28 · E_j ≡ 28 · 7 ≡ 7 = 21_3 (mod 9)`): the unit 7 dies at trit 1 of its socket in the second tree.
LABEL: NEW (op114_n01d_E_residue_nine + MY49 `my49_digit3_congr` + op114_n01d_socket_quiet + kernel numerals). -/
-- LABEL: NEW (op114_n01d_E_residue_nine + MY49 my49_digit3_congr + op114_n01d_socket_quiet + kernel numerals)
theorem op114_n01d_socket_seven (j : Nat) :
    (∀ q < 1, digit3 (4 * 7 * op114_b2_E j) q ≠ 2) ∧ digit3 (4 * 7 * op114_b2_E j) 1 = 2 := by
  have hm : (4 * 7 * op114_b2_E j) % 9 = (7 : Nat) % 9 :=
    calc (4 * 7 * op114_b2_E j) % 9 = (((4 * 7) % 9) * (op114_b2_E j % 9)) % 9 := Nat.mul_mod _ _ _
      _ = (((4 * 7) % 9) * 7) % 9 := by rw [op114_n01d_E_residue_nine j]
      _ = (7 : Nat) % 9 := by decide
  refine ⟨op114_n01d_socket_quiet _ 7 2 1 (by omega) hm (by
    intro q hq
    rw [show q = 0 from by omega]
    decide), ?_⟩
  exact (my49_digit3_congr (4 * 7 * op114_b2_E j) 7 2 1 hm (by omega)).trans (by decide : digit3 7 1 = 2)

/-- THE SOCKET OF THE UNIT 13: the trits `0, 1, 2` of `4 · 13 · E_j = 52 · E_j` are `1, 1, 2` for `j ≥ 1`
(`52 · E_j ≡ 52 · 16 ≡ 22 = 211_3 (mod 27)`): the unit 13 dies at trit 2 of its socket in the second tree.
LABEL: NEW (op114_n01d_E_stable_one + MY49 `my49_digit3_congr` + op114_n01d_socket_quiet + kernel numerals). -/
-- LABEL: NEW (op114_n01d_E_stable_one + MY49 my49_digit3_congr + op114_n01d_socket_quiet + kernel numerals)
theorem op114_n01d_socket_thirteen (j : Nat) (h : 1 ≤ j) :
    (∀ q < 2, digit3 (4 * 13 * op114_b2_E j) q ≠ 2) ∧ digit3 (4 * 13 * op114_b2_E j) 2 = 2 := by
  have hm : (4 * 13 * op114_b2_E j) % 27 = (22 : Nat) % 27 :=
    calc (4 * 13 * op114_b2_E j) % 27 = (((4 * 13) % 27) * (op114_b2_E j % 27)) % 27 := Nat.mul_mod _ _ _
      _ = (((4 * 13) % 27) * 16) % 27 := by rw [op114_n01d_E_stable_one j h]
      _ = (22 : Nat) % 27 := by decide
  refine ⟨op114_n01d_socket_quiet _ 22 3 2 (by omega) hm (by
    intro q hq
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> decide), ?_⟩
  exact (my49_digit3_congr (4 * 13 * op114_b2_E j) 22 3 2 hm (by omega)).trans (by decide : digit3 22 2 = 2)

/-- THE SOCKET OF THE UNIT 4: the trits `0 .. 4` of `4 · 4 · E_j = 16 · E_j` are `1, 1, 1, 0, 2` for `j ≥ 3`
(`16 · E_j ≡ 16 · 178 ≡ 175 = 20111_3 (mod 243)`): the unit 4 dies at trit 4 of its socket in the second tree.
LABEL: NEW (op114_n01d_E_stable_three + MY49 `my49_digit3_congr` + op114_n01d_socket_quiet + kernel numerals). -/
-- LABEL: NEW (op114_n01d_E_stable_three + MY49 my49_digit3_congr + op114_n01d_socket_quiet + kernel numerals)
theorem op114_n01d_socket_four (j : Nat) (h : 3 ≤ j) :
    (∀ q < 4, digit3 (4 * 4 * op114_b2_E j) q ≠ 2) ∧ digit3 (4 * 4 * op114_b2_E j) 4 = 2 := by
  have hm : (4 * 4 * op114_b2_E j) % 243 = (175 : Nat) % 243 :=
    calc (4 * 4 * op114_b2_E j) % 243 = (((4 * 4) % 243) * (op114_b2_E j % 243)) % 243 := Nat.mul_mod _ _ _
      _ = (((4 * 4) % 243) * 178) % 243 := by rw [op114_n01d_E_stable_three j h]
      _ = (175 : Nat) % 243 := by decide
  refine ⟨op114_n01d_socket_quiet _ 175 5 4 (by omega) hm (by
    intro q hq
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;> decide), ?_⟩
  exact (my49_digit3_congr (4 * 4 * op114_b2_E j) 175 5 4 hm (by omega)).trans (by decide : digit3 175 4 = 2)

/-- Equal residues modulo `3^L` with `b ≤ a`: `a = b + 3^L · d` for some `d` (BX1's bridge between divisibility of
the difference and equality of residues, on the ordered pair).
LABEL: NEW (BX1 `op114_bx1_dvd_sub_iff_mod`). -/
-- LABEL: NEW (BX1 op114_bx1_dvd_sub_iff_mod)
theorem op114_n01d_mod_eq_add (a b L : Nat) (h : a % 3 ^ L = b % 3 ^ L) (hle : b ≤ a) :
    ∃ d, a = b + 3 ^ L * d := by
  obtain ⟨d, hd⟩ := (op114_bx1_dvd_sub_iff_mod L a b hle).mpr h
  refine ⟨d, ?_⟩
  calc a = a - b + b := (Nat.sub_add_cancel hle).symm
    _ = 3 ^ L * d + b := by rw [hd]
    _ = b + 3 ^ L * d := Nat.add_comm _ _

/-- THE SOCKET OF THE UNIT 12: the trits `0 .. 5` of `4 · 12 · E_j = 48 · E_j` are `0, 1, 1, 1, 0, 2` for
`j ≥ 3` (`48 · E_j ≡ 48 · E_3 ≡ 525 = 011102_3 (mod 729)`; the step from the residue of `E_3` modulo 243 to the
residue of `48 · E_j` modulo 729 uses `48 · 243 = 16 · 729`): the unit 12 dies at trit 5 of its socket.
LABEL: NEW (op114_n01d_E_stable_three + op114_n01d_mod_eq_add + MY49 `my49_digit3_congr` +
op114_n01d_socket_quiet + kernel numerals). -/
-- LABEL: NEW (op114_n01d_E_stable_three + op114_n01d_mod_eq_add + MY49 my49_digit3_congr + op114_n01d_socket_quiet + kernel numerals)
theorem op114_n01d_socket_twelve (j : Nat) (h : 3 ≤ j) :
    (∀ q < 5, digit3 (4 * 12 * op114_b2_E j) q ≠ 2) ∧ digit3 (4 * 12 * op114_b2_E j) 5 = 2 := by
  have hres : (4 * 12 * op114_b2_E j) % 729 = (525 : Nat) % 729 := by
    have h3 := op114_n01d_E_stable_three j h
    have step : ∀ x y d : Nat, y = x + 243 * d → 48 * y % 729 = 48 * x % 729 := by
      intro x y d hy
      have e : 48 * (x + 243 * d) = 48 * x + 729 * (16 * d) := by ring
      rw [hy, e, Nat.add_mul_mod_self_left]
    have key : 48 * op114_b2_E j % 729 = 48 * op114_b2_E 3 % 729 := by
      have h3' : op114_b2_E j % 3 ^ 5 = op114_b2_E 3 % 3 ^ 5 := h3
      have h243 : (3 : Nat) ^ 5 = 243 := by decide
      rcases Nat.le_total (op114_b2_E 3) (op114_b2_E j) with hle | hle
      · obtain ⟨d, hd⟩ := op114_n01d_mod_eq_add (op114_b2_E j) (op114_b2_E 3) 5 h3' hle
        rw [h243] at hd
        exact step _ _ _ hd
      · obtain ⟨d, hd⟩ := op114_n01d_mod_eq_add (op114_b2_E 3) (op114_b2_E j) 5 h3'.symm hle
        rw [h243] at hd
        exact (step _ _ _ hd).symm
    show 48 * op114_b2_E j % 729 = (525 : Nat) % 729
    rw [key]
    decide
  refine ⟨op114_n01d_socket_quiet _ 525 6 5 (by omega) hres (by
    intro q hq
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl | rfl <;> decide), ?_⟩
  exact (my49_digit3_congr (4 * 12 * op114_b2_E j) 525 6 5 hres (by omega)).trans (by decide : digit3 525 5 = 2)

/-- DEATH ROW OF THE UNIT 7 IN THE SECOND TREE: for every `j`, `4 · Z_(7·3^j)` is quiet below row `j+1` and
has digit 2 AT row `j+1`.
LABEL: NEW (op114_n01d_death_row at u = 7, D = 1 + op114_n01d_socket_seven). -/
-- LABEL: NEW (op114_n01d_death_row at u = 7, D = 1 + op114_n01d_socket_seven)
theorem op114_n01d_death_row_seven (j : Nat) :
    (∀ q < j + 1, digit3 (4 * op114_bx1_Z (7 * 3 ^ j)) q ≠ 2) ∧
      digit3 (4 * op114_bx1_Z (7 * 3 ^ j)) (j + 1) = 2 :=
  op114_n01d_death_row 7 j 1 (by omega) (op114_n01d_socket_seven j).1 (op114_n01d_socket_seven j).2

/-- DEATH ROW OF THE UNIT 13 IN THE SECOND TREE: for `j ≥ 1`, `4 · Z_(13·3^j)` is quiet below row `j+2` and
has digit 2 AT row `j+2`.
LABEL: NEW (op114_n01d_death_row at u = 13, D = 2 + op114_n01d_socket_thirteen). -/
-- LABEL: NEW (op114_n01d_death_row at u = 13, D = 2 + op114_n01d_socket_thirteen)
theorem op114_n01d_death_row_thirteen (j : Nat) (h : 1 ≤ j) :
    (∀ q < j + 2, digit3 (4 * op114_bx1_Z (13 * 3 ^ j)) q ≠ 2) ∧
      digit3 (4 * op114_bx1_Z (13 * 3 ^ j)) (j + 2) = 2 :=
  op114_n01d_death_row 13 j 2 (by omega) (op114_n01d_socket_thirteen j h).1 (op114_n01d_socket_thirteen j h).2

/-- DEATH ROW OF THE UNIT 4 IN THE SECOND TREE: for `j ≥ 3`, `4 · Z_(4·3^j)` is quiet below row `j+4` and
has digit 2 AT row `j+4`.
LABEL: NEW (op114_n01d_death_row at u = 4, D = 4 + op114_n01d_socket_four). -/
-- LABEL: NEW (op114_n01d_death_row at u = 4, D = 4 + op114_n01d_socket_four)
theorem op114_n01d_death_row_four (j : Nat) (h : 3 ≤ j) :
    (∀ q < j + 4, digit3 (4 * op114_bx1_Z (4 * 3 ^ j)) q ≠ 2) ∧
      digit3 (4 * op114_bx1_Z (4 * 3 ^ j)) (j + 4) = 2 :=
  op114_n01d_death_row 4 j 4 (by omega) (op114_n01d_socket_four j h).1 (op114_n01d_socket_four j h).2

/-- DEATH ROW OF THE UNIT 12 IN THE SECOND TREE: for `j ≥ 4`, `4 · Z_(12·3^j)` is quiet below row `j+5` and
has digit 2 AT row `j+5`.
LABEL: NEW (op114_n01d_death_row at u = 12, D = 5 + op114_n01d_socket_twelve). -/
-- LABEL: NEW (op114_n01d_death_row at u = 12, D = 5 + op114_n01d_socket_twelve)
theorem op114_n01d_death_row_twelve (j : Nat) (h : 4 ≤ j) :
    (∀ q < j + 5, digit3 (4 * op114_bx1_Z (12 * 3 ^ j)) q ≠ 2) ∧
      digit3 (4 * op114_bx1_Z (12 * 3 ^ j)) (j + 5) = 2 :=
  op114_n01d_death_row 12 j 5 (by omega) (op114_n01d_socket_twelve j (by omega)).1
    (op114_n01d_socket_twelve j (by omega)).2

/-- DEATH ROW OF THE UNIT 12 AT THE FIRST NONLINEAR ROW: at `j = 3` the trit 5 of the socket is the trit `j+2`
of the first nonlinear row, `C(12,2) = 66 ≡ 0 (mod 3)`, and `4 · Z_(12·3^3) = 4 · Z_324` is quiet below row
`2j+2 = 8` and has digit 2 AT row 8.
LABEL: NEW (op114_n01d_death_row_two_j_two at u = 12, j = 3 + op114_n01d_socket_twelve). -/
-- LABEL: NEW (op114_n01d_death_row_two_j_two at u = 12, j = 3 + op114_n01d_socket_twelve)
theorem op114_n01d_death_row_twelve_three :
    (∀ q < 2 * 3 + 2, digit3 (4 * op114_bx1_Z (12 * 3 ^ 3)) q ≠ 2) ∧
      digit3 (4 * op114_bx1_Z (12 * 3 ^ 3)) (2 * 3 + 2) = 2 := by
  have hs := op114_n01d_socket_twelve 3 (by omega)
  have d5 : digit3 (4 * 12 * op114_b2_E 3) 5 = 2 := hs.2
  have h2 : (digit3 (4 * 12 * op114_b2_E 3) (3 + 2) + op114_a2_choose 12 2) % 3 = 2 := by
    show (digit3 (4 * 12 * op114_b2_E 3) 5 + op114_a2_choose 12 2) % 3 = 2
    rw [d5]
    decide
  exact op114_n01d_death_row_two_j_two 12 3 hs.1 h2

/-- THE TARGET INSTANCE, UNIT 7: `4 ^ (3 · (7 · 3^j) + 1)` has a ternary digit 2 for every `j`.
LABEL: NEW (op114_n01d_death_row_seven + BX1 `op114_bx1_has_two_one_iff` + `op114_bx1_has_two_of_digit`). -/
-- LABEL: NEW (op114_n01d_death_row_seven + BX1 op114_bx1_has_two_one_iff + op114_bx1_has_two_of_digit)
theorem op114_n01d_target_seven (j : Nat) : hasTernaryTwo (4 ^ (3 * (7 * 3 ^ j) + 1)) = true :=
  (op114_bx1_has_two_one_iff (7 * 3 ^ j)).2
    (op114_bx1_has_two_of_digit _ (j + 1) (op114_n01d_death_row_seven j).2)

/-- THE TARGET INSTANCE, UNIT 13: `4 ^ (3 · (13 · 3^j) + 1)` has a ternary digit 2 for `j ≥ 1`.
LABEL: NEW (op114_n01d_death_row_thirteen + BX1 `op114_bx1_has_two_one_iff` + `op114_bx1_has_two_of_digit`). -/
-- LABEL: NEW (op114_n01d_death_row_thirteen + BX1 op114_bx1_has_two_one_iff + op114_bx1_has_two_of_digit)
theorem op114_n01d_target_thirteen (j : Nat) (h : 1 ≤ j) :
    hasTernaryTwo (4 ^ (3 * (13 * 3 ^ j) + 1)) = true :=
  (op114_bx1_has_two_one_iff (13 * 3 ^ j)).2
    (op114_bx1_has_two_of_digit _ (j + 2) (op114_n01d_death_row_thirteen j h).2)

/-- THE TARGET INSTANCE, UNIT 4: `4 ^ (3 · (4 · 3^j) + 1)` has a ternary digit 2 for `j ≥ 3`.
LABEL: NEW (op114_n01d_death_row_four + BX1 `op114_bx1_has_two_one_iff` + `op114_bx1_has_two_of_digit`). -/
-- LABEL: NEW (op114_n01d_death_row_four + BX1 op114_bx1_has_two_one_iff + op114_bx1_has_two_of_digit)
theorem op114_n01d_target_four (j : Nat) (h : 3 ≤ j) :
    hasTernaryTwo (4 ^ (3 * (4 * 3 ^ j) + 1)) = true :=
  (op114_bx1_has_two_one_iff (4 * 3 ^ j)).2
    (op114_bx1_has_two_of_digit _ (j + 4) (op114_n01d_death_row_four j h).2)

/-- THE TARGET INSTANCE, UNIT 12: `4 ^ (3 · (12 · 3^j) + 1)` has a ternary digit 2 for `j ≥ 4`.
LABEL: NEW (op114_n01d_death_row_twelve + BX1 `op114_bx1_has_two_one_iff` + `op114_bx1_has_two_of_digit`). -/
-- LABEL: NEW (op114_n01d_death_row_twelve + BX1 op114_bx1_has_two_one_iff + op114_bx1_has_two_of_digit)
theorem op114_n01d_target_twelve (j : Nat) (h : 4 ≤ j) :
    hasTernaryTwo (4 ^ (3 * (12 * 3 ^ j) + 1)) = true :=
  (op114_bx1_has_two_one_iff (12 * 3 ^ j)).2
    (op114_bx1_has_two_of_digit _ (j + 5) (op114_n01d_death_row_twelve j h).2)

/-- THE TARGET INSTANCE, UNIT 12 AT `j = 3`: `4 ^ (3 · 324 + 1) = 4 ^ 973` has a ternary digit 2 (the family
u = 12 dies at the first nonlinear row of its chart `j = 3`).
LABEL: NEW (op114_n01d_death_row_twelve_three + BX1 `op114_bx1_has_two_one_iff` + `op114_bx1_has_two_of_digit`). -/
-- LABEL: NEW (op114_n01d_death_row_twelve_three + BX1 op114_bx1_has_two_one_iff + op114_bx1_has_two_of_digit)
theorem op114_n01d_target_twelve_three : hasTernaryTwo (4 ^ (3 * (12 * 3 ^ 3) + 1)) = true :=
  (op114_bx1_has_two_one_iff (12 * 3 ^ 3)).2
    (op114_bx1_has_two_of_digit _ (2 * 3 + 2) op114_n01d_death_row_twelve_three.2)

#print axioms op114_n01d_four_Z_eq_T
#print axioms op114_n01d_four_row_law
#print axioms op114_n01d_four_zone_rows
#print axioms op114_n01d_power_zone_rows
#print axioms op114_n01d_four_T_one
#print axioms op114_n01d_rows_zero
#print axioms op114_n01d_spine_rows
#print axioms op114_n01d_death_row
#print axioms op114_n01d_has_two_of_death_row
#print axioms op114_n01d_target_of_death_row
#print axioms op114_n01d_four_T_two
#print axioms op114_n01d_row_two_j_two
#print axioms op114_n01d_row_two_j_two_linear
#print axioms op114_n01d_death_row_two_j_two
#print axioms op114_n01d_has_two_of_row_two_j_two
#print axioms op114_n01d_target_of_row_two_j_two
#print axioms op114_n01d_E_residue_nine
#print axioms op114_n01d_E_stable_one
#print axioms op114_n01d_E_stable_three
#print axioms op114_n01d_socket_quiet
#print axioms op114_n01d_mod_eq_add
#print axioms op114_n01d_socket_seven
#print axioms op114_n01d_socket_thirteen
#print axioms op114_n01d_socket_four
#print axioms op114_n01d_socket_twelve
#print axioms op114_n01d_death_row_seven
#print axioms op114_n01d_death_row_thirteen
#print axioms op114_n01d_death_row_four
#print axioms op114_n01d_death_row_twelve
#print axioms op114_n01d_death_row_twelve_three
#print axioms op114_n01d_target_seven
#print axioms op114_n01d_target_thirteen
#print axioms op114_n01d_target_four
#print axioms op114_n01d_target_twelve
#print axioms op114_n01d_target_twelve_three
