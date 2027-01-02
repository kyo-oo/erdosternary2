-- Operation 114, seat N01A (round 1: zone consequences on the repunit chart): THE UNIT FAMILIES AT EVERY CHART j —
-- THE UNIT TABLE FROM THE RESIDUE `E_j ≡ 16 (mod 81)`.
-- Repository mathematics only (GST framework): the repunit state `Z_m` of BX1RepunitReductionLaw
-- (`Z_0 = 0`, `Z_(m+1) = 64 Z_m + 7`, `9 Z_m + 1 = 64^m`, `op114_bx1_has_two_zero_iff`), the chart unit
-- `E_j = Z_(3^j) / 3^j` of B2SpineLaw (`op114_b2_E`, `op114_b2_E_stable`, `op114_b2_rows_zero`,
-- `op114_b2_spine_rows`), the zone law of B4ZoneLaw (`op114_b4_row_two_j_two`, `op114_b4_row_two_j_two_linear`,
-- `op114_b4_death_row_two_j_two`), the digit congruence `my49_digit3_congr` of MY49QuietTilingLaw, the first-2
-- predicate `op114_c4_first2 x k := sz2QuietBelow x k ∧ digit3 x k = 2` of C4MinusHalfLaw (reused, not redefined)
-- and the monolith's `hasTernaryTwo_of_digit`.
-- Tactics: exact, refine, obtain, rcases, intro, rw, by_cases, omega, decide on closed numerals (bounded quantifiers
-- over fewer than 30 values; the numerals are `E_2 = Z_9 / 9`, `Z_27`, and `7 · (4 ^ 243 − 1) / 729` in the form
-- `4 ^ 243 = (4 ^ 27) ^ 9`), and the Mathlib tactic by_contra in one proof.  No sorry / admit / axiom /
-- native_decide / set_option.
-- Every theorem is preceded by a `-- LABEL: NEW (...)` line.
--
-- CALCULATION (scripts/swarm/calc/N01AZoneFamiliesLaw.py, all checks pass; `E_j = (4^(3^(j+1)) − 1) / 3^(j+2)`):
--   E_2 = Z_9 / 9 = 222399981598543,  E_2 % 81 = 16,  E_j % 81 = 16 for every j in 2..12,
--   E_3 % 243 = 178 (so E_j % 243 = 178 for j ≥ 3),  E_4 % 2187 = 2122 (E_j % 2187 = 664 for j ≥ 5),
--   trits 0..14 of the limit: 1 2 1 0 2 2 0 1 0 2 1 2 1 0 0 (rows 0..13 stable from E_12 on).
--   trits 0..3 of u · 16 for the units u < 27 (the table; `-` = no digit 2 in the four trits):
--     u :  1     2     3     4     5     6     7     8     9     10    11    12    13
--         1210  2101  0121  1012  2222  0210  110-  2021  0012  1222  2110  010-  1021
--     u :  14    15    16    17    18    19    20    21    22    23    24    25    26
--         2202  0222  111-  2001  0021  1202  2122  011-  100-  2211  0202  1122  2010
--     first 2 at trit 0: u = 2, 5, 8, 11, 14, 17, 20, 23, 26;  at trit 1: u = 1, 6, 10, 15, 19, 24;
--     at trit 2: u = 3, 13, 18, 25;  at trit 3: u = 4, 9;  none: u = 7, 12, 16, 21, 22.
--   DEATH ROW of Z_(u · 3^j) (first row with digit 2) for u < 40 and j < 8:
--     u \ j   0   1   2   3   4   5   6   7
--      1  :   1   2   3   4   5   6   7   8        21  :   8   6  19  10  12  14  16  18
--      2  :   0   1   2   3   4   5   6   7        22  :   2   5   6   8  12  11  12  13
--      3  :   2   3   4   5   6   7   8   9        23  :   0   1   2   3   4   5   6   7
--      4  :   8   9   5   6   7   8   9  10        24  :   1   2   3   4   5   6   7   8
--      5  :   0   1   2   3   4   5   6   7        25  :   4   3   4   5   6   7   8   9
--      6  :   1   2   3   4   5   6   7   8        26  :   0   1   2   3   4   5   6   7
--      7  :   2   8   6  19  10  12  14  16        27  :   4   5   6   7   8   9  10  11
--      8  :   0   1   2   3   4   5   6   7        28  :   1   2   3   4   5   6   7   8
--      9  :   3   4   5   6   7   8   9  10        29  :   0   1   2   3   4   5   6   7
--     10  :   1   2   3   4   5   6   7   8        30  :   2   3   4   5   6   7   8   9
--     11  :   0   1   2   3   4   5   6   7        31  :  11   4   7   7   8   9  10  11
--     12  :   9   5   6   7   8   9  10  11        32  :   0   1   2   3   4   5   6   7
--     13  :   3   3   4   5   6   7   8   9        33  :   1   2   3   4   5   6   7   8
--     14  :   0   1   2   3   4   5   6   7        34  :   2   5   5   6   7   8   9  10
--     15  :   1   2   3   4   5   6   7   8        35  :   0   1   2   3   4   5   6   7
--     16  :   3   4  12   7   8   9  10  11        36  :   5   6   7   8   9  10  11  12
--     17  :   0   1   2   3   4   5   6   7        37  :   1   2   3   4   5   6   7   8
--     18  :   2   3   4   5   6   7   8   9        38  :   0   1   2   3   4   5   6   7
--     19  :   1   2   3   4   5   6   7   8        39  :   3   4   5   6   7   8   9  10
--     20  :   0   1   2   3   4   5   6   7
--   Read off the table: for j ≥ 2 the units 0 < u < 27 other than 7, 12, 16, 21, 22 die at row j + i, where i < 4 is
--   the first 2 among the trits of u · 16 (u = 4 at j+3, u = 13 at j+2); u = 12 dies at j+4 for j ≥ 1 (it is the
--   family 4 at chart j+1), u = 16 at j+4 for j ≥ 3 (trit 4 of 16 · 178 = 2).  u = 21 is quiet through row 2j+2 at
--   the charts j = 3..7 and dies at row 2j+4 there (the family 7 at chart j+1); u = 22 dies at row j+6 for
--   j = 5..7 — both above the rows this file decides.
--   The family u = 7 at the first nonlinear row (C(7,2) = 21 ≡ 0 mod 3, so row 2j+2 is trit (j+2) of 7·E_j):
--   the trits 0..j+1 of 7·E_j, then trit (j+2), then the death row of Z_(7·3^j):
--     j = 0: 11 | 2 → death 2                 j = 1: 110 | 0 → death 8
--     j = 2: 1101 | 2 → death 6 = 2j+2        j = 3: 11010 | 0 → quiet through 8, death 19
--     j = 4: 110101 | 2 → death 10 = 2j+2     j = 5: 1101010 | 2 → death 12 = 2j+2
--     j = 6: 11010100 | 2 → death 14 = 2j+2   j = 7: 110101000 | 2 → death 16 = 2j+2
--     j = 8: 1101010000 | 2 → death 18        j = 9: 11010100000 | 2 → death 20
--     j = 10: 110101000000 | 0 → death 25     j = 11: 1101010000001 | 0 → death 25
--     j = 12: 11010100000011 | 1 → death 29
--   residues used in the Lean proofs: 7·E_2 % 243 = 193,  7·E_3 % 729 = 31,  7·E_4 % 2187 = 1732.
--   Target instances checked: hasTernaryTwo (4 ^ (3 · (u · 3^j))) = true for u = 4 (j ≥ 2), 12 (j ≥ 1),
--   13 (j ≥ 2), 16 (j ≥ 3), 7 (j = 2, 4) on the computed range.
--
-- DUPLICATE CHECK (bash dupcheck.sh "first2|first_two|death_row|E j % 81|E_residue|mod 81|% 81|E_digits";
-- grep of the digests; B2SpineLaw §4 and C4MinusHalfLaw §3 read):
--   nearest statements: B2 `op114_b2_E_residue_two` (`E_j % 9 = 7`, j ≥ 1), `op114_b2_E_digits_two` (trits 0, 1 of
--   `E_j`, j ≥ 1), `op114_b2_death_row` and its four instances `u = 1, 2, 5, 10` (all from `E_1 % 9`); B4
--   `op114_b4_death_row_two_j_two` / `op114_b4_target_of_row_two_j_two` (first 2 at row `2j+2` from the trits of
--   `u·E_j`); C4 `op114_c4_first2` (the predicate, reused); ErdosTernary2 `c_mod81_stable` (`c k % 81 = 16`, the
--   navigation constant, not B2's `E_j`); N4 `op114_n4_c_mod81` / `op114_n4_c_mod243` (`c s % 81 = 16` for `s ≥ 3`,
--   `c s % 243 = 178` for `s ≥ 4`: the same two residues for the navigation constant `c`, not for B2's `E_j`; the
--   table laws below are not in N2–N6).  B2's header lists the families `u = 4, 7` as NOT IN B2.
--   Why every theorem below is new: the residues `E_j % 3^4 = 16` (j ≥ 2) and `E_j % 3^5 = 178` (j ≥ 3) of B2's
--   chart unit and the table transfer `digit3 (u·E_j) q = digit3 (u·R) q` are not on the branch; the table law
--   (rows `j..j+n−1` of every chart from ONE finite table, the first-2 iff at rows `j+i` and at `2j+2`, the quiet
--   complement through `2j+2`) strictly generalises B2's four families (one chart unit, two trits) and B4's
--   death-row theorem (hypotheses on `u·E_j` replaced by a finite table); the unit table for the units `0 < u < 27`
--   (21 of the 26 units die in the four spine rows, exactly five survive them) and the families `u = 4, 12, 13, 16`, the
--   `u = 7` criterion with its chart instances are not in any file of the branch.
--
-- CONTENTS:
--   §1 THE RESIDUE TABLE of the chart unit: `E_2 % 3^4 = 16`, `E_j % 3^4 = 16` (j ≥ 2), `E_3 % 3^5 = 178`,
--      `E_j % 3^5 = 178` (j ≥ 3), the trits `1,2,1,0` (j ≥ 2) and trit 4 = 2 (j ≥ 3) of `E_j`, and the transfer
--      `digit3 (u·E_j) q = digit3 (u·R) q` (q < n) whenever `E_j ≡ R (mod 3^n)`
--   §2 THE TABLE LAW at every chart: the rows `j..j+n−1` of `Z_(u·3^j)` are the trits `0..n−1` of `u·R`; the
--      first 2 of `Z_(u·3^j)` is at row `j+i` (i < n) iff the first 2 among trits `0..i` of `u·R` is at trit i;
--      if `u·R` has no 2 in trits `0..n−1`, the first 2 is at row `2j+2` iff the trits `n..j+1` of `u·E_j` are
--      not 2 and `(trit (j+2) + C(u,2)) % 3 = 2`; the quiet complement through row `2j+2`
--   §3 THE UNIT TABLE for the units `0 < u < 27` at chart `j ≥ 2`: 21 units die in the rows `j..j+3`; the units
--      quiet below row `j+4` are exactly `7, 12, 16, 21, 22` (REFUTATION RECORDED: the same statement with `u < 27`
--      is false at `u = 0` — `Z_0 = 0` is quiet and `0 · 16` has no digit 2 — so every statement of §3 excludes `u = 0`)
--   §4 THE FAMILIES: `u = 4` dies at row `j+3` (j ≥ 2), `u = 12` at `j+4` (j ≥ 1), `u = 13` at `j+2` (j ≥ 2),
--      `u = 16` at `j+4` (j ≥ 3); the family `u = 7`: row `2j+2` is trit `j+2` of `7·E_j`, the exact iff for the
--      first 2 at row `2j+2`, and the chart instances `j = 2` (dies at 6), `j = 3` (quiet through 8), `j = 4` (dies at 10)
--   §5 THE TARGET INSTANCES `hasTernaryTwo (4 ^ (3 · (u · 3^j))) = true`
-- NOT IN THIS FILE: the trits of `E_j` above row `n` at a general chart j (they are trits of the repository's limit
-- value; which of them are 2 is the socket), hence the death rows of the families 7, 21, 22 at a general chart, the
-- rows above `2j+2`, and indices that are not a multiple of `3^j`.
-- THE TARGET (every `4^K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE.
import ErdosTernary2
import MY49QuietTilingLaw
import BX1RepunitReductionLaw
import A2BinomialLaw
import B2SpineLaw
import SZ2QuietPassLaw
import B4ZoneLaw
import C4MinusHalfLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 1. The residue table of the chart unit -/

/-- The chart unit at chart 2: `E_2 = Z_9 / 9 = 222399981598543` (`4 ^ 27 − 1 = 27 · E_2`).
LABEL: NEW (kernel numeral; B2 has `E_0 = 7` and `E_1 = 9709`). -/
-- LABEL: NEW (kernel numeral)
theorem op114_n01a_E_two : op114_b2_E 2 = 222399981598543 := by
  unfold op114_b2_E
  decide

/-- `E_2 ≡ 16 (mod 81)`: the trits `0 .. 3` of `E_2` are `1, 2, 1, 0`.
LABEL: NEW (kernel numeral). -/
-- LABEL: NEW (kernel numeral)
theorem op114_n01a_E_two_residue : op114_b2_E 2 % 3 ^ 4 = 16 % 3 ^ 4 := by
  rw [op114_n01a_E_two]
  decide

/-- THE RESIDUE OF THE CHART UNIT: `E_j ≡ 16 (mod 81)` for every chart `j ≥ 2` (B2 has `E_j % 9 = 7` for `j ≥ 1`).
LABEL: NEW (op114_b2_E_stable + op114_n01a_E_two_residue). -/
-- LABEL: NEW (op114_b2_E_stable + op114_n01a_E_two_residue)
theorem op114_n01a_E_residue_four (j : Nat) (h : 2 ≤ j) : op114_b2_E j % 3 ^ 4 = 16 % 3 ^ 4 := by
  have hst : op114_b2_E j % 3 ^ (2 + 2) = op114_b2_E 2 % 3 ^ (2 + 2) := op114_b2_E_stable 2 j h
  rw [show (3 : Nat) ^ (2 + 2) = 3 ^ 4 from by decide, op114_n01a_E_two_residue] at hst
  exact hst

/-- The chart unit at chart 3: `E_3 ≡ 178 (mod 243)`, so its trits `0 .. 4` are `1, 2, 1, 0, 2`.
LABEL: NEW (kernel numeral). -/
-- LABEL: NEW (kernel numeral)
theorem op114_n01a_E_three_residue : op114_b2_E 3 % 3 ^ 5 = 178 % 3 ^ 5 := by
  unfold op114_b2_E
  decide

/-- `E_j ≡ 178 (mod 243)` for every chart `j ≥ 3`; in particular trit 4 of `E_j` is 2.
LABEL: NEW (op114_b2_E_stable + op114_n01a_E_three_residue). -/
-- LABEL: NEW (op114_b2_E_stable + op114_n01a_E_three_residue)
theorem op114_n01a_E_residue_five (j : Nat) (h : 3 ≤ j) : op114_b2_E j % 3 ^ 5 = 178 % 3 ^ 5 := by
  have hst : op114_b2_E j % 3 ^ (3 + 2) = op114_b2_E 3 % 3 ^ (3 + 2) := op114_b2_E_stable 3 j h
  rw [show (3 : Nat) ^ (3 + 2) = 3 ^ 5 from by decide, op114_n01a_E_three_residue] at hst
  exact hst

/-- The trits `0 .. 3` of the chart unit are `1, 2, 1, 0` at every chart `j ≥ 2` (B2: trits 0, 1 for `j ≥ 1`).
LABEL: NEW (op114_n01a_E_residue_four + my49_digit3_congr). -/
-- LABEL: NEW (op114_n01a_E_residue_four + my49_digit3_congr)
theorem op114_n01a_E_digits_four (j : Nat) (h : 2 ≤ j) :
    digit3 (op114_b2_E j) 0 = 1 ∧ digit3 (op114_b2_E j) 1 = 2 ∧
      digit3 (op114_b2_E j) 2 = 1 ∧ digit3 (op114_b2_E j) 3 = 0 := by
  have hres := op114_n01a_E_residue_four j h
  have h0 := my49_digit3_congr (op114_b2_E j) 16 4 0 hres (by omega)
  have h1 := my49_digit3_congr (op114_b2_E j) 16 4 1 hres (by omega)
  have h2 := my49_digit3_congr (op114_b2_E j) 16 4 2 hres (by omega)
  have h3 := my49_digit3_congr (op114_b2_E j) 16 4 3 hres (by omega)
  rw [h0, h1, h2, h3]
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Trit 4 of the chart unit is 2 at every chart `j ≥ 3`.
LABEL: NEW (op114_n01a_E_residue_five + my49_digit3_congr). -/
-- LABEL: NEW (op114_n01a_E_residue_five + my49_digit3_congr)
theorem op114_n01a_E_digit_five (j : Nat) (h : 3 ≤ j) : digit3 (op114_b2_E j) 4 = 2 := by
  rw [my49_digit3_congr (op114_b2_E j) 178 5 4 (op114_n01a_E_residue_five j h) (by omega)]
  decide

/-- THE TABLE TRANSFER: if `E_j ≡ R (mod 3^n)` then the trits `q < n` of `u · E_j` are the trits of `u · R`.
LABEL: NEW (my49_digit3_congr + Nat.mul_mod). -/
-- LABEL: NEW (my49_digit3_congr + Nat.mul_mod)
theorem op114_n01a_transfer (u j n R q : Nat) (h : op114_b2_E j % 3 ^ n = R % 3 ^ n) (hq : q < n) :
    digit3 (u * op114_b2_E j) q = digit3 (u * R) q := by
  have hm : u * op114_b2_E j % 3 ^ n = u * R % 3 ^ n := by
    rw [Nat.mul_mod u (op114_b2_E j) (3 ^ n), Nat.mul_mod u R (3 ^ n), h]
  exact my49_digit3_congr _ _ n q hm hq

/-! ## 2. The table law: the rows of chart j from one finite table -/

/-- THE TABLE ROWS: if `E_j ≡ R (mod 3^n)`, row `j + q` of `Z_(u·3^j)` is trit `q` of `u · R` for every `q < n`.
LABEL: NEW (op114_b2_spine_rows + op114_n01a_transfer). -/
-- LABEL: NEW (op114_b2_spine_rows + op114_n01a_transfer)
theorem op114_n01a_rows_table (u j n R q : Nat) (h : op114_b2_E j % 3 ^ n = R % 3 ^ n)
    (hq1 : q < n) (hq2 : q < j + 2) :
    digit3 (op114_bx1_Z (u * 3 ^ j)) (j + q) = digit3 (u * R) q := by
  rw [op114_b2_spine_rows u j q hq2, op114_n01a_transfer u j n R q h hq1]

/-- THE TABLE KILL: if the first 2 among the trits `0 .. i` of `u · R` is at trit `i < n`, and `E_j ≡ R (mod 3^n)`,
then the first 2 of `Z_(u·3^j)` is at row `j + i`.
LABEL: NEW (op114_b2_rows_zero + op114_n01a_rows_table). -/
-- LABEL: NEW (op114_b2_rows_zero + op114_n01a_rows_table)
theorem op114_n01a_table_kill (u j n R i : Nat) (h : op114_b2_E j % 3 ^ n = R % 3 ^ n)
    (hi : i < n) (hij : i < j + 2)
    (hq : ∀ i' < i, digit3 (u * R) i' ≠ 2) (h2 : digit3 (u * R) i = 2) :
    op114_c4_first2 (op114_bx1_Z (u * 3 ^ j)) (j + i) := by
  refine ⟨?_, ?_⟩
  · intro q hq'
    rcases Nat.lt_or_ge q j with hj | hj
    · rw [op114_b2_rows_zero u j q hj]
      exact fun hh => absurd hh (by decide)
    · obtain ⟨q', rfl⟩ : ∃ q', q = j + q' := ⟨q - j, by omega⟩
      have hd := op114_n01a_rows_table u j n R q' h (by omega) (by omega)
      rw [hd]
      exact hq q' (by omega)
  · have hd := op114_n01a_rows_table u j n R i h hi hij
    rw [hd]
    exact h2

/-- THE TABLE QUIET: if `E_j ≡ R (mod 3^n)`, `n ≤ j + 2` and `u · R` has no digit 2 in trits `0 .. n−1`, then
`Z_(u·3^j)` is quiet below row `j + n`.
LABEL: NEW (op114_b2_rows_zero + op114_n01a_rows_table). -/
-- LABEL: NEW (op114_b2_rows_zero + op114_n01a_rows_table)
theorem op114_n01a_table_quiet (u j n R : Nat) (h : op114_b2_E j % 3 ^ n = R % 3 ^ n)
    (hn : n ≤ j + 2) (hq : ∀ i < n, digit3 (u * R) i ≠ 2) :
    sz2QuietBelow (op114_bx1_Z (u * 3 ^ j)) (j + n) := by
  intro q hq'
  rcases Nat.lt_or_ge q j with hj | hj
  · rw [op114_b2_rows_zero u j q hj]
    exact fun hh => absurd hh (by decide)
  · obtain ⟨q', rfl⟩ : ∃ q', q = j + q' := ⟨q - j, by omega⟩
    have hd := op114_n01a_rows_table u j n R q' h (by omega) (by omega)
    rw [hd]
    exact hq q' (by omega)

/-- THE TABLE AT THE FIRST NONLINEAR ROW: if `u · R` has no digit 2 in trits `0 .. n−1`, the trits `n .. j+1` of
`u · E_j` are not 2 and `(trit (j+2) of u·E_j + C(u,2)) % 3 = 2`, then the first 2 of `Z_(u·3^j)` is at row `2j+2`
(B4's death-row theorem with its hypotheses below row `n` read off the table).
LABEL: NEW (op114_n01a_transfer + op114_b4_death_row_two_j_two). -/
-- LABEL: NEW (op114_n01a_transfer + op114_b4_death_row_two_j_two)
theorem op114_n01a_table_nonlinear (u j n R : Nat) (h : op114_b2_E j % 3 ^ n = R % 3 ^ n)
    (hq : ∀ i < n, digit3 (u * R) i ≠ 2)
    (hq' : ∀ q, n ≤ q → q < j + 2 → digit3 (u * op114_b2_E j) q ≠ 2)
    (h2 : (digit3 (u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 = 2) :
    op114_c4_first2 (op114_bx1_Z (u * 3 ^ j)) (2 * j + 2) := by
  have hall : ∀ q < j + 2, digit3 (u * op114_b2_E j) q ≠ 2 := by
    intro q hq2
    rcases Nat.lt_or_ge q n with h4 | h4
    · rw [op114_n01a_transfer u j n R q h h4]
      exact hq q h4
    · exact hq' q h4 hq2
  exact op114_b4_death_row_two_j_two u j hall h2

/-- THE QUIET COMPLEMENT AT THE FIRST NONLINEAR ROW: if the trits `0 .. j+1` of `u · E_j` are not 2 and row `2j+2`
is not 2, then `Z_(u·3^j)` is quiet below row `2j + 3` (the first nonlinear row does not kill).
LABEL: NEW (op114_b2_rows_zero + op114_b2_spine_rows + op114_b4_row_two_j_two). -/
-- LABEL: NEW (op114_b2_rows_zero + op114_b2_spine_rows + op114_b4_row_two_j_two)
theorem op114_n01a_quiet_through (u j : Nat)
    (hq : ∀ q < j + 2, digit3 (u * op114_b2_E j) q ≠ 2)
    (h2 : (digit3 (u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 ≠ 2) :
    sz2QuietBelow (op114_bx1_Z (u * 3 ^ j)) (2 * j + 3) := by
  intro q hq'
  by_cases hq2 : q = 2 * j + 2
  · rw [hq2, op114_b4_row_two_j_two u j]
    exact h2
  · rcases Nat.lt_or_ge q j with hj | hj
    · rw [op114_b2_rows_zero u j q hj]
      exact fun hh => absurd hh (by decide)
    · obtain ⟨q', rfl⟩ : ∃ q', q = j + q' := ⟨q - j, by omega⟩
      rw [op114_b2_spine_rows u j q' (by omega)]
      exact hq q' (by omega)

/-- THE UNIT TABLE LAW AT CHART j: let `E_j ≡ R (mod 3^n)` with `n ≤ j + 2`.  Then the first digit 2 of
`Z_(u·3^j)` is read from two data — the finite table `u · R` and the trits of `u · E_j`:
  (1) for `i < n`, the first 2 of `Z_(u·3^j)` is at row `j + i` iff the first 2 among the trits `0 .. i` of `u · R`
      is at trit `i`;
  (2) if `u · R` has no digit 2 in trits `0 .. n−1`, the first 2 of `Z_(u·3^j)` is at row `2j+2` iff the trits
      `n .. j+1` of `u · E_j` are not 2 and `(trit (j+2) of u·E_j + C(u,2)) % 3 = 2`.
LABEL: NEW (op114_n01a_table_kill + op114_n01a_table_nonlinear + op114_b2_spine_rows + op114_b4_row_two_j_two). -/
-- LABEL: NEW (op114_n01a_table_kill + op114_n01a_table_nonlinear + op114_b2_spine_rows + op114_b4_row_two_j_two)
theorem op114_n01a_unit_table (u j n R : Nat) (h : op114_b2_E j % 3 ^ n = R % 3 ^ n) (hn : n ≤ j + 2) :
    (∀ i < n, op114_c4_first2 (op114_bx1_Z (u * 3 ^ j)) (j + i) ↔
        (sz2QuietBelow (u * R) i ∧ digit3 (u * R) i = 2)) ∧
    ((∀ i < n, digit3 (u * R) i ≠ 2) →
      (op114_c4_first2 (op114_bx1_Z (u * 3 ^ j)) (2 * j + 2) ↔
        ((∀ i, n ≤ i → i < j + 2 → digit3 (u * op114_b2_E j) i ≠ 2) ∧
          (digit3 (u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 = 2))) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    constructor
    · intro hf
      refine ⟨?_, ?_⟩
      · intro q hq'
        have hq1 : ∀ p, p < j + i → digit3 (op114_bx1_Z (u * 3 ^ j)) p ≠ 2 := hf.1
        have hd := hq1 (j + q) (by omega)
        rw [op114_n01a_rows_table u j n R q h (by omega) (by omega)] at hd
        exact hd
      · have hd : digit3 (op114_bx1_Z (u * 3 ^ j)) (j + i) = 2 := hf.2
        rw [op114_n01a_rows_table u j n R i h hi (by omega)] at hd
        exact hd
    · intro ht
      exact op114_n01a_table_kill u j n R i h hi (by omega) ht.1 ht.2
  · intro hq
    constructor
    · intro hf
      refine ⟨?_, ?_⟩
      · intro i hi hiJ
        have hq1 : ∀ p, p < 2 * j + 2 → digit3 (op114_bx1_Z (u * 3 ^ j)) p ≠ 2 := hf.1
        have hd := hq1 (j + i) (by omega)
        rw [op114_b2_spine_rows u j i (by omega)] at hd
        exact hd
      · have hd : digit3 (op114_bx1_Z (u * 3 ^ j)) (2 * j + 2) = 2 := hf.2
        rw [op114_b4_row_two_j_two u j] at hd
        exact hd
    · intro ht
      exact op114_n01a_table_nonlinear u j n R h hq ht.1 ht.2

/-! ## 3. The unit table for the units below 27 at chart `j ≥ 2` -/

/-- The table data: for `u < 27`, either `u = 0` (the index `Z_0 = 0` has no digit 2), or `u` is one of the five
`7, 12, 16, 21, 22`, or the four table trits `u · 16` carry a digit 2 (a bounded decision on 27 units and 4 trits).
LABEL: NEW (kernel numerals). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n01a_table_units_data :
    ∀ u < 27, u = 0 ∨ (u = 7 ∨ u = 12 ∨ u = 16 ∨ u = 21 ∨ u = 22) ∨ ¬ (∀ i < 4, digit3 (u * 16) i ≠ 2) := by
  decide

/-- The least trit: if not all four trits of `x` are free of 2, the first 2 among them sits at a trit `i < 4`.
LABEL: NEW (case analysis on four trits). -/
-- LABEL: NEW (case analysis on four trits)
theorem op114_n01a_least_four (x : Nat) (hnc : ¬ (∀ i < 4, digit3 x i ≠ 2)) :
    ∃ i, i < 4 ∧ (∀ i' < i, digit3 x i' ≠ 2) ∧ digit3 x i = 2 := by
  by_cases h0 : digit3 x 0 = 2
  · exact ⟨0, by omega, fun i' hi' => absurd hi' (by omega), h0⟩
  by_cases h1 : digit3 x 1 = 2
  · refine ⟨1, by omega, ?_, h1⟩
    intro i' hi'
    rw [show i' = 0 from by omega]
    exact h0
  by_cases h2 : digit3 x 2 = 2
  · refine ⟨2, by omega, ?_, h2⟩
    intro i' hi'
    rcases (show i' = 0 ∨ i' = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  by_cases h3 : digit3 x 3 = 2
  · refine ⟨3, by omega, ?_, h3⟩
    intro i' hi'
    rcases (show i' = 0 ∨ i' = 1 ∨ i' = 2 by omega) with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  · refine absurd ?_ hnc
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3

/-- THE UNIT TABLE AT CHART `j ≥ 2`: every unit `0 < u < 27` other than `7, 12, 16, 21, 22` has its first digit 2
at a row `j + i` with `i < 4` (the 21 units die in the four spine rows `j .. j+3` of every chart `j ≥ 2`).
LABEL: NEW (op114_n01a_table_units_data + op114_n01a_least_four + op114_n01a_table_kill). -/
-- LABEL: NEW (op114_n01a_table_units_data + op114_n01a_least_four + op114_n01a_table_kill)
theorem op114_n01a_table_units (j : Nat) (hj : 2 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27)
    (h7 : u ≠ 7) (h12 : u ≠ 12) (h16 : u ≠ 16) (h21 : u ≠ 21) (h22 : u ≠ 22) :
    ∃ i, i < 4 ∧ op114_c4_first2 (op114_bx1_Z (u * 3 ^ j)) (j + i) := by
  rcases op114_n01a_table_units_data u hu with h0 | h5 | hnc
  · exact absurd h0 (by omega)
  · rcases h5 with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h7
    · exact absurd rfl h12
    · exact absurd rfl h16
    · exact absurd rfl h21
    · exact absurd rfl h22
  · obtain ⟨i, hi, hq, h2⟩ := op114_n01a_least_four (u * 16) hnc
    exact ⟨i, hi, op114_n01a_table_kill u j 4 16 i (op114_n01a_E_residue_four j hj) hi (by omega) hq h2⟩

/-- The five units `7, 12, 16, 21, 22` are quiet in the four spine rows of every chart `j ≥ 2`.
LABEL: NEW (op114_n01a_table_quiet + op114_n01a_E_residue_four). -/
-- LABEL: NEW (op114_n01a_table_quiet + op114_n01a_E_residue_four)
theorem op114_n01a_table_survivors (j : Nat) (hj : 2 ≤ j) (u : Nat)
    (h : u = 7 ∨ u = 12 ∨ u = 16 ∨ u = 21 ∨ u = 22) :
    sz2QuietBelow (op114_bx1_Z (u * 3 ^ j)) (j + 4) := by
  have hq : ∀ i < 4, digit3 (u * 16) i ≠ 2 := by
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  exact op114_n01a_table_quiet u j 4 16 (op114_n01a_E_residue_four j hj) (by omega) hq

/-- THE SURVIVORS OF THE FOUR SPINE ROWS ARE EXACTLY FIVE: for a unit `0 < u < 27` and `j ≥ 2`, `Z_(u·3^j)` is quiet
below row `j + 4` iff `u ∈ {7, 12, 16, 21, 22}`.
LABEL: NEW (op114_n01a_table_survivors + op114_n01a_table_units). -/
-- LABEL: NEW (op114_n01a_table_survivors + op114_n01a_table_units)
theorem op114_n01a_table_survivors_iff (j : Nat) (hj : 2 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27) :
    sz2QuietBelow (op114_bx1_Z (u * 3 ^ j)) (j + 4) ↔
      u = 7 ∨ u = 12 ∨ u = 16 ∨ u = 21 ∨ u = 22 := by
  constructor
  · intro hq
    by_contra hc
    have h7 : u ≠ 7 := fun hh => hc (Or.inl hh)
    have h12 : u ≠ 12 := fun hh => hc (Or.inr (Or.inl hh))
    have h16 : u ≠ 16 := fun hh => hc (Or.inr (Or.inr (Or.inl hh)))
    have h21 : u ≠ 21 := fun hh => hc (Or.inr (Or.inr (Or.inr (Or.inl hh))))
    have h22 : u ≠ 22 := fun hh => hc (Or.inr (Or.inr (Or.inr (Or.inr hh))))
    obtain ⟨i, hi, hf⟩ := op114_n01a_table_units j hj u hu0 hu h7 h12 h16 h21 h22
    have hq1 : ∀ p, p < j + 4 → digit3 (op114_bx1_Z (u * 3 ^ j)) p ≠ 2 := hq
    exact hq1 (j + i) (by omega) hf.2
  · intro h
    exact op114_n01a_table_survivors j hj u h

/-! ## 4. The families -/

/-- DEATH ROW, family `u = 4`: the first digit 2 of `Z_(4·3^j)` is at row `j + 3` at every chart `j ≥ 2`
(trits `0 .. 3` of `4 · 16 = 64` are `1, 0, 1, 2`).
LABEL: NEW (op114_n01a_table_kill). -/
-- LABEL: NEW (op114_n01a_table_kill)
theorem op114_n01a_family_four (j : Nat) (hj : 2 ≤ j) :
    op114_c4_first2 (op114_bx1_Z (4 * 3 ^ j)) (j + 3) :=
  op114_n01a_table_kill 4 j 4 16 3 (op114_n01a_E_residue_four j hj) (by omega) (by omega)
    (by decide) (by decide)

/-- DEATH ROW, family `u = 12`: the first digit 2 of `Z_(12·3^j)` is at row `j + 4` for every `j ≥ 1`
(`12 · 3^j = 4 · 3^(j+1)`: the family 4 at chart `j + 1`).
LABEL: NEW (op114_n01a_family_four). -/
-- LABEL: NEW (op114_n01a_family_four)
theorem op114_n01a_family_twelve (j : Nat) (hj : 1 ≤ j) :
    op114_c4_first2 (op114_bx1_Z (12 * 3 ^ j)) (j + 4) := by
  have heq : 12 * 3 ^ j = 4 * 3 ^ (j + 1) := by
    rw [show (12 : Nat) = 4 * 3 from rfl, Nat.mul_assoc, ← Nat.pow_succ']
  have hf := op114_n01a_family_four (j + 1) (by omega)
  rw [show j + 4 = (j + 1) + 3 from by omega, heq]
  exact hf

/-- DEATH ROW, family `u = 13`: the first digit 2 of `Z_(13·3^j)` is at row `j + 2` at every chart `j ≥ 2`
(trits `0 .. 2` of `13 · 16 = 208` are `1, 0, 2`).
LABEL: NEW (op114_n01a_table_kill). -/
-- LABEL: NEW (op114_n01a_table_kill)
theorem op114_n01a_family_thirteen (j : Nat) (hj : 2 ≤ j) :
    op114_c4_first2 (op114_bx1_Z (13 * 3 ^ j)) (j + 2) :=
  op114_n01a_table_kill 13 j 4 16 2 (op114_n01a_E_residue_four j hj) (by omega) (by omega)
    (by decide) (by decide)

/-- DEATH ROW, family `u = 16`: the first digit 2 of `Z_(16·3^j)` is at row `j + 4` at every chart `j ≥ 3`
(trits `0 .. 4` of `16 · 178 = 2848` are `1, 1, 1, 0, 2`).
LABEL: NEW (op114_n01a_table_kill). -/
-- LABEL: NEW (op114_n01a_table_kill)
theorem op114_n01a_family_sixteen (j : Nat) (hj : 3 ≤ j) :
    op114_c4_first2 (op114_bx1_Z (16 * 3 ^ j)) (j + 4) :=
  op114_n01a_table_kill 16 j 5 178 4 (op114_n01a_E_residue_five j hj) (by omega) (by omega)
    (by decide) (by decide)

/-- THE FAMILY `u = 7` AT THE FIRST NONLINEAR ROW: the row `2j+2` criterion of B4 reduces to one trit —
`(trit (j+2) of 7·E_j + C(7,2)) % 3 = 2` iff `trit (j+2) of 7·E_j = 2` (`C(7,2) = 21 ≡ 0 (mod 3)`: `7 ≡ 1 (mod 3)`).
LABEL: NEW (op114_b4_row_two_j_two + op114_b4_row_two_j_two_linear). -/
-- LABEL: NEW (op114_b4_row_two_j_two + op114_b4_row_two_j_two_linear)
theorem op114_n01a_seven_row_criterion (j : Nat) :
    (digit3 (7 * op114_b2_E j) (j + 2) + op114_a2_choose 7 2) % 3 = 2 ↔
      digit3 (7 * op114_b2_E j) (j + 2) = 2 := by
  have h1 := op114_b4_row_two_j_two 7 j
  have h2 := op114_b4_row_two_j_two_linear 7 j (Or.inr (by decide))
  constructor
  · intro h
    rw [← h1, h2] at h
    exact h
  · intro h
    rw [← h1, h2, h]

/-- THE FAMILY `u = 7`, EXACT CRITERION AT ROW `2j+2` (chart `j ≥ 2`): `7 · 16 = 112` has trits `1, 1, 0, 1`, so
`Z_(7·3^j)` is quiet below row `j + 4`, and its first digit 2 is at row `2j+2` iff the trits `4 .. j+1` of `7·E_j`
are not 2 and trit `j+2` of `7·E_j` is 2.
LABEL: NEW (op114_n01a_unit_table + op114_n01a_seven_row_criterion). -/
-- LABEL: NEW (op114_n01a_unit_table + op114_n01a_seven_row_criterion)
theorem op114_n01a_seven_first_two (j : Nat) (hj : 2 ≤ j) :
    op114_c4_first2 (op114_bx1_Z (7 * 3 ^ j)) (2 * j + 2) ↔
      ((∀ q, 4 ≤ q → q < j + 2 → digit3 (7 * op114_b2_E j) q ≠ 2) ∧
        digit3 (7 * op114_b2_E j) (j + 2) = 2) := by
  have hq : ∀ i < 4, digit3 (7 * 16) i ≠ 2 := by decide
  have ht := (op114_n01a_unit_table 7 j 4 16 (op114_n01a_E_residue_four j hj) (by omega)).2 hq
  constructor
  · intro hf
    obtain ⟨h1, h2⟩ := ht.mp hf
    exact ⟨h1, (op114_n01a_seven_row_criterion j).mp h2⟩
  · intro ⟨h1, h2⟩
    exact ht.mpr ⟨h1, (op114_n01a_seven_row_criterion j).mpr h2⟩

/-- The residue `7 · E_2 ≡ 193 (mod 243)`: trits `0 .. 4` of `7 · E_2` are `1, 1, 0, 1, 2`.
LABEL: NEW (kernel numeral). -/
-- LABEL: NEW (kernel numeral)
theorem op114_n01a_seven_residue_two : 7 * op114_b2_E 2 % 3 ^ 5 = 193 % 3 ^ 5 := by
  unfold op114_b2_E
  decide

/-- The residue `7 · E_3 ≡ 31 (mod 729)`: trits `0 .. 5` of `7 · E_3` are `1, 1, 0, 1, 0, 0`.
LABEL: NEW (kernel numeral). -/
-- LABEL: NEW (kernel numeral)
theorem op114_n01a_seven_residue_three : 7 * op114_b2_E 3 % 3 ^ 6 = 31 % 3 ^ 6 := by
  unfold op114_b2_E
  decide

/-- The residue `7 · E_4 ≡ 1732 (mod 2187)`: trits `0 .. 6` of `7 · E_4` are `1, 1, 0, 1, 0, 1, 2`.  Read through
B2's limit form `E_4 = (4 ^ 243 − 1) / 729` with `4 ^ 243 = (4 ^ 27) ^ 9` (the recursion `Z_81` is too deep for the
kernel decision at the default recursion depth; this form decides at depth 36).
LABEL: NEW (op114_b2_E_limit + Nat.pow_mul + kernel numeral). -/
-- LABEL: NEW (op114_b2_E_limit + Nat.pow_mul + kernel numeral)
theorem op114_n01a_seven_residue_four : 7 * op114_b2_E 4 % 3 ^ 7 = 1732 % 3 ^ 7 := by
  rw [op114_b2_E_limit 4, show (3 : Nat) ^ (4 + 1) = 243 from by decide,
    show (3 : Nat) ^ (4 + 2) = 729 from by decide,
    show (4 : Nat) ^ 243 = (4 ^ 27) ^ 9 from by
      rw [show (243 : Nat) = 27 * 9 from by decide, Nat.pow_mul]]
  decide

/-- FAMILY `u = 7`, CHART 2: the first digit 2 of `Z_(7·9)` is at row `6 = 2·2 + 2` (trit 4 of `7 · E_2` is 2).
LABEL: NEW (op114_n01a_seven_first_two + op114_n01a_seven_residue_two). -/
-- LABEL: NEW (op114_n01a_seven_first_two + op114_n01a_seven_residue_two)
theorem op114_n01a_seven_first_two_two : op114_c4_first2 (op114_bx1_Z (7 * 3 ^ 2)) 6 := by
  have hres := op114_n01a_seven_residue_two
  have hq : ∀ q, 4 ≤ q → q < 2 + 2 → digit3 (7 * op114_b2_E 2) q ≠ 2 := by
    intro q h4 h2
    exact absurd h4 (by omega)
  have h2 : digit3 (7 * op114_b2_E 2) (2 + 2) = 2 := by
    rw [my49_digit3_congr (7 * op114_b2_E 2) 193 5 (2 + 2) hres (by omega)]
    decide
  exact (op114_n01a_seven_first_two 2 (by omega)).mpr ⟨hq, h2⟩

/-- FAMILY `u = 7`, CHART 3: `Z_(7·27)` is quiet below row `9` — through the first nonlinear row `8 = 2·3 + 2`
(trits 4 and 5 of `7 · E_3` are `0, 0`): the death row `2j+2` FAILS at chart 3 (the first 2 is at row 19).
LABEL: NEW (op114_n01a_quiet_through + op114_n01a_seven_row_criterion + op114_n01a_seven_residue_three). -/
-- LABEL: NEW (op114_n01a_quiet_through + op114_n01a_seven_row_criterion + op114_n01a_seven_residue_three)
theorem op114_n01a_seven_quiet_three : sz2QuietBelow (op114_bx1_Z (7 * 3 ^ 3)) 9 := by
  have hres := op114_n01a_seven_residue_three
  have hd : ∀ q < 6, digit3 31 q ≠ 2 := by decide
  have hq : ∀ q < 3 + 2, digit3 (7 * op114_b2_E 3) q ≠ 2 := by
    intro q hq'
    rw [my49_digit3_congr (7 * op114_b2_E 3) 31 6 q hres (by omega)]
    exact hd q (by omega)
  have h5 : digit3 (7 * op114_b2_E 3) (3 + 2) ≠ 2 := by
    rw [my49_digit3_congr (7 * op114_b2_E 3) 31 6 (3 + 2) hres (by omega)]
    exact hd (3 + 2) (by omega)
  have h2 : (digit3 (7 * op114_b2_E 3) (3 + 2) + op114_a2_choose 7 2) % 3 ≠ 2 :=
    fun hh => h5 ((op114_n01a_seven_row_criterion 3).mp hh)
  exact op114_n01a_quiet_through 7 3 hq h2

/-- FAMILY `u = 7`, CHART 4: the first digit 2 of `Z_(7·81)` is at row `10 = 2·4 + 2` (trits 4, 5 of `7 · E_4` are
`0, 1` and trit 6 is 2).
LABEL: NEW (op114_n01a_seven_first_two + op114_n01a_seven_residue_four). -/
-- LABEL: NEW (op114_n01a_seven_first_two + op114_n01a_seven_residue_four)
theorem op114_n01a_seven_first_two_four : op114_c4_first2 (op114_bx1_Z (7 * 3 ^ 4)) 10 := by
  have hres := op114_n01a_seven_residue_four
  have hd : ∀ q < 6, digit3 1732 q ≠ 2 := by decide
  have hq : ∀ q, 4 ≤ q → q < 4 + 2 → digit3 (7 * op114_b2_E 4) q ≠ 2 := by
    intro q h4 hq'
    rw [my49_digit3_congr (7 * op114_b2_E 4) 1732 7 q hres (by omega)]
    exact hd q (by omega)
  have h2 : digit3 (7 * op114_b2_E 4) (4 + 2) = 2 := by
    rw [my49_digit3_congr (7 * op114_b2_E 4) 1732 7 (4 + 2) hres (by omega)]
    decide
  exact (op114_n01a_seven_first_two 4 (by omega)).mpr ⟨hq, h2⟩

/-! ## 5. The target instances -/

/-- A first digit 2 of `Z_m` at any row gives a digit 2 of `4 ^ (3m)`: the bridge from the first-2 predicate to the
target instance.
LABEL: NEW (monolith `hasTernaryTwo_of_digit` + BX1 `op114_bx1_has_two_zero_iff`). -/
-- LABEL: NEW (monolith hasTernaryTwo_of_digit + BX1 op114_bx1_has_two_zero_iff)
theorem op114_n01a_target_of_first_two (m r : Nat) (h : op114_c4_first2 (op114_bx1_Z m) r) :
    hasTernaryTwo (4 ^ (3 * m)) = true :=
  (op114_bx1_has_two_zero_iff m).2 (hasTernaryTwo_of_digit _ r h.2)

/-- The target instances of the unit table: `4 ^ (3 · (u · 3^j))` has a ternary digit 2 for every unit
`0 < u < 27` other than `7, 12, 16, 21, 22`, at every chart `j ≥ 2`.
LABEL: NEW (op114_n01a_table_units + op114_n01a_target_of_first_two). -/
-- LABEL: NEW (op114_n01a_table_units + op114_n01a_target_of_first_two)
theorem op114_n01a_target_units (j : Nat) (hj : 2 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27)
    (h7 : u ≠ 7) (h12 : u ≠ 12) (h16 : u ≠ 16) (h21 : u ≠ 21) (h22 : u ≠ 22) :
    hasTernaryTwo (4 ^ (3 * (u * 3 ^ j))) = true := by
  obtain ⟨i, hi, hf⟩ := op114_n01a_table_units j hj u hu0 hu h7 h12 h16 h21 h22
  exact op114_n01a_target_of_first_two (u * 3 ^ j) (j + i) hf

/-- The target instance of the family `u = 4`: `4 ^ (3 · 4 · 3^j)` has a ternary digit 2 for every `j ≥ 2`.
LABEL: NEW (op114_n01a_family_four + op114_n01a_target_of_first_two). -/
-- LABEL: NEW (op114_n01a_family_four + op114_n01a_target_of_first_two)
theorem op114_n01a_target_four (j : Nat) (hj : 2 ≤ j) : hasTernaryTwo (4 ^ (3 * (4 * 3 ^ j))) = true :=
  op114_n01a_target_of_first_two (4 * 3 ^ j) (j + 3) (op114_n01a_family_four j hj)

/-- The target instance of the family `u = 12`: `4 ^ (3 · 12 · 3^j)` has a ternary digit 2 for every `j ≥ 1`.
LABEL: NEW (op114_n01a_family_twelve + op114_n01a_target_of_first_two). -/
-- LABEL: NEW (op114_n01a_family_twelve + op114_n01a_target_of_first_two)
theorem op114_n01a_target_twelve (j : Nat) (hj : 1 ≤ j) : hasTernaryTwo (4 ^ (3 * (12 * 3 ^ j))) = true :=
  op114_n01a_target_of_first_two (12 * 3 ^ j) (j + 4) (op114_n01a_family_twelve j hj)

/-- The target instance of the family `u = 13`: `4 ^ (3 · 13 · 3^j)` has a ternary digit 2 for every `j ≥ 2`.
LABEL: NEW (op114_n01a_family_thirteen + op114_n01a_target_of_first_two). -/
-- LABEL: NEW (op114_n01a_family_thirteen + op114_n01a_target_of_first_two)
theorem op114_n01a_target_thirteen (j : Nat) (hj : 2 ≤ j) : hasTernaryTwo (4 ^ (3 * (13 * 3 ^ j))) = true :=
  op114_n01a_target_of_first_two (13 * 3 ^ j) (j + 2) (op114_n01a_family_thirteen j hj)

/-- The target instance of the family `u = 16`: `4 ^ (3 · 16 · 3^j)` has a ternary digit 2 for every `j ≥ 3`.
LABEL: NEW (op114_n01a_family_sixteen + op114_n01a_target_of_first_two). -/
-- LABEL: NEW (op114_n01a_family_sixteen + op114_n01a_target_of_first_two)
theorem op114_n01a_target_sixteen (j : Nat) (hj : 3 ≤ j) : hasTernaryTwo (4 ^ (3 * (16 * 3 ^ j))) = true :=
  op114_n01a_target_of_first_two (16 * 3 ^ j) (j + 4) (op114_n01a_family_sixteen j hj)

/-- The target instance of the family `u = 7` at chart 2: `4 ^ (3 · 7 · 9)` has a ternary digit 2.
LABEL: NEW (op114_n01a_seven_first_two_two + op114_n01a_target_of_first_two). -/
-- LABEL: NEW (op114_n01a_seven_first_two_two + op114_n01a_target_of_first_two)
theorem op114_n01a_target_seven_two : hasTernaryTwo (4 ^ (3 * (7 * 3 ^ 2))) = true :=
  op114_n01a_target_of_first_two (7 * 3 ^ 2) 6 op114_n01a_seven_first_two_two

/-- The target instance of the family `u = 7` at chart 4: `4 ^ (3 · 7 · 81)` has a ternary digit 2.
LABEL: NEW (op114_n01a_seven_first_two_four + op114_n01a_target_of_first_two). -/
-- LABEL: NEW (op114_n01a_seven_first_two_four + op114_n01a_target_of_first_two)
theorem op114_n01a_target_seven_four : hasTernaryTwo (4 ^ (3 * (7 * 3 ^ 4))) = true :=
  op114_n01a_target_of_first_two (7 * 3 ^ 4) 10 op114_n01a_seven_first_two_four

#print axioms op114_n01a_E_two
#print axioms op114_n01a_E_two_residue
#print axioms op114_n01a_E_residue_four
#print axioms op114_n01a_E_three_residue
#print axioms op114_n01a_E_residue_five
#print axioms op114_n01a_E_digits_four
#print axioms op114_n01a_E_digit_five
#print axioms op114_n01a_transfer
#print axioms op114_n01a_rows_table
#print axioms op114_n01a_table_kill
#print axioms op114_n01a_table_quiet
#print axioms op114_n01a_table_nonlinear
#print axioms op114_n01a_quiet_through
#print axioms op114_n01a_unit_table
#print axioms op114_n01a_table_units_data
#print axioms op114_n01a_least_four
#print axioms op114_n01a_table_units
#print axioms op114_n01a_table_survivors
#print axioms op114_n01a_table_survivors_iff
#print axioms op114_n01a_family_four
#print axioms op114_n01a_family_twelve
#print axioms op114_n01a_family_thirteen
#print axioms op114_n01a_family_sixteen
#print axioms op114_n01a_seven_row_criterion
#print axioms op114_n01a_seven_first_two
#print axioms op114_n01a_seven_residue_two
#print axioms op114_n01a_seven_residue_three
#print axioms op114_n01a_seven_residue_four
#print axioms op114_n01a_seven_first_two_two
#print axioms op114_n01a_seven_quiet_three
#print axioms op114_n01a_seven_first_two_four
#print axioms op114_n01a_target_of_first_two
#print axioms op114_n01a_target_units
#print axioms op114_n01a_target_four
#print axioms op114_n01a_target_twelve
#print axioms op114_n01a_target_thirteen
#print axioms op114_n01a_target_sixteen
#print axioms op114_n01a_target_seven_two
#print axioms op114_n01a_target_seven_four
