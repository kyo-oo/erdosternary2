-- Operation 114, seat N04D (round 4: the unit table of the SECOND tree, the sheet `4 · Z`): survivor units,
-- unit families, death rows and target instances of statement (B) on the charts `u · 3^j`.
-- Repository mathematics only (GST framework): the repunit state `Z_m` of BX1RepunitReductionLaw
-- (`op114_bx1_Z`, `op114_bx1_rows_one`, `op114_bx1_has_two_one_iff`, `op114_bx1_has_two_of_digit`), the chart
-- unit `E_j = Z_(3^j) / 3^j` of B2SpineLaw (`op114_b2_E`, `op114_b2_E_stable`, `op114_b2_E_rec`,
-- `op114_b2_E_limit`, `op114_b2_E_mod_three`), the zone law of the second tree of N01DBTreeZoneLaw
-- (`op114_n01d_rows_zero`, `op114_n01d_spine_rows`, `op114_n01d_death_row`, `op114_n01d_row_two_j_two`,
-- `op114_n01d_death_row_two_j_two`, `op114_n01d_four_zone_rows`, `op114_n01d_four_T_two`), the residue laws of the
-- chart unit of N01AZoneFamiliesLaw (`op114_n01a_E_two`, `op114_n01a_E_residue_four`, `op114_n01a_E_residue_five`)
-- and its first-tree instances (`op114_n01a_target_units`), the coefficient `op114_a2_choose` of A2BinomialLaw,
-- the digit congruence `my49_digit3_congr` of MY49QuietTilingLaw, the truncated quietness `sz2QuietBelow` of
-- SZ2QuietPassLaw, the first-2 predicate `op114_c4_first2` of C4MinusHalfLaw (reused, not redefined).
-- N01A proves the unit table of the FIRST tree (`Z_(u·3^j)`: the trits of `u · R`).  This file is its mirror on the
-- sheet `4 · Z_(u·3^j)` (the trits of `4 · u · R`), which is statement (B) on the chart: `op114_bx1_B : ∀ m, 2 ≤ m →
-- hasTernaryTwo (4 * Z m) = true`, read through BX1 `op114_bx1_rows_one` on the powers `4 ^ (3m+1)`.
-- Tactics: exact, refine, obtain, rcases, intro, rw, by_cases, subst, omega, ring, decide on closed numerals
-- (tables of at most 81 residues and 7 trits; the residues `E_2 % 243`, `E_3 % 729`, `E_4 % 2187` with
-- `4 ^ 243 = (4 ^ 27) ^ 9`; the order-2 zone of the sheet at the charts `j = 2` and `j = 4`).  No exponent above
-- 256 is decided.  No sorry / admit / axiom / native_decide / set_option.
-- Every theorem is preceded by a `-- LABEL: NEW (...)` line naming what it combines.
--
-- CALCULATION (scripts/swarm/calc/N04DSecondTreeUnitsLaw.py, python3 -I, all checks pass):
--   `E_j = (4^(3^(j+1)) − 1) / 3^(j+2)`;  `E_j % 81 = 16` (j ≥ 2), `E_j % 243 = 178` (j ≥ 3),
--   `E_j % 729 = 664` (j ≥ 4), `E_j % 2187 = 664` (j ≥ 5);  the boundary residues (one level above the spine of
--   the boundary chart): `E_2 % 243 = 97`, `E_3 % 729 = 421`, `E_4 % 2187 = 2122`;  `E_5 % 2187 = (2122 + 729) % 2187`
--   through the recursion `E_5 = E_4 + E_4^2 · 3^6 + E_4^3 · 3^11`.
--   THE UNIT TABLE OF THE SECOND TREE — trits 0..3 of `4 · u · 16` for `u < 27` (chart `j ≥ 2`):
--     u :   1     2     3     4     5     6     7     8     9    10    11    12    13
--          1012  2021  0101  1110  2122  0202  1211  2220  0010  1022  2002  0111  1120
--     u :  14    15    16    17    18    19    20    21    22    23    24    25    26
--          2100  0212  1221  2201  0020  1000  2012  0121  1101  2110  0222  1202  2211
--   units `0 < u < 27` quiet in the four trits: 3, 4, 9, 12, 19, 22 (the survivors of the four spine rows at
--   every chart `j ≥ 2`);  first 2 at trit 0: u ≡ 2 (mod 3);  the other 20 units die in the rows `j .. j+3`.
--   REFUTATION RECORDED: the survivors are NOT the seven classes `0, 3, 4, 9, 12, 19, 22 (mod 81)`.  The quiet
--   4-trit numbers are the sixteen numbers with trits in {0, 1}, and `u ↦ 4 · u · 16` is a bijection mod 81, so
--   there are exactly 16 survivor classes mod 81: 0, 3, 4, 9, 12, 19, 22, 27, 28, 31, 36, 46, 55, 57, 66, 76; the
--   classes with a representative below 27 are 0, 3, 4, 9, 12, 19, 22.  (`u = 0` is quiet as well: `Z_0 = 0`.)
--   SURVIVORS at the chart j (units `0 < u < 27` with `4 · u · E_j` quiet below trit `j + 2`):
--     j = 2: 3, 4, 9, 12, 19, 22;   j = 3: 9, 12, 22;   j = 4: 22;   j ≥ 5: none.
--   As classes: 16 classes mod 81 (j ≥ 2), 32 mod 243 (j ≥ 3), 64 mod 729 (j ≥ 4), 128 mod 2187 (j ≥ 5).
--   DEATH ROW of `4 · Z_(u · 3^j)` (first row with digit 2) for `u < 27`, `j = 2 .. 7`:
--      u \ j    2    3    4    5    6    7          regular death rows of the survivors:
--       1 :     5    6    7    8    9   10            u = 3  : row j + 4 for j ≥ 2 (j = 2: the first nonlinear row 6)
--       2 :     2    3    4    5    6    7            u = 4  : row j + 4 for j ≥ 3 (N01D);  j = 2: row 7
--       3 :     6    7    8    9   10   11            u = 9  : row j + 5 for j ≥ 3 (j = 3: the first nonlinear row 8)
--       4 :     7    7    8    9   10   11            u = 12 : row j + 5 for j ≥ 4 (N01D);  j = 3: row 8;  j = 2: row 7
--       5 :     2    3    4    5    6    7            u = 19 : row j + 4 for j ≥ 3;  j = 2: row 8
--       6 :     3    4    5    6    7    8            u = 22 : row j + 6 for j ≥ 5;  j = 4: row 12;  j = 3: row 8;  j = 2: row 8
--       7 :     3    4    5    6    7    8          REFUTATION RECORDED: the plan's guess "u = 12 dies at row j + 4 for
--       8 :     2    3    4    5    6    7          j ≥ 1" is false — the death rows of u = 12 are 4, 7, 7, 8, 9, 10,
--       9 :     7    8    9   10   11   12          11, 12 for j = 0 .. 7, i.e. row j + 5 for j ≥ 3 (rows 7, 7 at j = 1, 2).
--      10 :     4    5    6    7    8    9          The families (trits read from trit 0 upward): `12 · 178 ≡ 192
--      11 :     2    3    4    5    6    7          (mod 243)`, trits `0 .. 4` = 0, 1, 0, 1, 2 (u = 3);  `36 · 664 ≡ 576
--      12 :     7    8    9   10   11   12          (mod 729)`, trits `0 .. 5` = 0, 0, 1, 0, 1, 2 (u = 9);  `76 · 178 ≡ 163
--      13 :     4    5    6    7    8    9          (mod 243)`, trits `0 .. 4` = 1, 0, 0, 0, 2 (u = 19);  `88 · 664 ≡ 1570
--      14 :     2    3    4    5    6    7          (mod 2187)`, trits `0 .. 6` = 1, 1, 0, 1, 1, 0, 2 (u = 22): the first 2
--      15 :     3    4    5    6    7    8          at trits 4, 5, 4, 6.  The first nonlinear row of the survivors:
--      16 :     3    4    5    6    7    8          `C(u,2) ≡ 0 (mod 3)` for u = 3, 4, 9, 12, 19, 22, so row `2j+2` is
--      17 :     2    3    4    5    6    7          trit `j+2` of `4 · u · E_j`; it is 2 for (u, j) = (3, 2), (9, 3),
--      18 :     2    3    4    5    6    7          (12, 3), (22, 3).  The order-2 zone of the sheet, `4 · T(u, j, 2, E_j) =
--      19 :     8    7    8    9   10   11          3^j · (4 · u · E_j) + 4 · C(u,2) · E_j^2 · 3^(2j+2)`, gives the rows
--      20 :     2    3    4    5    6    7          above it: at j = 2 rows 6..9 read 1202 (u = 4), 1221 (9), 0200 (12),
--      21 :     2    3    4    5    6    7          1021 (19), 0120 (22); at j = 4 rows 10..14 read 11202 (u = 22).
--      22 :     8    8   12   11   12   13          Every unit `0 < u < 27` dies at every chart `j ≥ 2` in the second
--      23 :     2    3    4    5    6    7          tree (verified j = 2 .. 7): the table kills at rows `j + i`, the
--      24 :     3    4    5    6    7    8          families at rows `j + 4`, `j + 5`, `j + 6`, the boundary rows 6, 7,
--      25 :     3    4    5    6    7    8          7, 7, 8, 8 (j = 2), 8, 8, 8 (j = 3), 12 (j = 4).  Hence
--      26 :     2    3    4    5    6    7          `hasTernaryTwo (4 * Z (u * 3^j)) = true` (statement (B) on the chart)
--                                                    and `hasTernaryTwo (4 ^ (3 * (u * 3^j) + 1)) = true` for all
--                                                    `j ≥ 2`, `0 < u < 27`.  Both trees: the units outside
--                                                    3, 4, 7, 9, 12, 16, 19, 21, 22 die at every chart `j ≥ 2` in
--                                                    the first tree too (N01A), so `4 ^ (3m)` and `4 ^ (3m+1)` both
--                                                    have a digit 2 for `m = u · 3^j`.
--
-- DUPLICATE CHECK (branch head f175c150; `bash $S/dupcheck.sh "<regex>"`; digests grepped; N01A, N01D, N01C read):
--   "four_.*table|second.*unit|four_Z.*units|target.*four"  ->  N01B `op114_n01b_target_of_row_three_j_four`, N01A
--       `op114_n01a_target_four`, `op114_n01a_target_seven_four`, N01D `op114_n01d_target_four`, O2
--       `op114_o2_climb_pays_target`, SZ1 `sz1_climb_to_target`, monolith `gst_navigation_constant_four_mod243_stableS`:
--       no unit table of the sheet.
--   "unit_table|survivors|table_units|table_kill|table_quiet|rows_table|_transfer\b|dichotomy|least"  ->  N01A
--       `op114_n01a_transfer`, `_rows_table`, `_table_kill`, `_table_quiet`, `_unit_table`, `_table_units_data`,
--       `_least_four`, `_table_units`, `_table_survivors`, `_table_survivors_iff` (the FIRST tree: rows of
--       `Z_(u·3^j)` from the trits of `u · R`); N3 `op114_n3_least_of_exists` and MX3 `mx3_least` (least elements of
--       a predicate); N02A `op114_n02a_survivors_one_four`, N03D `op114_n03d_survivors_three*` (survivor lists of the
--       Ω parent orbit, another object).
--   "E_residue|E_stable|3 \^ 6|3 \^ 7|2187"  ->  B2 `op114_b2_E_residue_two` (mod 9), N01A `op114_n01a_E_residue_four`
--       (`E_j % 3^4`, j ≥ 2), `op114_n01a_E_residue_five` (`E_j % 3^5`, j ≥ 3), N01D `op114_n01d_E_stable_one/_three`;
--       the tailF residues `four_pow_*_mod2187` (powers of 4).  No residue of `E_j` above `3^5` on the branch.
--   "family_"  ->  N01A `op114_n01a_family_four/_twelve/_thirteen/_sixteen` (first tree), N01D
--       `op114_n01d_death_row_seven/_thirteen/_four/_twelve/_twelve_three` (second tree, units 4, 7, 12, 13).
--   "zone_two|zone_four|four_zone_rows|order_two_zone"  ->  N01D `op114_n01d_four_zone_rows` (the zone law itself;
--       no row of it is evaluated at a chart).
--   "both_trees|all_units|class_kill|table_mod|u % 81" and "op114_n04"  ->  no hit.
--   Nearest existing statements: N01A `op114_n01a_table_units (j ≥ 2) (0 < u < 27) (u ≠ 7, 12, 16, 21, 22) :
--     ∃ i < 4, first2 (Z_(u·3^j)) (j+i)` and `op114_n01a_table_survivors_iff` (first tree, five survivors); N01D
--     `op114_n01d_death_row (u j D) (hD : D < j+2) (hq : ∀ q < D, digit3 (4·u·E_j) q ≠ 2) (h2 : digit3 (4·u·E_j) D = 2)`
--     (the death row of the sheet from the trits of `4·u·E_j` — hypotheses on the chart unit, no table); N01D
--     `op114_n01d_socket_four / _twelve` and their death rows (units 4 and 12 at the charts `j ≥ 3`, `j ≥ 4`); N01C
--     `op114_n01c_socket_B` (the B-socket, an unproved input) and `op114_n01c_B_death_row` (death row from a B-socket
--     trit).
--   Why every theorem below is new: the table laws of the sheet (transfer, rows, kill, quiet, survivor iff, first-2
--   iff, first nonlinear row, dichotomy) hold for the sheet `4 · Z_(u·3^j)` with the table `4 · u · R` — N01A's are
--   the first tree with the table `u · R` and N01D's death row takes the trits of `4·u·E_j` itself as hypotheses;
--   the residues `E_j % 3^6 = 664` (j ≥ 4) and `E_j % 3^7 = 664` (j ≥ 5) and the boundary residues are not on the
--   branch; the unit tables of the second tree (six survivors `3, 4, 9, 12, 19, 22` at `j ≥ 2`; `9, 12, 22` at
--   `j ≥ 3`; `22` at `j ≥ 4`; none at `j ≥ 5`), the 16 survivor classes mod 81 and the kill of every other natural,
--   the families `u = 3, 9, 19, 22`, the death rows of the survivors at the boundary charts (rows 6, 7, 8, 12) and
--   the unit theorem of the second tree (every unit `0 < u < 27` dies at every chart `j ≥ 2`) are in no file.
--
-- CONTENTS:
--   §1 THE RESIDUES of the chart unit for the second-tree tables: `E_2 % 3^5 = 97`, `E_3 % 3^6 = 421`,
--      `E_4 % 2187 = 2122`, `E_4 % 729 = 664`, `E_j % 3^6 = 664` (j ≥ 4), `E_5 % 2187 = 664` (recursion),
--      `E_j % 3^7 = 664` (j ≥ 5)
--   §2 THE TABLE LAW OF THE SECOND TREE: transfer, table rows, table kill, table quiet, survivor iff, first-2 iff at
--      the spine rows, the first nonlinear row iff, the least trit, the dichotomy (quiet through the spine rows of
--      the table, or dead inside them)
--   §3 THE UNIT TABLES: the kernel-decided tables `4 · u · R` for `u < 27` at the levels 4, 5, 6, 7 and the 16
--      classes mod 81; the survivors of the spine rows at the charts `j ≥ 2, 3, 4, 5`; the kills; the classes mod 81
--   §4 THE FAMILIES of the second tree (`u = 3, 9, 19, 22`) and the death rows of the survivors at the boundary
--      charts (the order-2 zone of the sheet at `j = 2`, `j = 4`)
--   §5 THE TARGET INSTANCES: statement (B) and `4 ^ (3m+1)` on the charts; the unit theorem of the second tree;
--      the classes mod 81; both trees together
-- NOT IN THIS FILE: the units `u ≥ 27` at the levels 5, 6, 7 as explicit class lists (the transfer law reads them off
-- `4 · u · 178`, `4 · u · 664`), the death rows of the survivor CLASSES `u ≡ 27, 28, 31, 36, 46, 55, 57, 66, 76, 0
-- (mod 81)` beyond the four spine rows, the charts `j = 0, 1`, indices that are not a multiple of `3^j`.
-- THE TARGET (every `4^K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE: statement (B) is proved here only on
-- the indices `u · 3^j` with `j ≥ 2` and `0 < u < 27` (and on the classes mod 81 outside the sixteen survivors);
-- the B-socket `op114_n01c_socket_B` (every unit has a trit `q` with trit `q` of `4 · u · E_q` equal to 2) and
-- statement (B) on the remaining indices remain.
import ErdosTernary2
import MY49QuietTilingLaw
import BX1RepunitReductionLaw
import A2BinomialLaw
import B2SpineLaw
import B4ZoneLaw
import SZ2QuietPassLaw
import C4MinusHalfLaw
import N01AZoneFamiliesLaw
import N01DBTreeZoneLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 1. The residues of the chart unit for the tables of the second tree -/

/-- The boundary residue of the chart 2: `E_2 ≡ 97 (mod 243)`, so trit 4 of `E_2` is 1 (at the charts `j ≥ 3`
trit 4 of `E_j` is 2: `E_j ≡ 178 (mod 243)`).
LABEL: NEW (kernel numeral). -/
-- LABEL: NEW (kernel numeral)
theorem op114_n04d_E_two_residue_five : op114_b2_E 2 % 3 ^ 5 = 97 % 3 ^ 5 := by
  unfold op114_b2_E
  decide

/-- The boundary residue of the chart 3: `E_3 ≡ 421 (mod 729)`, so trit 5 of `E_3` is 1.
LABEL: NEW (kernel numeral). -/
-- LABEL: NEW (kernel numeral)
theorem op114_n04d_E_three_residue_six : op114_b2_E 3 % 3 ^ 6 = 421 % 3 ^ 6 := by
  unfold op114_b2_E
  decide

/-- The residue of the chart 4 one level above its spine: `E_4 ≡ 2122 (mod 2187)` (trits `0 .. 6` of `E_4` are
`1, 2, 1, 0, 2, 2, 2` from trit 0 upward).  Read through B2's limit form `E_4 = (4 ^ 243 − 1) / 729` with
`4 ^ 243 = (4 ^ 27) ^ 9` (the form N01A decides).
LABEL: NEW (op114_b2_E_limit + Nat.pow_mul + kernel numeral). -/
-- LABEL: NEW (op114_b2_E_limit + Nat.pow_mul + kernel numeral)
theorem op114_n04d_E_four_residue_seven : op114_b2_E 4 % 2187 = 2122 % 2187 := by
  rw [op114_b2_E_limit 4, show (3 : Nat) ^ (4 + 1) = 243 from by decide,
    show (3 : Nat) ^ (4 + 2) = 729 from by decide,
    show (4 : Nat) ^ 243 = (4 ^ 27) ^ 9 from by
      rw [show (243 : Nat) = 27 * 9 from by decide, Nat.pow_mul]]
  decide

/-- The residue `E_4 ≡ 664 (mod 729)`: trits `0 .. 5` of `E_4` are `1, 2, 1, 0, 2, 2`.
LABEL: NEW (op114_n04d_E_four_residue_seven + Nat.mod_mod_of_dvd). -/
-- LABEL: NEW (op114_n04d_E_four_residue_seven + Nat.mod_mod_of_dvd)
theorem op114_n04d_E_four_residue_six : op114_b2_E 4 % 729 = 664 % 729 := by
  rw [← Nat.mod_mod_of_dvd (op114_b2_E 4) (by decide : 729 ∣ 2187), op114_n04d_E_four_residue_seven]
  decide

/-- THE RESIDUE OF LEVEL SIX: `E_j ≡ 664 (mod 729)` for every chart `j ≥ 4` (the table of the second tree at the
charts `j ≥ 4` is the table of trits of `4 · u · 664`).
LABEL: NEW (op114_b2_E_stable at level 4 + op114_n04d_E_four_residue_six). -/
-- LABEL: NEW (op114_b2_E_stable at level 4 + op114_n04d_E_four_residue_six)
theorem op114_n04d_E_residue_six (j : Nat) (h : 4 ≤ j) : op114_b2_E j % 3 ^ 6 = 664 % 3 ^ 6 := by
  have hst : op114_b2_E j % 3 ^ (4 + 2) = op114_b2_E 4 % 3 ^ (4 + 2) := op114_b2_E_stable 4 j h
  rw [show (3 : Nat) ^ (4 + 2) = 729 from by decide, op114_n04d_E_four_residue_six,
    show (729 : Nat) = 3 ^ 6 from by decide] at hst
  exact hst

/-- THE RESIDUE OF LEVEL SEVEN AT CHART 5: `E_5 ≡ 664 (mod 2187)`, from the residue of `E_4` through the recursion
`E_5 = E_4 + E_4^2 · 3^6 + E_4^3 · 3^11`: `E_4 = 3b + 1` (trit 0 of `E_4` is 1), so `E_4^2 · 3^6 = 3^6 + 3^7 · (3b^2 + 2b)`
and `E_4^3 · 3^11 ≡ 0 (mod 3^7)`; hence `E_5 ≡ 2122 + 729 = 2851 ≡ 664 (mod 2187)`.
LABEL: NEW (op114_b2_E_rec + op114_b2_E_mod_three + op114_n04d_E_four_residue_seven). -/
-- LABEL: NEW (op114_b2_E_rec + op114_b2_E_mod_three + op114_n04d_E_four_residue_seven)
theorem op114_n04d_E_five_residue_seven : op114_b2_E 5 % 2187 = 664 % 2187 := by
  have hrec : op114_b2_E 5 = op114_b2_E 4 + op114_b2_E 4 * op114_b2_E 4 * 3 ^ (4 + 2) +
      op114_b2_E 4 * op114_b2_E 4 * op114_b2_E 4 * 3 ^ (2 * 4 + 3) := by
    have h := op114_b2_E_rec 4
    rw [show (4 + 1 : Nat) = 5 from by omega] at h
    exact h
  have h3 : op114_b2_E 4 % 3 = 1 := op114_b2_E_mod_three 4
  obtain ⟨b, hb⟩ : ∃ b, op114_b2_E 4 = 3 * b + 1 :=
    ⟨op114_b2_E 4 / 3, by have hd := Nat.div_add_mod (op114_b2_E 4) 3; omega⟩
  have hp6 : (3 : Nat) ^ (4 + 2) = 729 := by decide
  have hp11 : (3 : Nat) ^ (2 * 4 + 3) = 177147 := by decide
  have h4 : op114_b2_E 4 % 2187 = 2122 % 2187 := op114_n04d_E_four_residue_seven
  have p2 : op114_b2_E 4 * op114_b2_E 4 * 729 % 2187 = 729 % 2187 := by
    rw [hb]
    have e : (3 * b + 1) * (3 * b + 1) * 729 = 729 + 2187 * (3 * b * b + 2 * b) := by ring
    rw [e, Nat.add_mul_mod_self_left]
  have p3 : op114_b2_E 4 * op114_b2_E 4 * op114_b2_E 4 * 177147 % 2187 = 0 := by
    rw [show (177147 : Nat) = 3 ^ 11 from by decide, show (2187 : Nat) = 3 ^ 7 from by decide,
      Nat.mul_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 (by omega : 7 ≤ 11)), Nat.mul_zero, Nat.zero_mod]
  rw [hrec, hp6, hp11, Nat.add_mod,
    Nat.add_mod (op114_b2_E 4) (op114_b2_E 4 * op114_b2_E 4 * 729) 2187, h4, p2, p3]
  decide

/-- THE RESIDUE OF LEVEL SEVEN: `E_j ≡ 664 (mod 2187)` for every chart `j ≥ 5` (the table of the second tree at the
charts `j ≥ 5` is the table of trits of `4 · u · 664` below trit 7).
LABEL: NEW (op114_b2_E_stable at level 5 + op114_n04d_E_five_residue_seven). -/
-- LABEL: NEW (op114_b2_E_stable at level 5 + op114_n04d_E_five_residue_seven)
theorem op114_n04d_E_residue_seven (j : Nat) (h : 5 ≤ j) : op114_b2_E j % 3 ^ 7 = 664 % 3 ^ 7 := by
  have hst : op114_b2_E j % 3 ^ (5 + 2) = op114_b2_E 5 % 3 ^ (5 + 2) := op114_b2_E_stable 5 j h
  rw [show (3 : Nat) ^ (5 + 2) = 2187 from by decide, op114_n04d_E_five_residue_seven,
    show (2187 : Nat) = 3 ^ 7 from by decide] at hst
  exact hst

/-! ## 2. The table law of the second tree: the rows of the sheet `4 · Z_(u·3^j)` from one finite table -/

/-- THE TABLE TRANSFER OF THE SECOND TREE: if `E_j ≡ R (mod 3^n)` then the trits `q < n` of `4 · u · E_j` are the
trits of the table number `4 · u · R` (the second-tree form of N01A `op114_n01a_transfer`).
LABEL: NEW (my49_digit3_congr + Nat.mul_mod). -/
-- LABEL: NEW (my49_digit3_congr + Nat.mul_mod)
theorem op114_n04d_transfer (u j n R q : Nat) (h : op114_b2_E j % 3 ^ n = R % 3 ^ n) (hq : q < n) :
    digit3 (4 * u * op114_b2_E j) q = digit3 (4 * u * R) q := by
  have hm : (4 * u * op114_b2_E j) % 3 ^ n = (4 * u * R) % 3 ^ n := by
    rw [Nat.mul_mod (4 * u) (op114_b2_E j) (3 ^ n), Nat.mul_mod (4 * u) R (3 ^ n), h]
  exact my49_digit3_congr _ _ n q hm hq

/-- THE TABLE ROWS OF THE SECOND TREE: if `E_j ≡ R (mod 3^n)`, row `j + q` of the sheet `4 · Z_(u·3^j)` is trit `q`
of the table number `4 · u · R` for every `q < n` with `q < j + 2`.
LABEL: NEW (op114_n01d_spine_rows + op114_n04d_transfer). -/
-- LABEL: NEW (op114_n01d_spine_rows + op114_n04d_transfer)
theorem op114_n04d_rows_table (u j n R q : Nat) (h : op114_b2_E j % 3 ^ n = R % 3 ^ n)
    (hq1 : q < n) (hq2 : q < j + 2) :
    digit3 (4 * op114_bx1_Z (u * 3 ^ j)) (j + q) = digit3 (4 * u * R) q := by
  rw [op114_n01d_spine_rows u j q hq2, op114_n04d_transfer u j n R q h hq1]

/-- THE TABLE KILL OF THE SECOND TREE: if the first 2 among the trits `0 .. i` of the table number `4 · u · R` is at
trit `i < n`, and `E_j ≡ R (mod 3^n)`, then the sheet `4 · Z_(u·3^j)` has no digit 2 below row `j + i` and has
digit 2 AT row `j + i`.
LABEL: NEW (op114_n01d_death_row + op114_n04d_transfer). -/
-- LABEL: NEW (op114_n01d_death_row + op114_n04d_transfer)
theorem op114_n04d_table_kill (u j n R i : Nat) (h : op114_b2_E j % 3 ^ n = R % 3 ^ n)
    (hi : i < n) (hij : i < j + 2)
    (hq : ∀ i' < i, digit3 (4 * u * R) i' ≠ 2) (h2 : digit3 (4 * u * R) i = 2) :
    (∀ q < j + i, digit3 (4 * op114_bx1_Z (u * 3 ^ j)) q ≠ 2) ∧
      digit3 (4 * op114_bx1_Z (u * 3 ^ j)) (j + i) = 2 := by
  refine op114_n01d_death_row u j i hij ?_ ?_
  · intro q hq'
    rw [op114_n04d_transfer u j n R q h (by omega)]
    exact hq q hq'
  · rw [op114_n04d_transfer u j n R i h hi]
    exact h2

/-- THE TABLE QUIET OF THE SECOND TREE: if `E_j ≡ R (mod 3^n)`, `n ≤ j + 2` and the table number `4 · u · R` has no
digit 2 in trits `0 .. n−1`, then the sheet `4 · Z_(u·3^j)` is quiet below row `j + n`.
LABEL: NEW (op114_n01d_rows_zero + op114_n04d_rows_table). -/
-- LABEL: NEW (op114_n01d_rows_zero + op114_n04d_rows_table)
theorem op114_n04d_table_quiet (u j n R : Nat) (h : op114_b2_E j % 3 ^ n = R % 3 ^ n)
    (hn : n ≤ j + 2) (hq : ∀ i < n, digit3 (4 * u * R) i ≠ 2) :
    sz2QuietBelow (4 * op114_bx1_Z (u * 3 ^ j)) (j + n) := by
  intro q hq'
  rcases Nat.lt_or_ge q j with hj | hj
  · rw [op114_n01d_rows_zero u j q hj]
    omega
  · obtain ⟨q', rfl⟩ : ∃ q', q = j + q' := ⟨q - j, by omega⟩
    rw [op114_n04d_rows_table u j n R q' h (by omega) (by omega)]
    exact hq q' (by omega)

/-- THE SURVIVOR IFF AT THE SPINE ROWS OF THE TABLE: if `E_j ≡ R (mod 3^n)` and `n ≤ j + 2`, the sheet
`4 · Z_(u·3^j)` is quiet below row `j + n` iff the table number `4 · u · R` is quiet in its `n` trits — the
survivors of the spine rows of the chart are read off the finite table.
LABEL: NEW (op114_n04d_table_quiet + op114_n04d_rows_table). -/
-- LABEL: NEW (op114_n04d_table_quiet + op114_n04d_rows_table)
theorem op114_n04d_survivors_iff (u j n R : Nat) (h : op114_b2_E j % 3 ^ n = R % 3 ^ n) (hn : n ≤ j + 2) :
    sz2QuietBelow (4 * op114_bx1_Z (u * 3 ^ j)) (j + n) ↔ sz2QuietBelow (4 * u * R) n := by
  constructor
  · intro hq i hi
    have hq1 : ∀ p, p < j + n → digit3 (4 * op114_bx1_Z (u * 3 ^ j)) p ≠ 2 := hq
    have hd := hq1 (j + i) (by omega)
    rw [op114_n04d_rows_table u j n R i h hi (by omega)] at hd
    exact hd
  · intro hq
    have hq' : ∀ i < n, digit3 (4 * u * R) i ≠ 2 := hq
    exact op114_n04d_table_quiet u j n R h hn hq'

/-- THE FIRST-2 IFF AT THE SPINE ROWS OF THE TABLE: if `E_j ≡ R (mod 3^n)`, `n ≤ j + 2` and `i < n`, the first digit
2 of the sheet `4 · Z_(u·3^j)` is at row `j + i` iff the first 2 among the trits `0 .. i` of the table number
`4 · u · R` is at trit `i` (the second-tree form of the first part of N01A `op114_n01a_unit_table`).
LABEL: NEW (op114_n04d_table_kill + op114_n04d_rows_table). -/
-- LABEL: NEW (op114_n04d_table_kill + op114_n04d_rows_table)
theorem op114_n04d_table_iff (u j n R i : Nat) (h : op114_b2_E j % 3 ^ n = R % 3 ^ n) (hn : n ≤ j + 2)
    (hi : i < n) :
    op114_c4_first2 (4 * op114_bx1_Z (u * 3 ^ j)) (j + i) ↔ op114_c4_first2 (4 * u * R) i := by
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · intro q hq'
      have hq1 : ∀ p, p < j + i → digit3 (4 * op114_bx1_Z (u * 3 ^ j)) p ≠ 2 := hf.1
      have hd := hq1 (j + q) (by omega)
      rw [op114_n04d_rows_table u j n R q h (by omega) (by omega)] at hd
      exact hd
    · have hd : digit3 (4 * op114_bx1_Z (u * 3 ^ j)) (j + i) = 2 := hf.2
      rw [op114_n04d_rows_table u j n R i h hi (by omega)] at hd
      exact hd
  · intro ht
    have hk := op114_n04d_table_kill u j n R i h hi (by omega) ht.1 ht.2
    refine ⟨?_, ?_⟩
    · intro q hq'
      exact hk.1 q hq'
    · exact hk.2

/-- THE FIRST NONLINEAR ROW OF THE SECOND TREE FROM THE TABLE: if the table number `4 · u · R` has no digit 2 in
trits `0 .. n−1` (`E_j ≡ R (mod 3^n)`), then the first digit 2 of the sheet `4 · Z_(u·3^j)` is at row `2j+2` iff
the trits `n .. j+1` of `4 · u · E_j` are not 2 and `(trit (j+2) of 4·u·E_j + C(u,2)) % 3 = 2` (the second-tree
form of the second part of N01A `op114_n01a_unit_table`; the row law is N01D `op114_n01d_row_two_j_two`).
LABEL: NEW (op114_n04d_transfer + op114_n01d_death_row_two_j_two + op114_n01d_spine_rows +
op114_n01d_row_two_j_two). -/
-- LABEL: NEW (op114_n04d_transfer + op114_n01d_death_row_two_j_two + op114_n01d_spine_rows + op114_n01d_row_two_j_two)
theorem op114_n04d_table_nonlinear (u j n R : Nat) (h : op114_b2_E j % 3 ^ n = R % 3 ^ n)
    (hq : ∀ i < n, digit3 (4 * u * R) i ≠ 2) :
    op114_c4_first2 (4 * op114_bx1_Z (u * 3 ^ j)) (2 * j + 2) ↔
      ((∀ i, n ≤ i → i < j + 2 → digit3 (4 * u * op114_b2_E j) i ≠ 2) ∧
        (digit3 (4 * u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 = 2) := by
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · intro i hi hiJ
      have hq1 : ∀ p, p < 2 * j + 2 → digit3 (4 * op114_bx1_Z (u * 3 ^ j)) p ≠ 2 := hf.1
      have hd := hq1 (j + i) (by omega)
      rw [op114_n01d_spine_rows u j i (by omega)] at hd
      exact hd
    · have hd : digit3 (4 * op114_bx1_Z (u * 3 ^ j)) (2 * j + 2) = 2 := hf.2
      rw [op114_n01d_row_two_j_two u j] at hd
      exact hd
  · intro ht
    have hall : ∀ q < j + 2, digit3 (4 * u * op114_b2_E j) q ≠ 2 := by
      intro q hq2
      rcases Nat.lt_or_ge q n with h4 | h4
      · rw [op114_n04d_transfer u j n R q h h4]
        exact hq q h4
      · exact ht.1 q h4 hq2
    have hk := op114_n01d_death_row_two_j_two u j hall ht.2
    refine ⟨?_, ?_⟩
    · intro q hq'
      exact hk.1 q hq'
    · exact hk.2

/-- THE LEAST TRIT: if not all of the first `n` trits of `x` are free of 2, there is a trit `i < n` that carries a 2
with no 2 below it (N01A `op114_n01a_least_four` at every length `n`).
LABEL: NEW (induction on n; generalises op114_n01a_least_four). -/
-- LABEL: NEW (induction on n; generalises op114_n01a_least_four)
theorem op114_n04d_least (n : Nat) : ∀ x : Nat, ¬ (∀ i < n, digit3 x i ≠ 2) →
    ∃ i, i < n ∧ (∀ i' < i, digit3 x i' ≠ 2) ∧ digit3 x i = 2 := by
  induction n with
  | zero =>
      intro x h
      exact absurd (fun i hi => absurd hi (by omega : ¬ i < 0)) h
  | succ n ih =>
      intro x h
      by_cases h0 : digit3 x 0 = 2
      · exact ⟨0, by omega, fun i' hi' => absurd hi' (by omega), h0⟩
      by_cases hn : ∀ i < n, digit3 x i ≠ 2
      · have h2 : digit3 x n = 2 := by
          by_contra hc
          apply h
          intro i hi
          rcases Nat.lt_or_ge i n with hi' | hi'
          · exact hn i hi'
          · rw [show i = n from by omega]
            exact hc
        exact ⟨n, by omega, fun i' hi' => hn i' (by omega), h2⟩
      · obtain ⟨i, hi, hq, h2⟩ := ih x hn
        exact ⟨i, by omega, hq, h2⟩

/-- THE DICHOTOMY OF THE TABLE OF THE SECOND TREE: if `E_j ≡ R (mod 3^n)` and `n ≤ j + 2`, then the sheet
`4 · Z_(u·3^j)` is quiet below row `j + n`, or its first digit 2 is at one of the spine rows `j + i`, `i < n`.
LABEL: NEW (op114_n04d_table_quiet + op114_n04d_least + op114_n04d_table_kill). -/
-- LABEL: NEW (op114_n04d_table_quiet + op114_n04d_least + op114_n04d_table_kill)
theorem op114_n04d_table_dichotomy (u j n R : Nat) (h : op114_b2_E j % 3 ^ n = R % 3 ^ n) (hn : n ≤ j + 2) :
    sz2QuietBelow (4 * op114_bx1_Z (u * 3 ^ j)) (j + n) ∨
      ∃ i, i < n ∧ op114_c4_first2 (4 * op114_bx1_Z (u * 3 ^ j)) (j + i) := by
  by_cases hq : ∀ i < n, digit3 (4 * u * R) i ≠ 2
  · exact Or.inl (op114_n04d_table_quiet u j n R h hn hq)
  · obtain ⟨i, hi, hq', h2⟩ := op114_n04d_least n (4 * u * R) hq
    have hk := op114_n04d_table_kill u j n R i h hi (by omega) hq' h2
    refine Or.inr ⟨i, hi, ?_, ?_⟩
    · intro q hq''
      exact hk.1 q hq''
    · exact hk.2

/-! ## 3. The unit tables of the second tree -/

/-- THE TABLE OF LEVEL FOUR, ALL CLASSES: a residue `r < 81` has no digit 2 in trits `0 .. 3` of `4 · r · 16` iff
`r` is one of the sixteen classes `0, 3, 4, 9, 12, 19, 22, 27, 28, 31, 36, 46, 55, 57, 66, 76` (the quiet 4-trit
numbers are the sixteen numbers with trits in {0, 1}; `r ↦ 4 · r · 16` is a bijection mod 81).
LABEL: NEW (kernel numerals: 81 residues, 4 trits). -/
-- LABEL: NEW (kernel numerals: 81 residues, 4 trits)
theorem op114_n04d_table_four_classes :
    ∀ r < 81, (∀ i < 4, digit3 (4 * r * 16) i ≠ 2) ↔
      (r = 0 ∨ r = 3 ∨ r = 4 ∨ r = 9 ∨ r = 12 ∨ r = 19 ∨ r = 22 ∨ r = 27 ∨ r = 28 ∨ r = 31 ∨ r = 36 ∨
        r = 46 ∨ r = 55 ∨ r = 57 ∨ r = 66 ∨ r = 76) := by
  decide

/-- THE TABLE OF LEVEL FOUR for the units below 27: `4 · u · 16` has no digit 2 in trits `0 .. 3` iff
`u ∈ {0, 3, 4, 9, 12, 19, 22}` (the index `u = 0` is `Z_0 = 0`, quiet).
LABEL: NEW (kernel numerals: 26 units, 4 trits). -/
-- LABEL: NEW (kernel numerals: 26 units, 4 trits)
theorem op114_n04d_table_four_data :
    ∀ u < 27, (∀ i < 4, digit3 (4 * u * 16) i ≠ 2) ↔ (u = 0 ∨ u = 3 ∨ u = 4 ∨ u = 9 ∨ u = 12 ∨ u = 19 ∨ u = 22) := by
  decide

/-- THE TABLE OF LEVEL FIVE for the units below 27: `4 · u · 178` has no digit 2 in trits `0 .. 4` iff
`u ∈ {0, 9, 12, 22}`.
LABEL: NEW (kernel numerals: 26 units, 5 trits). -/
-- LABEL: NEW (kernel numerals: 26 units, 5 trits)
theorem op114_n04d_table_five_data :
    ∀ u < 27, (∀ i < 5, digit3 (4 * u * 178) i ≠ 2) ↔ (u = 0 ∨ u = 9 ∨ u = 12 ∨ u = 22) := by
  decide

/-- THE TABLE OF LEVEL SIX for the units below 27: `4 · u · 664` has no digit 2 in trits `0 .. 5` iff
`u ∈ {0, 22}`.
LABEL: NEW (kernel numerals: 26 units, 6 trits). -/
-- LABEL: NEW (kernel numerals: 26 units, 6 trits)
theorem op114_n04d_table_six_data : ∀ u < 27, (∀ i < 6, digit3 (4 * u * 664) i ≠ 2) ↔ (u = 0 ∨ u = 22) := by
  decide

/-- THE TABLE OF LEVEL SEVEN for the units below 27: `4 · u · 664` has no digit 2 in trits `0 .. 6` iff `u = 0`:
no unit below 27 survives the seven spine rows of the charts `j ≥ 5`.
LABEL: NEW (kernel numerals: 26 units, 7 trits). -/
-- LABEL: NEW (kernel numerals: 26 units, 7 trits)
theorem op114_n04d_table_seven_data : ∀ u < 27, (∀ i < 7, digit3 (4 * u * 664) i ≠ 2) ↔ u = 0 := by
  decide

/-- THE SURVIVORS OF THE FOUR SPINE ROWS (chart `j ≥ 2`): for a unit `0 < u < 27`, the sheet `4 · Z_(u·3^j)` is quiet
below row `j + 4` iff `u ∈ {3, 4, 9, 12, 19, 22}`.
LABEL: NEW (op114_n04d_survivors_iff at level 4 + op114_n04d_table_four_data). -/
-- LABEL: NEW (op114_n04d_survivors_iff at level 4 + op114_n04d_table_four_data)
theorem op114_n04d_survivors_four (j : Nat) (hj : 2 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27) :
    sz2QuietBelow (4 * op114_bx1_Z (u * 3 ^ j)) (j + 4) ↔
      u = 3 ∨ u = 4 ∨ u = 9 ∨ u = 12 ∨ u = 19 ∨ u = 22 := by
  have hd := op114_n04d_table_four_data u hu
  have hne : u ≠ 0 := by omega
  rw [op114_n04d_survivors_iff u j 4 16 (op114_n01a_E_residue_four j hj) (by omega)]
  constructor
  · intro h
    rcases hd.mp h with h0 | h3 | h4 | h9 | h12 | h19 | h22
    · exact absurd h0 hne
    · exact Or.inl h3
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr (Or.inl h9))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h12)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h22))))
  · intro h
    exact hd.mpr (Or.inr h)

/-- THE SURVIVORS OF THE FIVE SPINE ROWS (chart `j ≥ 3`): for a unit `0 < u < 27`, the sheet `4 · Z_(u·3^j)` is quiet
below row `j + 5` iff `u ∈ {9, 12, 22}`.
LABEL: NEW (op114_n04d_survivors_iff at level 5 + op114_n04d_table_five_data). -/
-- LABEL: NEW (op114_n04d_survivors_iff at level 5 + op114_n04d_table_five_data)
theorem op114_n04d_survivors_five (j : Nat) (hj : 3 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27) :
    sz2QuietBelow (4 * op114_bx1_Z (u * 3 ^ j)) (j + 5) ↔ u = 9 ∨ u = 12 ∨ u = 22 := by
  have hd := op114_n04d_table_five_data u hu
  have hne : u ≠ 0 := by omega
  rw [op114_n04d_survivors_iff u j 5 178 (op114_n01a_E_residue_five j hj) (by omega)]
  constructor
  · intro h
    rcases hd.mp h with h0 | h9 | h12 | h22
    · exact absurd h0 hne
    · exact Or.inl h9
    · exact Or.inr (Or.inl h12)
    · exact Or.inr (Or.inr h22)
  · intro h
    exact hd.mpr (Or.inr h)

/-- THE SURVIVORS OF THE SIX SPINE ROWS (chart `j ≥ 4`): for a unit `0 < u < 27`, the sheet `4 · Z_(u·3^j)` is quiet
below row `j + 6` iff `u = 22`.
LABEL: NEW (op114_n04d_survivors_iff at level 6 + op114_n04d_table_six_data). -/
-- LABEL: NEW (op114_n04d_survivors_iff at level 6 + op114_n04d_table_six_data)
theorem op114_n04d_survivors_six (j : Nat) (hj : 4 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27) :
    sz2QuietBelow (4 * op114_bx1_Z (u * 3 ^ j)) (j + 6) ↔ u = 22 := by
  have hd := op114_n04d_table_six_data u hu
  have hne : u ≠ 0 := by omega
  rw [op114_n04d_survivors_iff u j 6 664 (op114_n04d_E_residue_six j hj) (by omega)]
  constructor
  · intro h
    rcases hd.mp h with h0 | h22
    · exact absurd h0 hne
    · exact h22
  · intro h
    exact hd.mpr (Or.inr h)

/-- NO SURVIVOR OF THE SEVEN SPINE ROWS (chart `j ≥ 5`): for a unit `0 < u < 27`, the sheet `4 · Z_(u·3^j)` is not
quiet below row `j + 7`: every unit below 27 has its first digit 2 at a row `j + i` with `i < 7`.
LABEL: NEW (op114_n04d_survivors_iff at level 7 + op114_n04d_table_seven_data). -/
-- LABEL: NEW (op114_n04d_survivors_iff at level 7 + op114_n04d_table_seven_data)
theorem op114_n04d_survivors_seven (j : Nat) (hj : 5 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27) :
    ¬ sz2QuietBelow (4 * op114_bx1_Z (u * 3 ^ j)) (j + 7) := by
  intro h
  have hd := op114_n04d_table_seven_data u hu
  have h' : ∀ i < 7, digit3 (4 * u * 664) i ≠ 2 :=
    (op114_n04d_survivors_iff u j 7 664 (op114_n04d_E_residue_seven j hj) (by omega)).mp h
  have h0 := hd.mp h'
  exact absurd h0 (by omega)

/-- THE UNIT TABLE AT CHART `j ≥ 2`: every unit `0 < u < 27` other than `3, 4, 9, 12, 19, 22` has its first digit 2
at a row `j + i` with `i < 4` (the 20 units die in the four spine rows `j .. j+3` of every chart `j ≥ 2`).
LABEL: NEW (op114_n04d_table_four_data + op114_n04d_least + op114_n04d_table_kill). -/
-- LABEL: NEW (op114_n04d_table_four_data + op114_n04d_least + op114_n04d_table_kill)
theorem op114_n04d_table_units (j : Nat) (hj : 2 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27)
    (h3 : u ≠ 3) (h4 : u ≠ 4) (h9 : u ≠ 9) (h12 : u ≠ 12) (h19 : u ≠ 19) (h22 : u ≠ 22) :
    ∃ i, i < 4 ∧ op114_c4_first2 (4 * op114_bx1_Z (u * 3 ^ j)) (j + i) := by
  have hd := op114_n04d_table_four_data u hu
  by_cases hq : ∀ i < 4, digit3 (4 * u * 16) i ≠ 2
  · rcases hd.mp hq with h | h | h | h | h | h | h
    · exact absurd h (by omega : u ≠ 0)
    · exact absurd h h3
    · exact absurd h h4
    · exact absurd h h9
    · exact absurd h h12
    · exact absurd h h19
    · exact absurd h h22
  · obtain ⟨i, hi, hq', h2⟩ := op114_n04d_least 4 (4 * u * 16) hq
    have hk := op114_n04d_table_kill u j 4 16 i (op114_n01a_E_residue_four j hj) hi (by omega) hq' h2
    exact ⟨i, hi, hk.1, hk.2⟩

/-- THE UNIT TABLE AT CHART `j ≥ 3`: every unit `0 < u < 27` other than `9, 12, 22` has its first digit 2 at a row
`j + i` with `i < 5`.
LABEL: NEW (op114_n04d_table_five_data + op114_n04d_least + op114_n04d_table_kill). -/
-- LABEL: NEW (op114_n04d_table_five_data + op114_n04d_least + op114_n04d_table_kill)
theorem op114_n04d_table_units_five (j : Nat) (hj : 3 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27)
    (h9 : u ≠ 9) (h12 : u ≠ 12) (h22 : u ≠ 22) :
    ∃ i, i < 5 ∧ op114_c4_first2 (4 * op114_bx1_Z (u * 3 ^ j)) (j + i) := by
  have hd := op114_n04d_table_five_data u hu
  by_cases hq : ∀ i < 5, digit3 (4 * u * 178) i ≠ 2
  · rcases hd.mp hq with h | h | h | h
    · exact absurd h (by omega : u ≠ 0)
    · exact absurd h h9
    · exact absurd h h12
    · exact absurd h h22
  · obtain ⟨i, hi, hq', h2⟩ := op114_n04d_least 5 (4 * u * 178) hq
    have hk := op114_n04d_table_kill u j 5 178 i (op114_n01a_E_residue_five j hj) hi (by omega) hq' h2
    exact ⟨i, hi, hk.1, hk.2⟩

/-- THE UNIT TABLE AT CHART `j ≥ 4`: every unit `0 < u < 27` other than `22` has its first digit 2 at a row `j + i`
with `i < 6`.
LABEL: NEW (op114_n04d_table_six_data + op114_n04d_least + op114_n04d_table_kill). -/
-- LABEL: NEW (op114_n04d_table_six_data + op114_n04d_least + op114_n04d_table_kill)
theorem op114_n04d_table_units_six (j : Nat) (hj : 4 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27)
    (h22 : u ≠ 22) :
    ∃ i, i < 6 ∧ op114_c4_first2 (4 * op114_bx1_Z (u * 3 ^ j)) (j + i) := by
  have hd := op114_n04d_table_six_data u hu
  by_cases hq : ∀ i < 6, digit3 (4 * u * 664) i ≠ 2
  · rcases hd.mp hq with h | h
    · exact absurd h (by omega : u ≠ 0)
    · exact absurd h h22
  · obtain ⟨i, hi, hq', h2⟩ := op114_n04d_least 6 (4 * u * 664) hq
    have hk := op114_n04d_table_kill u j 6 664 i (op114_n04d_E_residue_six j hj) hi (by omega) hq' h2
    exact ⟨i, hi, hk.1, hk.2⟩

/-- THE UNIT TABLE AT CHART `j ≥ 5`: every unit `0 < u < 27` has its first digit 2 at a row `j + i` with `i < 7`.
LABEL: NEW (op114_n04d_table_seven_data + op114_n04d_least + op114_n04d_table_kill). -/
-- LABEL: NEW (op114_n04d_table_seven_data + op114_n04d_least + op114_n04d_table_kill)
theorem op114_n04d_table_units_seven (j : Nat) (hj : 5 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27) :
    ∃ i, i < 7 ∧ op114_c4_first2 (4 * op114_bx1_Z (u * 3 ^ j)) (j + i) := by
  have hd := op114_n04d_table_seven_data u hu
  have hq : ¬ (∀ i < 7, digit3 (4 * u * 664) i ≠ 2) := by
    intro hc
    exact absurd (hd.mp hc) (by omega : u ≠ 0)
  obtain ⟨i, hi, hq', h2⟩ := op114_n04d_least 7 (4 * u * 664) hq
  have hk := op114_n04d_table_kill u j 7 664 i (op114_n04d_E_residue_seven j hj) hi (by omega) hq' h2
  exact ⟨i, hi, hk.1, hk.2⟩

/-- THE TABLE DEPENDS ON THE CLASS ONLY: trits `0 .. 3` of `4 · u · 16` are trits `0 .. 3` of `4 · (u % 81) · 16`.
LABEL: NEW (Nat.mul_mod + Nat.mod_mod + my49_digit3_congr). -/
-- LABEL: NEW (Nat.mul_mod + Nat.mod_mod + my49_digit3_congr)
theorem op114_n04d_table_mod (u q : Nat) (hq : q < 4) :
    digit3 (4 * u * 16) q = digit3 (4 * (u % 81) * 16) q := by
  have hm : (4 * u * 16) % 3 ^ 4 = (4 * (u % 81) * 16) % 3 ^ 4 := by
    rw [show (3 : Nat) ^ 4 = 81 from by decide,
      Nat.mul_mod (4 * u) 16 81, Nat.mul_mod (4 * (u % 81)) 16 81,
      show 4 * u % 81 = 4 * (u % 81) % 81 from by
        rw [Nat.mul_mod 4 u 81, Nat.mul_mod 4 (u % 81) 81, Nat.mod_mod u 81]]
  exact my49_digit3_congr _ _ 4 q hm hq

/-- THE SURVIVORS OF THE FOUR SPINE ROWS ARE THE SIXTEEN CLASSES: for every natural `u` and `j ≥ 2`, the sheet
`4 · Z_(u·3^j)` is quiet below row `j + 4` iff the class `u % 81` is quiet in the table `4 · (u % 81) · 16`.
LABEL: NEW (op114_n04d_survivors_iff + op114_n04d_table_mod). -/
-- LABEL: NEW (op114_n04d_survivors_iff + op114_n04d_table_mod)
theorem op114_n04d_class_survivors_iff (j : Nat) (hj : 2 ≤ j) (u : Nat) :
    sz2QuietBelow (4 * op114_bx1_Z (u * 3 ^ j)) (j + 4) ↔ sz2QuietBelow (4 * (u % 81) * 16) 4 := by
  rw [op114_n04d_survivors_iff u j 4 16 (op114_n01a_E_residue_four j hj) (by omega)]
  constructor
  · intro h
    have h' : ∀ i < 4, digit3 (4 * u * 16) i ≠ 2 := h
    intro i hi
    rw [← op114_n04d_table_mod u i hi]
    exact h' i hi
  · intro h
    have h' : ∀ i < 4, digit3 (4 * (u % 81) * 16) i ≠ 2 := h
    intro i hi
    rw [op114_n04d_table_mod u i hi]
    exact h' i hi

/-- THE CLASS KILL: for every natural `u` whose class `u % 81` is not quiet in the table `4 · (u % 81) · 16` (i.e. is
not one of the sixteen classes), the sheet `4 · Z_(u·3^j)` has its first digit 2 at a row `j + i`, `i < 4`, at every
chart `j ≥ 2` — no bound on `u`.
LABEL: NEW (op114_n04d_least + op114_n04d_table_mod + op114_n04d_table_kill). -/
-- LABEL: NEW (op114_n04d_least + op114_n04d_table_mod + op114_n04d_table_kill)
theorem op114_n04d_class_kill (j : Nat) (hj : 2 ≤ j) (u : Nat)
    (hnc : ¬ sz2QuietBelow (4 * (u % 81) * 16) 4) :
    ∃ i, i < 4 ∧ op114_c4_first2 (4 * op114_bx1_Z (u * 3 ^ j)) (j + i) := by
  have hnc' : ¬ (∀ i < 4, digit3 (4 * (u % 81) * 16) i ≠ 2) := hnc
  obtain ⟨i, hi, hq, h2⟩ := op114_n04d_least 4 (4 * (u % 81) * 16) hnc'
  have hq' : ∀ i' < i, digit3 (4 * u * 16) i' ≠ 2 := by
    intro i' hi'
    rw [op114_n04d_table_mod u i' (by omega)]
    exact hq i' hi'
  have h2' : digit3 (4 * u * 16) i = 2 := by
    rw [op114_n04d_table_mod u i hi]
    exact h2
  have hk := op114_n04d_table_kill u j 4 16 i (op114_n01a_E_residue_four j hj) hi (by omega) hq' h2'
  exact ⟨i, hi, hk.1, hk.2⟩

/-! ## 4. The families of the second tree and the death rows at the boundary charts -/

/-- THE ORDER-2 ZONE OF THE SHEET AT CHART 2 (closed form): rows `q < 10` of `4 · Z_(9u)` are the rows of
`9 · (4 · u · E_2) + 4 · C(u,2) · E_2^2 · 3^6`, with the numeral `E_2 = 222399981598543` of N01A.
LABEL: NEW (op114_n01d_four_zone_rows at order 2 + op114_n01d_four_T_two + op114_n01a_E_two). -/
-- LABEL: NEW (op114_n01d_four_zone_rows at order 2 + op114_n01d_four_T_two + op114_n01a_E_two)
theorem op114_n04d_zone_two_rows (u q : Nat) (hq : q < 10) :
    digit3 (4 * op114_bx1_Z (u * 3 ^ 2)) q =
      digit3 (3 ^ 2 * (4 * u * 222399981598543) +
        4 * op114_a2_choose u 2 * 222399981598543 ^ 2 * 3 ^ (2 * 2 + 2)) q := by
  rw [op114_n01d_four_zone_rows u 2 2 q (by omega), op114_n01d_four_T_two u 2 (op114_b2_E 2),
    op114_n01a_E_two]

/-- FAMILY `u = 3`, CHART 2: the first digit 2 of `4 · Z_(3·9)` is at row `6 = 2·2 + 2`, the first nonlinear row
(trits `0 .. 3` of `12 · E_2` are `0, 1, 0, 1`, trit 4 of `12 · E_2 ≡ 12 · 97 ≡ 192 (mod 243)` is 2 and
`C(3,2) = 3 ≡ 0 (mod 3)`).
LABEL: NEW (op114_n04d_transfer + op114_n04d_E_two_residue_five + op114_n01d_death_row_two_j_two). -/
-- LABEL: NEW (op114_n04d_transfer + op114_n04d_E_two_residue_five + op114_n01d_death_row_two_j_two)
theorem op114_n04d_three_two_six : op114_c4_first2 (4 * op114_bx1_Z (3 * 3 ^ 2)) 6 := by
  have hd : ∀ q < 4, digit3 (4 * 3 * 16) q ≠ 2 := by decide
  have hq : ∀ q < 2 + 2, digit3 (4 * 3 * op114_b2_E 2) q ≠ 2 := by
    intro q hq'
    rw [op114_n04d_transfer 3 2 4 16 q (op114_n01a_E_residue_four 2 (by omega)) (by omega)]
    exact hd q (by omega)
  have h2 : (digit3 (4 * 3 * op114_b2_E 2) (2 + 2) + op114_a2_choose 3 2) % 3 = 2 := by
    rw [op114_n04d_transfer 3 2 5 97 (2 + 2) op114_n04d_E_two_residue_five (by omega)]
    decide
  exact op114_n01d_death_row_two_j_two 3 2 hq h2

/-- FAMILY `u = 4`, CHART 2: the first digit 2 of `4 · Z_(4·9)` is at row `7 = 2j+3`, one row above the first
nonlinear row (rows 6, 7 of the order-2 zone read `1, 2`).
LABEL: NEW (op114_n04d_table_quiet + op114_n04d_zone_two_rows + kernel numeral). -/
-- LABEL: NEW (op114_n04d_table_quiet + op114_n04d_zone_two_rows + kernel numeral)
theorem op114_n04d_four_two_seven : op114_c4_first2 (4 * op114_bx1_Z (4 * 3 ^ 2)) 7 := by
  have hq6 : sz2QuietBelow (4 * op114_bx1_Z (4 * 3 ^ 2)) 6 :=
    op114_n04d_table_quiet 4 2 4 16 (op114_n01a_E_residue_four 2 (by omega)) (by omega) (by decide)
  have hw : digit3 (3 ^ 2 * (4 * 4 * 222399981598543) +
      4 * op114_a2_choose 4 2 * 222399981598543 ^ 2 * 3 ^ (2 * 2 + 2)) 6 ≠ 2 := by decide
  refine ⟨?_, ?_⟩
  · intro q hq
    by_cases h6 : q < 6
    · have hq6' : ∀ q' < 6, digit3 (4 * op114_bx1_Z (4 * 3 ^ 2)) q' ≠ 2 := hq6
      exact hq6' q h6
    · rw [show q = 6 from by omega, op114_n04d_zone_two_rows 4 6 (by omega)]
      exact hw
  · rw [op114_n04d_zone_two_rows 4 7 (by omega)]
    decide

/-- FAMILY `u = 9`, CHART 2: the first digit 2 of `4 · Z_(9·9)` is at row `7` (rows 6, 7 of the order-2 zone read
`1, 2`).
LABEL: NEW (op114_n04d_table_quiet + op114_n04d_zone_two_rows + kernel numeral). -/
-- LABEL: NEW (op114_n04d_table_quiet + op114_n04d_zone_two_rows + kernel numeral)
theorem op114_n04d_nine_two_seven : op114_c4_first2 (4 * op114_bx1_Z (9 * 3 ^ 2)) 7 := by
  have hq6 : sz2QuietBelow (4 * op114_bx1_Z (9 * 3 ^ 2)) 6 :=
    op114_n04d_table_quiet 9 2 4 16 (op114_n01a_E_residue_four 2 (by omega)) (by omega) (by decide)
  have hw : digit3 (3 ^ 2 * (4 * 9 * 222399981598543) +
      4 * op114_a2_choose 9 2 * 222399981598543 ^ 2 * 3 ^ (2 * 2 + 2)) 6 ≠ 2 := by decide
  refine ⟨?_, ?_⟩
  · intro q hq
    by_cases h6 : q < 6
    · have hq6' : ∀ q' < 6, digit3 (4 * op114_bx1_Z (9 * 3 ^ 2)) q' ≠ 2 := hq6
      exact hq6' q h6
    · rw [show q = 6 from by omega, op114_n04d_zone_two_rows 9 6 (by omega)]
      exact hw
  · rw [op114_n04d_zone_two_rows 9 7 (by omega)]
    decide

/-- FAMILY `u = 12`, CHART 2: the first digit 2 of `4 · Z_(12·9)` is at row `7` (rows 6, 7 of the order-2 zone read
`0, 2`).
LABEL: NEW (op114_n04d_table_quiet + op114_n04d_zone_two_rows + kernel numeral). -/
-- LABEL: NEW (op114_n04d_table_quiet + op114_n04d_zone_two_rows + kernel numeral)
theorem op114_n04d_twelve_two_seven : op114_c4_first2 (4 * op114_bx1_Z (12 * 3 ^ 2)) 7 := by
  have hq6 : sz2QuietBelow (4 * op114_bx1_Z (12 * 3 ^ 2)) 6 :=
    op114_n04d_table_quiet 12 2 4 16 (op114_n01a_E_residue_four 2 (by omega)) (by omega) (by decide)
  have hw : digit3 (3 ^ 2 * (4 * 12 * 222399981598543) +
      4 * op114_a2_choose 12 2 * 222399981598543 ^ 2 * 3 ^ (2 * 2 + 2)) 6 ≠ 2 := by decide
  refine ⟨?_, ?_⟩
  · intro q hq
    by_cases h6 : q < 6
    · have hq6' : ∀ q' < 6, digit3 (4 * op114_bx1_Z (12 * 3 ^ 2)) q' ≠ 2 := hq6
      exact hq6' q h6
    · rw [show q = 6 from by omega, op114_n04d_zone_two_rows 12 6 (by omega)]
      exact hw
  · rw [op114_n04d_zone_two_rows 12 7 (by omega)]
    decide

/-- FAMILY `u = 19`, CHART 2: the first digit 2 of `4 · Z_(19·9)` is at row `8` (rows 6, 7, 8 of the order-2 zone
read `1, 0, 2`).
LABEL: NEW (op114_n04d_table_quiet + op114_n04d_zone_two_rows + kernel numeral). -/
-- LABEL: NEW (op114_n04d_table_quiet + op114_n04d_zone_two_rows + kernel numeral)
theorem op114_n04d_nineteen_two_eight : op114_c4_first2 (4 * op114_bx1_Z (19 * 3 ^ 2)) 8 := by
  have hq6 : sz2QuietBelow (4 * op114_bx1_Z (19 * 3 ^ 2)) 6 :=
    op114_n04d_table_quiet 19 2 4 16 (op114_n01a_E_residue_four 2 (by omega)) (by omega) (by decide)
  have hw : digit3 (3 ^ 2 * (4 * 19 * 222399981598543) +
      4 * op114_a2_choose 19 2 * 222399981598543 ^ 2 * 3 ^ (2 * 2 + 2)) 6 ≠ 2 ∧
      digit3 (3 ^ 2 * (4 * 19 * 222399981598543) +
        4 * op114_a2_choose 19 2 * 222399981598543 ^ 2 * 3 ^ (2 * 2 + 2)) 7 ≠ 2 := by decide
  refine ⟨?_, ?_⟩
  · intro q hq
    by_cases h6 : q < 6
    · have hq6' : ∀ q' < 6, digit3 (4 * op114_bx1_Z (19 * 3 ^ 2)) q' ≠ 2 := hq6
      exact hq6' q h6
    · rcases (by omega : q = 6 ∨ q = 7) with rfl | rfl
      · rw [op114_n04d_zone_two_rows 19 6 (by omega)]
        exact hw.1
      · rw [op114_n04d_zone_two_rows 19 7 (by omega)]
        exact hw.2
  · rw [op114_n04d_zone_two_rows 19 8 (by omega)]
    decide

/-- FAMILY `u = 22`, CHART 2: the first digit 2 of `4 · Z_(22·9)` is at row `8` (rows 6, 7, 8 of the order-2 zone
read `0, 1, 2`).
LABEL: NEW (op114_n04d_table_quiet + op114_n04d_zone_two_rows + kernel numeral). -/
-- LABEL: NEW (op114_n04d_table_quiet + op114_n04d_zone_two_rows + kernel numeral)
theorem op114_n04d_twentytwo_two_eight : op114_c4_first2 (4 * op114_bx1_Z (22 * 3 ^ 2)) 8 := by
  have hq6 : sz2QuietBelow (4 * op114_bx1_Z (22 * 3 ^ 2)) 6 :=
    op114_n04d_table_quiet 22 2 4 16 (op114_n01a_E_residue_four 2 (by omega)) (by omega) (by decide)
  have hw : digit3 (3 ^ 2 * (4 * 22 * 222399981598543) +
      4 * op114_a2_choose 22 2 * 222399981598543 ^ 2 * 3 ^ (2 * 2 + 2)) 6 ≠ 2 ∧
      digit3 (3 ^ 2 * (4 * 22 * 222399981598543) +
        4 * op114_a2_choose 22 2 * 222399981598543 ^ 2 * 3 ^ (2 * 2 + 2)) 7 ≠ 2 := by decide
  refine ⟨?_, ?_⟩
  · intro q hq
    by_cases h6 : q < 6
    · have hq6' : ∀ q' < 6, digit3 (4 * op114_bx1_Z (22 * 3 ^ 2)) q' ≠ 2 := hq6
      exact hq6' q h6
    · rcases (by omega : q = 6 ∨ q = 7) with rfl | rfl
      · rw [op114_n04d_zone_two_rows 22 6 (by omega)]
        exact hw.1
      · rw [op114_n04d_zone_two_rows 22 7 (by omega)]
        exact hw.2
  · rw [op114_n04d_zone_two_rows 22 8 (by omega)]
    decide

/-- FAMILY `u = 9`, CHART 3: the first digit 2 of `4 · Z_(9·27)` is at row `8 = 2·3 + 2`, the first nonlinear row
(trits `0 .. 4` of `36 · E_3` are `0, 0, 1, 0, 1`, trit 5 of `36 · E_3 ≡ 36 · 421 ≡ 576 (mod 729)` is 2 and
`C(9,2) = 36 ≡ 0 (mod 3)`).
LABEL: NEW (op114_n04d_transfer + op114_n04d_E_three_residue_six + op114_n01d_death_row_two_j_two). -/
-- LABEL: NEW (op114_n04d_transfer + op114_n04d_E_three_residue_six + op114_n01d_death_row_two_j_two)
theorem op114_n04d_nine_three_eight : op114_c4_first2 (4 * op114_bx1_Z (9 * 3 ^ 3)) 8 := by
  have hd : ∀ q < 5, digit3 (4 * 9 * 421) q ≠ 2 := by decide
  have hq : ∀ q < 3 + 2, digit3 (4 * 9 * op114_b2_E 3) q ≠ 2 := by
    intro q hq'
    rw [op114_n04d_transfer 9 3 6 421 q op114_n04d_E_three_residue_six (by omega)]
    exact hd q (by omega)
  have h2 : (digit3 (4 * 9 * op114_b2_E 3) (3 + 2) + op114_a2_choose 9 2) % 3 = 2 := by
    rw [op114_n04d_transfer 9 3 6 421 (3 + 2) op114_n04d_E_three_residue_six (by omega)]
    decide
  exact op114_n01d_death_row_two_j_two 9 3 hq h2

/-- FAMILY `u = 22`, CHART 3: the first digit 2 of `4 · Z_(22·27)` is at row `8 = 2·3 + 2` (trits `0 .. 4` of
`88 · E_3` are `1, 1, 0, 1, 1`, trit 5 of `88 · E_3 ≡ 88 · 421 ≡ 598 (mod 729)` is 2 and `C(22,2) = 231 ≡ 0`).
LABEL: NEW (op114_n04d_transfer + op114_n04d_E_three_residue_six + op114_n01d_death_row_two_j_two). -/
-- LABEL: NEW (op114_n04d_transfer + op114_n04d_E_three_residue_six + op114_n01d_death_row_two_j_two)
theorem op114_n04d_twentytwo_three_eight : op114_c4_first2 (4 * op114_bx1_Z (22 * 3 ^ 3)) 8 := by
  have hd : ∀ q < 5, digit3 (4 * 22 * 421) q ≠ 2 := by decide
  have hq : ∀ q < 3 + 2, digit3 (4 * 22 * op114_b2_E 3) q ≠ 2 := by
    intro q hq'
    rw [op114_n04d_transfer 22 3 6 421 q op114_n04d_E_three_residue_six (by omega)]
    exact hd q (by omega)
  have h2 : (digit3 (4 * 22 * op114_b2_E 3) (3 + 2) + op114_a2_choose 22 2) % 3 = 2 := by
    rw [op114_n04d_transfer 22 3 6 421 (3 + 2) op114_n04d_E_three_residue_six (by omega)]
    decide
  exact op114_n01d_death_row_two_j_two 22 3 hq h2

/-- THE ORDER-2 ZONE OF THE SHEET AT CHART 4 (closed form): rows `q < 16` of `4 · Z_(81u)` are the rows of
`3^4 · (4 · u · E_4) + 4 · C(u,2) · E_4^2 · 3^10`, with `E_4 = ((4 ^ 27) ^ 9 − 1) / 729` (B2's limit form, the
numeral form N01A decides).
LABEL: NEW (op114_n01d_four_zone_rows at order 2 + op114_n01d_four_T_two + op114_b2_E_limit). -/
-- LABEL: NEW (op114_n01d_four_zone_rows at order 2 + op114_n01d_four_T_two + op114_b2_E_limit)
theorem op114_n04d_zone_four_rows (u q : Nat) (hq : q < 16) :
    digit3 (4 * op114_bx1_Z (u * 3 ^ 4)) q =
      digit3 (3 ^ 4 * (4 * u * ((4 ^ 27) ^ 9 - 1) / 729) +
        4 * op114_a2_choose u 2 * (((4 ^ 27) ^ 9 - 1) / 729) ^ 2 * 3 ^ (2 * 4 + 2)) q := by
  rw [op114_n01d_four_zone_rows u 4 2 q (by omega), op114_n01d_four_T_two u 4 (op114_b2_E 4),
    op114_b2_E_limit 4, show (3 : Nat) ^ (4 + 1) = 243 from by decide,
    show (3 : Nat) ^ (4 + 2) = 729 from by decide,
    show (4 : Nat) ^ 243 = (4 ^ 27) ^ 9 from by
      rw [show (243 : Nat) = 27 * 9 from by decide, Nat.pow_mul]]

/-- FAMILY `u = 22`, CHART 4: the first digit 2 of `4 · Z_(22·81)` is at row `12 = 2j+4` (rows 10, 11, 12 of the
order-2 zone read `1, 1, 2`; the first nonlinear row 10 is `(trit 6 of 88 · E_4 + C(22,2)) % 3 = (1 + 0) % 3`).
LABEL: NEW (op114_n04d_table_quiet + op114_n04d_zone_four_rows + kernel numeral). -/
-- LABEL: NEW (op114_n04d_table_quiet + op114_n04d_zone_four_rows + kernel numeral)
theorem op114_n04d_twentytwo_four_twelve : op114_c4_first2 (4 * op114_bx1_Z (22 * 3 ^ 4)) 12 := by
  have hq10 : sz2QuietBelow (4 * op114_bx1_Z (22 * 3 ^ 4)) 10 :=
    op114_n04d_table_quiet 22 4 6 664 (op114_n04d_E_residue_six 4 (by omega)) (by omega) (by decide)
  have hw : digit3 (3 ^ 4 * (4 * 22 * ((4 ^ 27) ^ 9 - 1) / 729) +
        4 * op114_a2_choose 22 2 * (((4 ^ 27) ^ 9 - 1) / 729) ^ 2 * 3 ^ (2 * 4 + 2)) 10 ≠ 2 ∧
      digit3 (3 ^ 4 * (4 * 22 * ((4 ^ 27) ^ 9 - 1) / 729) +
        4 * op114_a2_choose 22 2 * (((4 ^ 27) ^ 9 - 1) / 729) ^ 2 * 3 ^ (2 * 4 + 2)) 11 ≠ 2 ∧
      digit3 (3 ^ 4 * (4 * 22 * ((4 ^ 27) ^ 9 - 1) / 729) +
        4 * op114_a2_choose 22 2 * (((4 ^ 27) ^ 9 - 1) / 729) ^ 2 * 3 ^ (2 * 4 + 2)) 12 = 2 := by decide
  refine ⟨?_, ?_⟩
  · intro q hq
    by_cases h10 : q < 10
    · have hq10' : ∀ q' < 10, digit3 (4 * op114_bx1_Z (22 * 3 ^ 4)) q' ≠ 2 := hq10
      exact hq10' q h10
    · rcases (by omega : q = 10 ∨ q = 11) with rfl | rfl
      · rw [op114_n04d_zone_four_rows 22 10 (by omega)]
        exact hw.1
      · rw [op114_n04d_zone_four_rows 22 11 (by omega)]
        exact hw.2.1
  · rw [op114_n04d_zone_four_rows 22 12 (by omega)]
    exact hw.2.2

/-- DEATH ROW, family `u = 3`: the first digit 2 of `4 · Z_(3·3^j)` is at row `j + 4` at every chart `j ≥ 2`
(at `j = 2` it is the first nonlinear row; at `j ≥ 3`, trits `0 .. 4` of `12 · 178 = 2136` are `0, 1, 0, 1, 2`).
LABEL: NEW (op114_n04d_three_two_six + op114_n04d_table_kill). -/
-- LABEL: NEW (op114_n04d_three_two_six + op114_n04d_table_kill)
theorem op114_n04d_family_three (j : Nat) (hj : 2 ≤ j) :
    op114_c4_first2 (4 * op114_bx1_Z (3 * 3 ^ j)) (j + 4) := by
  rcases Nat.lt_or_ge j 3 with h | h
  · have h2 : j = 2 := by omega
    subst h2
    exact op114_n04d_three_two_six
  · exact op114_n04d_table_kill 3 j 5 178 4 (op114_n01a_E_residue_five j h) (by omega) (by omega)
      (by decide) (by decide)

/-- DEATH ROW, family `u = 9`: the first digit 2 of `4 · Z_(9·3^j)` is at row `j + 5` at every chart `j ≥ 3`
(at `j = 3` it is the first nonlinear row; at `j ≥ 4`, trits `0 .. 5` of `36 · 664 = 23904` are `0, 0, 1, 0, 1, 2`).
LABEL: NEW (op114_n04d_nine_three_eight + op114_n04d_table_kill). -/
-- LABEL: NEW (op114_n04d_nine_three_eight + op114_n04d_table_kill)
theorem op114_n04d_family_nine (j : Nat) (hj : 3 ≤ j) :
    op114_c4_first2 (4 * op114_bx1_Z (9 * 3 ^ j)) (j + 5) := by
  rcases Nat.lt_or_ge j 4 with h | h
  · have h3 : j = 3 := by omega
    subst h3
    exact op114_n04d_nine_three_eight
  · exact op114_n04d_table_kill 9 j 6 664 5 (op114_n04d_E_residue_six j h) (by omega) (by omega)
      (by decide) (by decide)

/-- DEATH ROW, family `u = 19`: the first digit 2 of `4 · Z_(19·3^j)` is at row `j + 4` at every chart `j ≥ 3`
(trits `0 .. 4` of `76 · 178 = 13528` are `1, 0, 0, 0, 2`).
LABEL: NEW (op114_n04d_table_kill). -/
-- LABEL: NEW (op114_n04d_table_kill)
theorem op114_n04d_family_nineteen (j : Nat) (hj : 3 ≤ j) :
    op114_c4_first2 (4 * op114_bx1_Z (19 * 3 ^ j)) (j + 4) :=
  op114_n04d_table_kill 19 j 5 178 4 (op114_n01a_E_residue_five j hj) (by omega) (by omega)
    (by decide) (by decide)

/-- DEATH ROW, family `u = 22`: the first digit 2 of `4 · Z_(22·3^j)` is at row `j + 6` at every chart `j ≥ 5`
(trits `0 .. 6` of `88 · 664 = 58432` are `1, 1, 0, 1, 1, 0, 2`).
LABEL: NEW (op114_n04d_table_kill). -/
-- LABEL: NEW (op114_n04d_table_kill)
theorem op114_n04d_family_twentytwo (j : Nat) (hj : 5 ≤ j) :
    op114_c4_first2 (4 * op114_bx1_Z (22 * 3 ^ j)) (j + 6) :=
  op114_n04d_table_kill 22 j 7 664 6 (op114_n04d_E_residue_seven j hj) (by omega) (by omega)
    (by decide) (by decide)

/-! ## 5. The target instances -/

/-- A first digit 2 of the sheet at any row is a digit 2 of the sheet: statement (B) on the index.
LABEL: NEW (BX1 `op114_bx1_has_two_of_digit`). -/
-- LABEL: NEW (BX1 op114_bx1_has_two_of_digit)
theorem op114_n04d_has_two_of_first_two (m r : Nat) (h : op114_c4_first2 (4 * op114_bx1_Z m) r) :
    hasTernaryTwo (4 * op114_bx1_Z m) = true :=
  op114_bx1_has_two_of_digit _ r h.2

/-- THE BRIDGE TO THE TARGET: a first digit 2 of the sheet `4 · Z_m` at any row gives a digit 2 of `4 ^ (3m+1)`
(rows `≥ 2` of the power are the rows of the sheet, BX1 `op114_bx1_has_two_one_iff`).
LABEL: NEW (op114_n04d_has_two_of_first_two + BX1 `op114_bx1_has_two_one_iff`). -/
-- LABEL: NEW (op114_n04d_has_two_of_first_two + BX1 op114_bx1_has_two_one_iff)
theorem op114_n04d_target_of_first_two (m r : Nat) (h : op114_c4_first2 (4 * op114_bx1_Z m) r) :
    hasTernaryTwo (4 ^ (3 * m + 1)) = true :=
  (op114_bx1_has_two_one_iff m).2 (op114_n04d_has_two_of_first_two m r h)

/-- The target instances of the unit table of the second tree: `4 ^ (3 · (u·3^j) + 1)` has a ternary digit 2 for
every unit `0 < u < 27` other than `3, 4, 9, 12, 19, 22`, at every chart `j ≥ 2`.
LABEL: NEW (op114_n04d_table_units + op114_n04d_target_of_first_two). -/
-- LABEL: NEW (op114_n04d_table_units + op114_n04d_target_of_first_two)
theorem op114_n04d_target_units (j : Nat) (hj : 2 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27)
    (h3 : u ≠ 3) (h4 : u ≠ 4) (h9 : u ≠ 9) (h12 : u ≠ 12) (h19 : u ≠ 19) (h22 : u ≠ 22) :
    hasTernaryTwo (4 ^ (3 * (u * 3 ^ j) + 1)) = true := by
  obtain ⟨i, hi, hf⟩ := op114_n04d_table_units j hj u hu0 hu h3 h4 h9 h12 h19 h22
  exact op114_n04d_target_of_first_two (u * 3 ^ j) (j + i) hf

/-- THE UNIT THEOREM OF THE SECOND TREE: statement (B) on the charts — for every chart `j ≥ 2` and every unit
`0 < u < 27`, the sheet `4 · Z_(u·3^j)` has a ternary digit 2 (the table kills at the rows `j + i`, the families
`u = 3, 4, 9, 12, 19, 22` at the rows `j + 4`, `j + 5`, `j + 6`, and the boundary rows 6, 7, 7, 7, 8, 8 at `j = 2`,
8, 8, 8 at `j = 3`, 12 at `j = 4`).
LABEL: NEW (op114_n04d_table_units_seven/_six/_five/_units + the families and the boundary rows +
op114_n04d_has_two_of_first_two). -/
-- LABEL: NEW (op114_n04d_table_units_seven/_six/_five/_units + the families and the boundary rows + op114_n04d_has_two_of_first_two)
theorem op114_n04d_all_units (j : Nat) (hj : 2 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27) :
    hasTernaryTwo (4 * op114_bx1_Z (u * 3 ^ j)) = true := by
  rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4 ∨ 5 ≤ j) with h2 | h3 | h4 | h5
  · subst h2
    by_cases hc : u = 3 ∨ u = 4 ∨ u = 9 ∨ u = 12 ∨ u = 19 ∨ u = 22
    · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · exact op114_n04d_has_two_of_first_two _ 6 op114_n04d_three_two_six
      · exact op114_n04d_has_two_of_first_two _ 7 op114_n04d_four_two_seven
      · exact op114_n04d_has_two_of_first_two _ 7 op114_n04d_nine_two_seven
      · exact op114_n04d_has_two_of_first_two _ 7 op114_n04d_twelve_two_seven
      · exact op114_n04d_has_two_of_first_two _ 8 op114_n04d_nineteen_two_eight
      · exact op114_n04d_has_two_of_first_two _ 8 op114_n04d_twentytwo_two_eight
    · obtain ⟨i, hi, hf⟩ := op114_n04d_table_units 2 (by omega) u hu0 hu (fun h => hc (Or.inl h))
        (fun h => hc (Or.inr (Or.inl h))) (fun h => hc (Or.inr (Or.inr (Or.inl h))))
        (fun h => hc (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        (fun h => hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        (fun h => hc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      exact op114_n04d_has_two_of_first_two _ (2 + i) hf
  · subst h3
    by_cases hc : u = 9 ∨ u = 12 ∨ u = 22
    · rcases hc with rfl | rfl | rfl
      · exact op114_n04d_has_two_of_first_two _ 8 op114_n04d_nine_three_eight
      · exact op114_bx1_has_two_of_digit _ (2 * 3 + 2) op114_n01d_death_row_twelve_three.2
      · exact op114_n04d_has_two_of_first_two _ 8 op114_n04d_twentytwo_three_eight
    · obtain ⟨i, hi, hf⟩ := op114_n04d_table_units_five 3 (by omega) u hu0 hu
        (fun h => hc (Or.inl h)) (fun h => hc (Or.inr (Or.inl h))) (fun h => hc (Or.inr (Or.inr h)))
      exact op114_n04d_has_two_of_first_two _ (3 + i) hf
  · subst h4
    by_cases h22 : u = 22
    · subst h22
      exact op114_n04d_has_two_of_first_two _ 12 op114_n04d_twentytwo_four_twelve
    · obtain ⟨i, hi, hf⟩ := op114_n04d_table_units_six 4 (by omega) u hu0 hu h22
      exact op114_n04d_has_two_of_first_two _ (4 + i) hf
  · obtain ⟨i, hi, hf⟩ := op114_n04d_table_units_seven j h5 u hu0 hu
    exact op114_n04d_has_two_of_first_two _ (j + i) hf

/-- THE TARGET INSTANCE OF THE UNIT THEOREM: `4 ^ (3 · (u·3^j) + 1)` has a ternary digit 2 for every chart `j ≥ 2`
and every unit `0 < u < 27`.
LABEL: NEW (op114_n04d_all_units + BX1 `op114_bx1_has_two_one_iff`). -/
-- LABEL: NEW (op114_n04d_all_units + BX1 op114_bx1_has_two_one_iff)
theorem op114_n04d_all_units_target (j : Nat) (hj : 2 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27) :
    hasTernaryTwo (4 ^ (3 * (u * 3 ^ j) + 1)) = true :=
  (op114_bx1_has_two_one_iff (u * 3 ^ j)).2 (op114_n04d_all_units j hj u hu0 hu)

/-- The target instance of the family `u = 3`: `4 ^ (3 · 3 · 3^j + 1)` has a ternary digit 2 for every `j ≥ 2`.
LABEL: NEW (op114_n04d_family_three + op114_n04d_target_of_first_two). -/
-- LABEL: NEW (op114_n04d_family_three + op114_n04d_target_of_first_two)
theorem op114_n04d_target_family_three (j : Nat) (hj : 2 ≤ j) :
    hasTernaryTwo (4 ^ (3 * (3 * 3 ^ j) + 1)) = true :=
  op114_n04d_target_of_first_two (3 * 3 ^ j) (j + 4) (op114_n04d_family_three j hj)

/-- The target instance of the family `u = 9`: `4 ^ (3 · 9 · 3^j + 1)` has a ternary digit 2 for every `j ≥ 3`.
LABEL: NEW (op114_n04d_family_nine + op114_n04d_target_of_first_two). -/
-- LABEL: NEW (op114_n04d_family_nine + op114_n04d_target_of_first_two)
theorem op114_n04d_target_family_nine (j : Nat) (hj : 3 ≤ j) :
    hasTernaryTwo (4 ^ (3 * (9 * 3 ^ j) + 1)) = true :=
  op114_n04d_target_of_first_two (9 * 3 ^ j) (j + 5) (op114_n04d_family_nine j hj)

/-- The target instance of the family `u = 19`: `4 ^ (3 · 19 · 3^j + 1)` has a ternary digit 2 for every `j ≥ 3`.
LABEL: NEW (op114_n04d_family_nineteen + op114_n04d_target_of_first_two). -/
-- LABEL: NEW (op114_n04d_family_nineteen + op114_n04d_target_of_first_two)
theorem op114_n04d_target_family_nineteen (j : Nat) (hj : 3 ≤ j) :
    hasTernaryTwo (4 ^ (3 * (19 * 3 ^ j) + 1)) = true :=
  op114_n04d_target_of_first_two (19 * 3 ^ j) (j + 4) (op114_n04d_family_nineteen j hj)

/-- The target instance of the family `u = 22`: `4 ^ (3 · 22 · 3^j + 1)` has a ternary digit 2 for every `j ≥ 5`.
LABEL: NEW (op114_n04d_family_twentytwo + op114_n04d_target_of_first_two). -/
-- LABEL: NEW (op114_n04d_family_twentytwo + op114_n04d_target_of_first_two)
theorem op114_n04d_target_family_twentytwo (j : Nat) (hj : 5 ≤ j) :
    hasTernaryTwo (4 ^ (3 * (22 * 3 ^ j) + 1)) = true :=
  op114_n04d_target_of_first_two (22 * 3 ^ j) (j + 6) (op114_n04d_family_twentytwo j hj)

/-- STATEMENT (B) ON THE CLASSES MOD 81: for every chart `j ≥ 2` and every natural `u` whose class `u % 81` is not
quiet in the table `4 · (u % 81) · 16` (not one of the sixteen survivor classes), the sheet `4 · Z_(u·3^j)` has a
ternary digit 2 — with no bound on `u`.
LABEL: NEW (op114_n04d_class_kill + op114_n04d_has_two_of_first_two). -/
-- LABEL: NEW (op114_n04d_class_kill + op114_n04d_has_two_of_first_two)
theorem op114_n04d_class_has_two (j : Nat) (hj : 2 ≤ j) (u : Nat)
    (hnc : ¬ sz2QuietBelow (4 * (u % 81) * 16) 4) :
    hasTernaryTwo (4 * op114_bx1_Z (u * 3 ^ j)) = true := by
  obtain ⟨i, hi, hf⟩ := op114_n04d_class_kill j hj u hnc
  exact op114_n04d_has_two_of_first_two (u * 3 ^ j) (j + i) hf

/-- THE TARGET INSTANCE ON THE CLASSES MOD 81: `4 ^ (3 · (u·3^j) + 1)` has a ternary digit 2 for every chart `j ≥ 2`
and every natural `u` outside the sixteen survivor classes mod 81.
LABEL: NEW (op114_n04d_class_has_two + BX1 `op114_bx1_has_two_one_iff`). -/
-- LABEL: NEW (op114_n04d_class_has_two + BX1 op114_bx1_has_two_one_iff)
theorem op114_n04d_class_target (j : Nat) (hj : 2 ≤ j) (u : Nat)
    (hnc : ¬ sz2QuietBelow (4 * (u % 81) * 16) 4) :
    hasTernaryTwo (4 ^ (3 * (u * 3 ^ j) + 1)) = true :=
  (op114_bx1_has_two_one_iff (u * 3 ^ j)).2 (op114_n04d_class_has_two j hj u hnc)

/-- BOTH TREES AT EVERY CHART `j ≥ 2`: for a unit `0 < u < 27` outside `7, 12, 16, 21, 22` (the survivors of the
first tree, N01A) the index `m = u · 3^j` dies in the first tree, and it dies in the second tree whenever it is
outside `3, 4, 9, 12, 19, 22`; so for `m = u · 3^j` with `u` outside `3, 4, 7, 9, 12, 16, 19, 21, 22` both powers
`4 ^ (3m)` and `4 ^ (3m+1)` have a ternary digit 2.
LABEL: NEW (N01A `op114_n01a_target_units` + op114_n04d_all_units_target). -/
-- LABEL: NEW (N01A op114_n01a_target_units + op114_n04d_all_units_target)
theorem op114_n04d_both_trees (j : Nat) (hj : 2 ≤ j) (u : Nat) (hu0 : 0 < u) (hu : u < 27)
    (h3 : u ≠ 3) (h4 : u ≠ 4) (h7 : u ≠ 7) (h9 : u ≠ 9) (h12 : u ≠ 12) (h16 : u ≠ 16)
    (h19 : u ≠ 19) (h21 : u ≠ 21) (h22 : u ≠ 22) :
    hasTernaryTwo (4 ^ (3 * (u * 3 ^ j))) = true ∧ hasTernaryTwo (4 ^ (3 * (u * 3 ^ j) + 1)) = true :=
  ⟨op114_n01a_target_units j hj u hu0 hu h7 h12 h16 h21 h22,
    op114_n04d_all_units_target j hj u hu0 hu⟩

#print axioms op114_n04d_E_two_residue_five
#print axioms op114_n04d_E_three_residue_six
#print axioms op114_n04d_E_four_residue_seven
#print axioms op114_n04d_E_four_residue_six
#print axioms op114_n04d_E_residue_six
#print axioms op114_n04d_E_five_residue_seven
#print axioms op114_n04d_E_residue_seven
#print axioms op114_n04d_transfer
#print axioms op114_n04d_rows_table
#print axioms op114_n04d_table_kill
#print axioms op114_n04d_table_quiet
#print axioms op114_n04d_survivors_iff
#print axioms op114_n04d_table_iff
#print axioms op114_n04d_table_nonlinear
#print axioms op114_n04d_least
#print axioms op114_n04d_table_dichotomy
#print axioms op114_n04d_table_four_classes
#print axioms op114_n04d_table_four_data
#print axioms op114_n04d_table_five_data
#print axioms op114_n04d_table_six_data
#print axioms op114_n04d_table_seven_data
#print axioms op114_n04d_survivors_four
#print axioms op114_n04d_survivors_five
#print axioms op114_n04d_survivors_six
#print axioms op114_n04d_survivors_seven
#print axioms op114_n04d_table_units
#print axioms op114_n04d_table_units_five
#print axioms op114_n04d_table_units_six
#print axioms op114_n04d_table_units_seven
#print axioms op114_n04d_table_mod
#print axioms op114_n04d_class_survivors_iff
#print axioms op114_n04d_class_kill
#print axioms op114_n04d_zone_two_rows
#print axioms op114_n04d_three_two_six
#print axioms op114_n04d_four_two_seven
#print axioms op114_n04d_nine_two_seven
#print axioms op114_n04d_twelve_two_seven
#print axioms op114_n04d_nineteen_two_eight
#print axioms op114_n04d_twentytwo_two_eight
#print axioms op114_n04d_nine_three_eight
#print axioms op114_n04d_twentytwo_three_eight
#print axioms op114_n04d_zone_four_rows
#print axioms op114_n04d_twentytwo_four_twelve
#print axioms op114_n04d_family_three
#print axioms op114_n04d_family_nine
#print axioms op114_n04d_family_nineteen
#print axioms op114_n04d_family_twentytwo
#print axioms op114_n04d_has_two_of_first_two
#print axioms op114_n04d_target_of_first_two
#print axioms op114_n04d_target_units
#print axioms op114_n04d_all_units
#print axioms op114_n04d_all_units_target
#print axioms op114_n04d_target_family_three
#print axioms op114_n04d_target_family_nine
#print axioms op114_n04d_target_family_nineteen
#print axioms op114_n04d_target_family_twentytwo
#print axioms op114_n04d_class_has_two
#print axioms op114_n04d_class_target
#print axioms op114_n04d_both_trees
