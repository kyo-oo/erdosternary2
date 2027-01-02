-- Operation 114, seat N06B (round 6: STATEMENT (B) FOR EVERY INDEX WHOSE UNIT PART IS BELOW 81): the B-socket
-- front of the units below 81, the remaining second-tree charts below that front, and the target instances
-- `4 ^ (3m + 1)` on the family.
-- Repository mathematics only (GST framework): the repunit state `Z_m` of BX1RepunitReductionLaw
-- (`9 · Z_m + 1 = 64 ^ m`, the row identification `op114_bx1_has_two_one_iff`, `op114_bx1_has_two_of_digit`), the
-- chart unit `E_j = Z_(3^j) / 3^j` of B2SpineLaw (`op114_b2_E_mul`, `op114_b2_digit_shift`), the chart socket
-- `op114_n01c_socket_B` of N01CSocketLaw (an UNPROVED INPUT, never proved here) with its death row
-- `op114_n01c_B_death_row` / `op114_n01c_B_has_two_of_trit`, its trit transport `op114_n01c_mul_trit` (trit `q` of
-- `4 · u · E_j` is trit `q` of `4 · u · E_q` for `q < j + 2`), its first B-socket trit `op114_n01c_QB` and its unit
-- decomposition `op114_n01c_unit` on the 3-adic valuation `op114_a2_v3` of A2BinomialLaw, the least-trit lemma
-- `op114_n04d_least` and the first-2 rows of the unit 22 of N04DSecondTreeUnitsLaw, the nine small instances of the
-- second tree `op114_n05b_small_*_B`, the restricted remaining-charts input `op114_n05b_remaining_charts_B_restricted`
-- and the master law `op114_n05b_target_of_remaining` of N05BChartMasterLaw, the digit congruence
-- `my49_digit3_congr` of MY49QuietTilingLaw, and the monolith's `hasTernaryTwo_of_digit`.
-- THE ROUTE: the family is `{u · 3^j : u a unit below 81, j ≥ 0}`.  The B-socket `op114_n01c_socket_B` is an unproved
-- input, but its FINITE FRONT on the 54 units below 81 is decidable: the first B-socket trits are `QB(u) ≤ 7`
-- (the bound is attained by `u = 28` only).  By N01C `op114_n01c_B_death_row` the front settles every chart
-- `j ≥ QB(u) − 1` of each unit; the REMAINING charts `j ≤ QB(u) − 2` (44 of them, on the 18 units
-- `1, 4, 10, 13, 19, 22, 28, 31, 37, 40, 46, 49, 55, 58, 64, 67, 73, 76`; `(u, j) = (1, 0)` is the paid exception
-- `4 · Z_1 = 28 = 1001_3`) are decided entry by entry: a row `r` of the sheet `4 · Z_m` is read off the residue
-- `64 ^ m % (9 · 3 ^ (r + 1))` (`op114_n06b_digit_B_of_residue`), computed by splitting the exponent with
-- `Nat.pow_mul` / `Nat.pow_mod` (chains of at most three factors; every literal exponent decided is at most 256, the
-- largest modulus is `9 · 3 ^ 16`).  Twelve of the 44 charts are already on the branch (N05B's small instances at
-- `j ≤ 1`, N04D's rows of the unit 22 at `j = 2, 3, 4`) and are reused.
-- THE FRONT AS ONE TABLE: trit `q ≤ 7` of `4 · u · E_q` is row `7 + q` of `4 · u · ((R − 1) / 9)` where
-- `R = 64 ^ (3 ^ 7) % (9 · 3 ^ 15) = 56116234` (`op114_n06b_B_trits_of_residue`: N01C's transport to the chart 7,
-- B2's digit shift, the residue bridge); so the 54 units are decided by ONE kernel table on the number
-- `4 · u · 2851` (`op114_n06b_table_front`, `op114_n06b_table_small`; `6235137 / 3 ^ 7 = 2851`, the residue
-- of `E 7` modulo `3 ^ 8`), and the 18 front trits are its trits.
-- Tactics: exact, refine, obtain, rcases, rw, by_cases, by_contra, omega, ring (one rearrangement of products),
-- decide on closed numerals and on the bounded quantifiers `∀ u < 81`, `∀ q < 8`, `∀ q < 7`, `∀ q < 2`.
-- No sorry / admit / axiom / native_decide / set_option.
-- Every theorem is preceded by a `-- LABEL: NEW (...)` line naming what it combines or decides.
--
-- THE TARGET (every `4^K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE.  What is proved: statement (B) for
-- every index `m ≥ 2` whose unit part `m / 3 ^ (v3 m)` is below 81, i.e. for the 54 geometric families `u · 3^j`,
-- and the target instance `4 ^ (3m + 1)` on them; and the consequence for the master law of N05B: its second-tree
-- input `op114_n05b_remaining_charts_B_restricted` (units `27 ≤ u`) is replaced by the input on the units `81 ≤ u`
-- alone (`op114_n06b_remaining_B_shrinks`, `op114_n06b_target_of_remaining_81`).  What remains: the units
-- `u ≥ 81` — for them the B-socket is still an unproved input and their remaining charts `j ≤ QB(u) − 2` are
-- undecided (by calculation: the front of the units below 243 is 9, at `u = 109`; the smallest index left to the
-- shrunk input is `m = 82`).  The first tree (statement (A)) is not treated here; `(K ≡ 2 mod 3)` is dead for every
-- `K` by MY21 `op114_my21_dead_class`, not restated.
--
-- CONTENTS:
--   §1 READING THE ROWS OF THE SHEET OFF A RESIDUE: `Z_m % 3^L = ((64 ^ m % (9 · 3^L) − 1) / 9) % 3^L`; the split
--      of a residue and its chains of two, three factors; row `r` of `4 · Z_m` from the residue; the B-socket trits
--      `q ≤ Q` of `u` as the rows `Q + q` of `4 · u · ((R − 1)/9)`, `R = 64 ^ (3^Q) % (9 · 3^(2Q+1))`; the digit
--      shift by a division (`trit q of x / 3^k is row k + q of x`) and the trits `q < 8` on the table number
--   §2 THE B-SOCKET FRONT OF THE UNITS BELOW 81: the tower residue of level 15, the front table (one kernel table
--      for the 54 units and their 8 trits), the existential front `∃ q ≤ 7`, its chart form, the first B-socket
--      trit `QB(u) ≤ 7` in the vocabulary of N01C, the sharpness at `u = 28` (`QB(28) = 7`), the charts `j ≥ 6`
--   §3 THE FRONT TRITS of the 18 units with a remaining chart, kernel-decided
--   §4 THE REMAINING CHARTS (`j ≤ QB(u) − 2`): 32 death rows of the sheet, kernel-decided (12 are on the branch)
--   §5 THE CHART THEOREMS: every chart of every unit below 81 dies in the second tree, except `(u, j) = (1, 0)`
--   §6 THE UNIT-PART THEOREMS (`m / 3 ^ (v3 m) < 81`): (B), the target instances `4 ^ (3m + 1)` and `4 ^ K`,
--      and the master consequence: the second-tree input of N05B shrinks to the units `81 ≤ u`
--
-- DUPLICATE CHECK (branch head d176de10; `bash $S/dupcheck.sh "<regex>"`; digests grepped; N01C, N04D, N05B, BX1, A2,
-- N05D (pre-check worktree) read):
--   "op114_n06b|op114_n05d"  ->  no hit: the prefixes are free on the branch (N05DUnitPartLaw is in pre-check, not on
--       the branch at the time of writing; this file imports nothing of it).
--   "unit_part|m / 3 \^ op114_a2_v3 m <|socket_front|remaining_B|charts_B_units"  ->  no hit on the branch.  No
--       statement about the unit part of an index; no socket front; the digest R3 mentions "unit part" for
--       `4 ^ (3^s) − 1` only.
--   "op114_n01c_QB|socket_B"  ->  N01C `op114_n01c_socket_B` (the unproved input), `op114_n01c_QB_spec` (the
--       first B-socket trit is a B-socket trit and the least one), `op114_n01c_B_chart_bound_of_socket`,
--       `op114_n01c_B_reduction` (under the socket, (B) reduces to the charts `j + 2 ≤ QB(u)`); N05B
--       `op114_n05b_aux_chart_B_iff`, `op114_n05b_target_of_remaining` (the master law with the restricted input).
--       Nothing on the branch decides a B-socket trit or bounds `QB(u)`: the front `op114_n06b_B_socket_front`
--       (`∃ q ≤ 7`), `op114_n06b_QB_le_seven` (`QB(u) ≤ 7` for `u < 81`) and `op114_n06b_QB_twentyeight`
--       (`QB(28) = 7`) are NEW.
--   "small_.*_B|first2 \(4 \* op114_bx1_Z"  ->  N05B `op114_n05b_small_one_three_B / _four_B / _twelve_B / _ten_B /
--       _thirteen_B / _nineteen_B / _fiftyseven_B / _twentytwo_B / _sixtysix_B` (the charts `j ≤ 1` of the units
--       `1, 4, 10, 13, 19, 22` in the second tree) and N04D `op114_n04d_twentytwo_two_eight / _three_eight /
--       _four_twelve` (the unit 22 at `j = 2, 3, 4`), N04D's other first-2 rows (units 3, 4, 9, 12, 19 at the
--       charts 2, 3, 4).  These twelve rows are REUSED here, not restated.  N04D `op114_n04d_all_units` settles
--       the units `u < 27` at `j ≥ 2` only; N05B's header names "the unit 28 at its charts `j ≤ 5`" as the smallest
--       remaining instance of the second tree.
--   "op114_bx1_Z \(28|46|55|49|31|76|73|58|37|67|64" and "4 \* op114_bx1_Z \(28|…|64"  ->  no hit: no row of the
--       sheets of the units `28, 31, 37, 46, 49, 55, 58, 64, 67, 73, 76` is on the branch.  The 32 death rows of §4
--       (the units `4, 19, 28, 31, 37, 40, 46, 49, 55, 58, 64, 67, 73, 76` at their remaining charts) are NEW.
--   "Z_mod|pow_mod_split|residue_two|residue_three|digit_B_of_residue|trit_of_residue"  ->  N01A
--       `op114_n01a_E_residue_four`, `op114_n01a_seven_residue_*`, B2 `op114_b2_E_residue_two` (residues of `E_j`
--       and of `7 · E_j`), C3TwoScale `op114_c3_Z_mod_three` (`Z_m % 3 = m % 3`), QW1 `op114_qw1_trit_of_residue`
--       (a trit of `b / 3^j`).  The residue bridge `op114_n06b_Z_mod` (every level `L`, through the residue of
--       `64 ^ m`), the split of a residue, the row of the sheet from the residue and the trits of a unit through the
--       tower residue are on the branch in no file; they are NEW here.  (N05D's pre-check file carries the same
--       bridges under its prefix `op114_n05d_`; it is not on the branch, so they are proved here again.)
--   "3 \^ 15|56116234|6235137|E 7"  ->  no hit (the residues of `E_j` on the branch stop at `3 ^ 7`: N04D
--       `op114_n04d_E_residue_seven`); the tower residue of level 15 is NEW.
--   "remaining_charts_B|target_of_remaining|target_of_all_inputs"  ->  N05B `op114_n05b_remaining_charts_B`,
--       `_remaining_charts_B_restricted` (the inputs), `op114_n05b_target_of_remaining`,
--       `op114_n05b_target_of_all_inputs(_chart_route)` (the master laws).  The shrunken input
--       `op114_n06b_remaining_charts_B_81` (units `81 ≤ u`), its equivalence with the restricted input
--       (`op114_n06b_remaining_B_shrinks`) and the master law with it (`op114_n06b_target_of_remaining_81`,
--       `op114_n06b_target_of_socket_sets_81`) are NEW: N05B's input ranges over the units `27 ≤ u`.
--   "u < 81"  ->  N03C `op114_n03c_exit_one_four / _not_bad_one_four`, N05C `op114_n05c_*` (the residual side: exits
--       of chart worlds with origin below 81 — another object); nothing on the sheet `4 · Z`.
--   Why every theorem below is new: the B-socket front below 81, its single-table form, the 18 front trits, the 32
--   death rows, the chart theorem of the second tree for the units below 81, the unit-part theorem of statement (B)
--   with its target instances, and the shrink of N05B's second-tree input to the units `81 ≤ u` are stated in no file
--   of the branch; the nearest statements (N04D `op114_n04d_all_units`: units `u < 27` at `j ≥ 2`; N05B
--   `op114_n05b_small_*_B`: nine charts `j ≤ 1`; N01C `op114_n01c_B_reduction`: the reduction under the unproved
--   socket) are used, not restated.
--
-- CALCULATION (scripts/swarm/calc/N06BUnitPart81BLaw.py, python3 -I, 31 checks, 0 failures; `Z m % 3^L = ((64^m %
-- (9 · 3^L) − 1) / 9) % 3^L` checked against `Z m` on 126 indices × 7 levels):
--   THE B-SOCKET FRONT `QB(u)` (the first q with `digit3 (4 · u · E q) q = 2`) for the 54 units u = 1, 2, 4, 5, 7, 8,
--   10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 29, 31, 32, 34, 35, 37, 38, 40, 41, 43, 44, 46, 47, 49, 50,
--   52, 53, 55, 56, 58, 59, 61, 62, 64, 65, 67, 68, 70, 71, 73, 74, 76, 77, 79, 80:
--   3, 0, 4, 0, 1, 0, 2, 0, 2, 0, 1, 0, 4, 0, 6, 0, 1, 0, 7, 0, 4, 0, 1, 0, 2, 0, 2, 0, 1, 0, 4, 0, 3, 0, 1, 0, 6, 0,
--   3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 0, 4, 0, 1, 0 — maximum 7 (u = 28 only); `digit3 (4 · Z_(u · 3^j)) (j + QB(u)) = 2`
--   whenever `QB(u) < j + 2` (u < 81, j < 9).  The tower residue `64 ^ (3 ^ 7) % (9 · 3 ^ 15) = 56116234`,
--   `(56116234 − 1) / 9 = 6235137 = Z(3^7) % 3 ^ 15`; `digit3 (4 · u · E q) q = digit3 (4 · u · 6235137) (7 + q)` on
--   the 54 units × 8 trits; every unit below 81 has a 2 among the rows 7..14 of `4 · u · 6235137`; the 36 units
--   outside the list below have one among the rows 7, 8; the rows 7..13 of `4 · 28 · 6235137` are not 2 and row 14 is.
--   (E 7 % 3 ^ 8 = 2851, trits 0..7 of `E 7` read 1, 2, 2, 0, 0, 1, 2, 1 from trit 0 upward.)
--   THE UNITS WITH A REMAINING CHART (`QB(u) ≥ 2`, 18 units) and their charts `j ≤ QB(u) − 2` with the death row of
--   the sheet `4 · Z_(u · 3^j)` (first row with digit 2):
--     u =  1 (QB 3): j = 1 → 5;                         u = 28 (QB 7): j = 0..5 → 3, 4, 6, 8, 10, 15;
--     u =  4 (QB 4): j = 0..2 → 8, 4, 7;                u = 31 (QB 4): j = 0..2 → 7, 10, 10;
--     u = 10 (QB 2): j = 0 → 4;                         u = 37 (QB 2): j = 0 → 3;
--     u = 13 (QB 2): j = 0 → 7;                         u = 40 (QB 2): j = 0 → 8;
--     u = 19 (QB 4): j = 0..2 → 2, 4, 8;                u = 46 (QB 4): j = 0..2 → 2, 5, 9;
--     u = 22 (QB 6): j = 0..4 → 2, 5, 8, 8, 12;         u = 49 (QB 3): j = 0, 1 → 2, 5;
--                                                      u = 55 (QB 6): j = 0..4 → 13, 11, 6, 9, 12;
--                                                      u = 58 (QB 3): j = 0, 1 → 3, 9;
--                                                      u = 64 (QB 2): j = 0 → 7;   u = 67 (QB 2): j = 0 → 3;
--                                                      u = 73 (QB 3): j = 0, 1 → 2, 5;
--                                                      u = 76 (QB 4): j = 0..2 → 2, 4, 9.
--   44 remaining charts; the deepest is `(u, j) = (28, 5)`: `m = 6804`, death row 15, rows 0..15 of `4 · Z_m` read
--   `0000010100001002`.  Every remaining chart dies at or above its first nonlinear row `2j + 2` (its spine rows
--   carry no 2 — that is what "remaining" means).  Twelve of the 44 are on the branch: N05B's `(1, 1), (4, 0),
--   (4, 1), (10, 0), (13, 0), (19, 0), (19, 1), (22, 0), (22, 1)` and N04D's `(22, 2), (22, 3), (22, 4)`.
--   On the charts `j ≥ QB(u) − 1` the death row is `j + QB(u)` (settled by the front).
--   CORRECTION RECORDED: the brief grouped the remaining charts as "u = 28: j ≤ 5; u = 22, 55: j ≤ 4; u = 4, 19, 31,
--   46, 76: j ≤ 2; u = 1, 7, 16, 25, 34, 43, 52, 61, 70, 79: j = 0 only; u = 10, 13, 37, 40, 64, 67: j = 0 only".
--   The exact list is the one above: the units `7, 16, 25, 34, 43, 52, 61, 70, 79` have `QB = 1` and NO remaining
--   chart (the front kills every chart `j ≥ 0`), and the units `49, 58, 73` (`QB = 3`) have the charts `j = 0, 1`.
--   THE UNIT-PART THEOREM on the range `m < 3^8 = 6561`: all 296 indices with unit part below 81 are computed; all
--   295 with `m ≥ 2` have a digit 2 in `4 · Z_m`; `m = 1` is among them (`4 · Z_1 = 28` has no digit 2: the
--   hypothesis `2 ≤ m` is needed — `4 ^ (3 · 1 + 1) = 4 ^ 4 = 256 = 100111_3`).  The target instance
--   `4 ^ (3m + 1)` computed directly on the powers: all 188 indices `2 ≤ m < 3^6` with unit part below 81 have a
--   digit 2 (256 exponents `5 ≤ K < 10000` with `K = 3m + 1`).  Among the 6559 indices `2 ≤ m < 3^8`, 6264 have unit
--   part `≥ 81` (the shrunk input) and 295 unit part below 81 (settled here).  For the units `81 < u < 243` the
--   front is 9 (`u = 109`); they leave 109 charts to the shrunk input; the smallest index left to it is `m = 82`.
import ErdosTernary2
import MY49QuietTilingLaw
import BX1RepunitReductionLaw
import A2BinomialLaw
import B2SpineLaw
import N01CSocketLaw
import N04DSecondTreeUnitsLaw
import N05BChartMasterLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 1. Reading the rows of the sheet `4 · Z_m` off a residue of `64 ^ m` -/

/-- **THE ROWS OF `Z_m` THROUGH A RESIDUE.**  `9 · Z_m + 1 = 64 ^ m`, so `Z_m = (64 ^ m − 1) / 9`: the rows
`0 .. L−1` of `Z_m` are the rows of `(R − 1) / 9`, where `R` is the residue of `64 ^ m` modulo `9 · 3 ^ L`. -/
-- LABEL: NEW (op114_bx1_Z_pow + Nat.div_add_mod: the residue bridge of this file)
theorem op114_n06b_Z_mod (m L R : Nat) (h : 64 ^ m % (9 * 3 ^ L) = R) :
    op114_bx1_Z m % 3 ^ L = ((R - 1) / 9) % 3 ^ L := by
  have hz := op114_bx1_Z_pow m
  have hdm : 9 * (3 ^ L * (64 ^ m / (9 * 3 ^ L))) + 64 ^ m % (9 * 3 ^ L) = 64 ^ m := by
    have hd := Nat.div_add_mod (64 ^ m) (9 * 3 ^ L)
    rw [Nat.mul_assoc 9 (3 ^ L) (64 ^ m / (9 * 3 ^ L))] at hd
    exact hd
  rw [h] at hdm
  obtain ⟨A, hA⟩ : ∃ A, 3 ^ L * (64 ^ m / (9 * 3 ^ L)) = A := ⟨_, rfl⟩
  rw [hA] at hdm
  obtain ⟨P, hP⟩ : ∃ P, 64 ^ m = P := ⟨_, rfl⟩
  rw [hP] at hdm hz
  have hkey : op114_bx1_Z m = (R - 1) / 9 + A := by omega
  rw [hkey, ← hA, Nat.add_mul_mod_self_left]

/-- **THE SPLIT OF A RESIDUE**: `a ^ (b · c) % M = (a ^ b % M) ^ c % M` (core `Nat.pow_mul`, `Nat.pow_mod`): a
residue of a power with a large exponent is computed from residues whose literal exponents stay small. -/
-- LABEL: NEW (core Nat.pow_mul + Nat.pow_mod)
theorem op114_n06b_pow_mod_split (a b c M : Nat) : a ^ (b * c) % M = (a ^ b % M) ^ c % M := by
  rw [Nat.pow_mul a b c, Nat.pow_mod (a ^ b) c M]

/-- A chain of two splits: from the residues `R1` of `a ^ b` and `R2` of `R1 ^ c`. -/
-- LABEL: NEW (op114_n06b_pow_mod_split twice)
theorem op114_n06b_residue_two (a b c M R1 R2 : Nat) (h1 : a ^ b % M = R1) (h2 : R1 ^ c % M = R2) :
    a ^ (b * c) % M = R2 := by
  rw [op114_n06b_pow_mod_split a b c M, h1, h2]

/-- A chain of three splits (the longest chain used below: `28 · 3 ^ 5 = 28 · (81 · 3)`). -/
-- LABEL: NEW (op114_n06b_pow_mod_split three times)
theorem op114_n06b_residue_three (a b c d M R1 R2 R3 : Nat) (h1 : a ^ b % M = R1) (h2 : R1 ^ c % M = R2)
    (h3 : R2 ^ d % M = R3) : a ^ (b * (c * d)) % M = R3 := by
  rw [op114_n06b_pow_mod_split a b (c * d) M, op114_n06b_pow_mod_split (a ^ b % M) c d M, h1, h2, h3]

/-- **ROW `r` OF THE SHEET `4 · Z_m` FROM THE RESIDUE**: if `r < L` and `64 ^ m ≡ R (mod 9 · 3 ^ L)`, row `r` of
`4 · Z_m` is row `r` of `4 · ((R − 1) / 9)`. -/
-- LABEL: NEW (op114_n06b_Z_mod + Nat.mul_mod + my49_digit3_congr)
theorem op114_n06b_digit_B_of_residue (m L r R : Nat) (hr : r < L) (h : 64 ^ m % (9 * 3 ^ L) = R)
    (hd : digit3 (4 * ((R - 1) / 9)) r = 2) : digit3 (4 * op114_bx1_Z m) r = 2 := by
  have hz := op114_n06b_Z_mod m L R h
  have hc : (4 * op114_bx1_Z m) % 3 ^ L = (4 * ((R - 1) / 9)) % 3 ^ L := by
    rw [Nat.mul_mod 4 (op114_bx1_Z m) (3 ^ L), hz, ← Nat.mul_mod 4 ((R - 1) / 9) (3 ^ L)]
  exact (my49_digit3_congr (4 * op114_bx1_Z m) (4 * ((R - 1) / 9)) L r hc hr).trans hd

/-- **THE B-SOCKET TRITS OF A UNIT THROUGH THE TOWER RESIDUE.**  Trit `q ≤ Q` of `4 · u · E_q` is trit `q` of
`4 · u · E_Q` (N01C's transport, `q < Q + 2`), which is row `Q + q` of `3 ^ Q · (4 · u · E_Q) = 4 · u · Z_(3^Q)`
(B2), whose rows below `2Q + 1` are the rows of `4 · u · ((R − 1) / 9)` for the residue `R` of `64 ^ (3 ^ Q)`
modulo `9 · 3 ^ (2Q + 1)`.  One residue decides the trits `0 .. Q` of every unit. -/
-- LABEL: NEW (op114_n01c_mul_trit + op114_b2_E_mul + op114_b2_digit_shift + op114_n06b_Z_mod + my49_digit3_congr)
theorem op114_n06b_B_trits_of_residue (Q u q R : Nat) (h : 64 ^ 3 ^ Q % (9 * 3 ^ (2 * Q + 1)) = R)
    (hq : q < Q + 1) : digit3 (4 * u * op114_b2_E q) q = digit3 (4 * u * ((R - 1) / 9)) (Q + q) := by
  have hz := op114_n06b_Z_mod (3 ^ Q) (2 * Q + 1) R h
  have hmul : 3 ^ Q * (4 * u * op114_b2_E Q) = 4 * u * op114_bx1_Z (3 ^ Q) := by
    rw [← op114_b2_E_mul Q]
    ring
  have hc : (4 * u * op114_bx1_Z (3 ^ Q)) % 3 ^ (2 * Q + 1) = (4 * u * ((R - 1) / 9)) % 3 ^ (2 * Q + 1) := by
    rw [Nat.mul_mod (4 * u) (op114_bx1_Z (3 ^ Q)) (3 ^ (2 * Q + 1)), hz,
      ← Nat.mul_mod (4 * u) ((R - 1) / 9) (3 ^ (2 * Q + 1))]
  have hQ : digit3 (4 * u * op114_b2_E q) q = digit3 (4 * u * op114_b2_E Q) q :=
    (op114_n01c_mul_trit (4 * u) Q q (by omega)).symm
  rw [hQ, ← op114_b2_digit_shift Q q (4 * u * op114_b2_E Q), hmul]
  exact my49_digit3_congr (4 * u * op114_bx1_Z (3 ^ Q)) (4 * u * ((R - 1) / 9)) (2 * Q + 1) (Q + q) hc (by omega)

/-! ## 2. The B-socket front of the units below 81: one tower residue, one table -/

/-- **THE TOWER RESIDUE OF LEVEL 15**: `64 ^ (3 ^ 7) ≡ 56116234 (mod 9 · 3 ^ 15)`, i.e. `Z_(3^7) ≡ 6235137
(mod 3 ^ 15)`; `3 ^ 7 = 81 · 27` is split with `Nat.pow_mul` / `Nat.pow_mod` (literal exponents 81 and 27). -/
-- LABEL: NEW (kernel numeral; the exponent 3 ^ 7 split as 81 · 27)
theorem op114_n06b_tower_residue_fifteen : 64 ^ 3 ^ 7 % (9 * 3 ^ (2 * 7 + 1)) = 56116234 := by
  rw [show (3 ^ 7 : Nat) = 81 * 27 from by decide]
  have h1 : 64 ^ 81 % (9 * 3 ^ (2 * 7 + 1)) = 98800642 := by decide
  have h2 : 98800642 ^ 27 % (9 * 3 ^ (2 * 7 + 1)) = 56116234 := by decide
  exact op114_n06b_residue_two 64 81 27 (9 * 3 ^ (2 * 7 + 1)) 98800642 56116234 h1 h2

/-- **THE DIGIT SHIFT BY A DIVISION**: trit `q` of `x / 3 ^ k` is row `k + q` of `x` (core `Nat.div_div`,
`Nat.pow_add`). -/
-- LABEL: NEW (core Nat.div_div + Nat.pow_add)
theorem op114_n06b_digit_div_pow (x q k : Nat) : digit3 (x / 3 ^ k) q = digit3 x (k + q) := by
  unfold digit3
  rw [Nat.div_div, ← Nat.pow_add]

/-- **THE B-SOCKET TRITS BELOW 8 ON ONE TABLE NUMBER**: for `q < 8`, trit `q` of `4 · u · E_q` is trit `q` of
`4 · u · ((R − 1) / 9) / 3 ^ 7` with `R = 64 ^ (3 ^ 7) % (9 · 3 ^ 15) = 56116234` (the rows `7 + q` of
`op114_n06b_B_trits_of_residue`, shifted down by `op114_n06b_digit_div_pow`).  The table number is
`4 · u · 2851` (`6235137 / 3 ^ 7 = 2851`, the residue of `E 7` modulo `3 ^ 8`). -/
-- LABEL: NEW (op114_n06b_B_trits_of_residue + op114_n06b_digit_div_pow)
theorem op114_n06b_B_trits_table (u q : Nat) (hq : q < 8) :
    digit3 (4 * u * op114_b2_E q) q = digit3 (4 * u * ((56116234 - 1) / 9) / 3 ^ 7) q := by
  rw [op114_n06b_B_trits_of_residue 7 u q 56116234 op114_n06b_tower_residue_fifteen (by omega),
    ← op114_n06b_digit_div_pow]

/-- **THE FRONT TABLE**: every unit below 81 has a digit 2 among the trits `0 .. 7` of the table number
`4 · u · 2851` (decided on `4 · u · ((56116234 − 1) / 9) / 3 ^ 7`), i.e. a B-socket trit `q ≤ 7` by
`op114_n06b_B_trits_table`.  Kernel numerals: the 81 indices, 8 trits. -/
-- LABEL: NEW (kernel numerals: the 54 units below 81, 8 trits of the table number 4 · u · 2851)
theorem op114_n06b_table_front : ∀ u < 81, 1 ≤ u → u % 3 ≠ 0 →
    ¬ (∀ q < 8, digit3 (4 * u * ((56116234 - 1) / 9) / 3 ^ 7) q ≠ 2) := by
  decide

/-- **THE SMALL TABLE**: every unit below 81 outside the eighteen units with a remaining chart
(`1, 4, 10, 13, 19, 22, 28, 31, 37, 40, 46, 49, 55, 58, 64, 67, 73, 76`) has a digit 2 among the trits `0, 1` of
the table number `4 · u · 2851`, i.e. a B-socket trit `q ≤ 1` that kills every chart `j ≥ 0`. -/
-- LABEL: NEW (kernel numerals: the 36 units outside the list, 2 trits)
theorem op114_n06b_table_small : ∀ u < 81, 1 ≤ u → u % 3 ≠ 0 →
    (u ≠ 1 ∧ u ≠ 4 ∧ u ≠ 10 ∧ u ≠ 13 ∧ u ≠ 19 ∧ u ≠ 22 ∧ u ≠ 28 ∧ u ≠ 31 ∧ u ≠ 37 ∧ u ≠ 40 ∧ u ≠ 46 ∧
      u ≠ 49 ∧ u ≠ 55 ∧ u ≠ 58 ∧ u ≠ 64 ∧ u ≠ 67 ∧ u ≠ 73 ∧ u ≠ 76) →
    ¬ (∀ q < 2, digit3 (4 * u * ((56116234 - 1) / 9) / 3 ^ 7) q ≠ 2) := by
  decide

/-- The trits `0 .. 6` of `4 · 28 · 2851` are not 2 (the unit 28 has no B-socket trit below 7). -/
-- LABEL: NEW (kernel numerals: the unit 28, 7 trits)
theorem op114_n06b_table_sharp : ∀ q < 7, digit3 (4 * 28 * ((56116234 - 1) / 9) / 3 ^ 7) q ≠ 2 := by
  decide

/-- **THE B-SOCKET FRONT OF THE UNITS BELOW 81**: every unit `1 ≤ u < 81` has a B-socket trit `q ≤ 7` (a trit `q`
with trit `q` of `4 · u · E_q` equal to 2).  This is the finite front of the B-socket `op114_n01c_socket_B` on the
units below 81 (the socket itself is an unproved input). -/
-- LABEL: NEW (op114_n06b_table_front + op114_n04d_least + op114_n06b_B_trits_table)
theorem op114_n06b_B_socket_front (u : Nat) (hu1 : 1 ≤ u) (hu : u < 81) (hu3 : u % 3 ≠ 0) :
    ∃ q : Nat, q ≤ 7 ∧ digit3 (4 * u * op114_b2_E q) q = 2 := by
  obtain ⟨i, hi, hq, h2⟩ := op114_n04d_least 8 (4 * u * ((56116234 - 1) / 9) / 3 ^ 7)
    (op114_n06b_table_front u hu hu1 hu3)
  refine ⟨i, by omega, ?_⟩
  rw [op114_n06b_B_trits_table u i (by omega)]
  exact h2

/-- **THE FRONT ON THE CHARTS**: every unit below 81 has a trit `q ≤ 7` that kills every chart `j ≥ q − 1` at row
`j + q` (N01C `op114_n01c_B_death_row` on the front): the charts `j ≥ QB(u) − 1` of each unit are settled. -/
-- LABEL: NEW (op114_n06b_B_socket_front + op114_n01c_B_death_row)
theorem op114_n06b_B_socket_front_chart (u : Nat) (hu1 : 1 ≤ u) (hu : u < 81) (hu3 : u % 3 ≠ 0) :
    ∃ q : Nat, q ≤ 7 ∧ ∀ j : Nat, q < j + 2 → digit3 (4 * op114_bx1_Z (u * 3 ^ j)) (j + q) = 2 := by
  obtain ⟨q, hq, ht⟩ := op114_n06b_B_socket_front u hu1 hu hu3
  exact ⟨q, hq, fun j hj => op114_n01c_B_death_row u j q hj ht⟩

/-- **EVERY CHART `j ≥ 6` OF EVERY UNIT BELOW 81 DIES AT THE FRONT**: the front trit `q ≤ 7` lies below `j + 2`. -/
-- LABEL: NEW (op114_n06b_B_socket_front + op114_n01c_B_has_two_of_trit)
theorem op114_n06b_charts_above_front (u : Nat) (hu1 : 1 ≤ u) (hu : u < 81) (hu3 : u % 3 ≠ 0) (j : Nat)
    (hj : 6 ≤ j) : hasTernaryTwo (4 * op114_bx1_Z (u * 3 ^ j)) = true := by
  obtain ⟨q, hq, ht⟩ := op114_n06b_B_socket_front u hu1 hu hu3
  exact op114_n01c_B_has_two_of_trit u j q (by omega) ht

/-- **THE FIRST B-SOCKET TRIT OF EVERY UNIT BELOW 81 IS AT MOST 7** (in the vocabulary of N01C: `op114_n01c_QB`
is the least B-socket trit).  So every chart `j ≥ 6` of every unit below 81 lies above the first B-socket trit. -/
-- LABEL: NEW (op114_n06b_B_socket_front + op114_n01c_QB_spec)
theorem op114_n06b_QB_le_seven (u : Nat) (hu1 : 1 ≤ u) (hu : u < 81) (hu3 : u % 3 ≠ 0)
    (h : ∃ q : Nat, digit3 (4 * u * op114_b2_E q) q = 2) : op114_n01c_QB u h ≤ 7 := by
  obtain ⟨q, hq, ht⟩ := op114_n06b_B_socket_front u hu1 hu hu3
  have hle := (op114_n01c_QB_spec u h).2 q ht
  omega

/-- **THE FRONT IS SHARP**: the first B-socket trit of the unit 28 is 7 (trit 7 of `28 · 4 · E_7` is 2, no trit
below it is), so the bound 7 of the front cannot be lowered. -/
-- LABEL: NEW (op114_n06b_table_sharp + op114_n06b_B_trit_twentyeight + op114_n01c_QB_spec)
theorem op114_n06b_QB_twentyeight (h : ∃ q : Nat, digit3 (4 * 28 * op114_b2_E q) q = 2) :
    op114_n01c_QB 28 h = 7 := by
  have hs := op114_n01c_QB_spec 28 h
  have hmin : ∀ q < 7, digit3 (4 * 28 * op114_b2_E q) q ≠ 2 := by
    intro q hq
    rw [op114_n06b_B_trits_table 28 q (by omega)]
    exact op114_n06b_table_sharp q hq
  have hle : op114_n01c_QB 28 h ≤ 7 := hs.2 7 op114_n06b_B_trit_twentyeight
  by_contra hne
  have hlt : op114_n01c_QB 28 h < 7 := by omega
  exact hmin (op114_n01c_QB 28 h) hlt hs.1

/-! ## 3. The front trits of the eighteen units with a remaining chart, kernel-decided -/

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_one : digit3 (4 * 1 * op114_b2_E 3) 3 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 1 3 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_four : digit3 (4 * 4 * op114_b2_E 4) 4 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 4 4 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_ten : digit3 (4 * 10 * op114_b2_E 2) 2 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 10 2 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_thirteen : digit3 (4 * 13 * op114_b2_E 2) 2 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 13 2 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_nineteen : digit3 (4 * 19 * op114_b2_E 4) 4 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 19 4 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_twentytwo : digit3 (4 * 22 * op114_b2_E 6) 6 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 22 6 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_twentyeight : digit3 (4 * 28 * op114_b2_E 7) 7 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 28 7 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_thirtyone : digit3 (4 * 31 * op114_b2_E 4) 4 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 31 4 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_thirtyseven : digit3 (4 * 37 * op114_b2_E 2) 2 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 37 2 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_forty : digit3 (4 * 40 * op114_b2_E 2) 2 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 40 2 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_fortysix : digit3 (4 * 46 * op114_b2_E 4) 4 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 46 4 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_fortynine : digit3 (4 * 49 * op114_b2_E 3) 3 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 49 3 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_fiftyfive : digit3 (4 * 55 * op114_b2_E 6) 6 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 55 6 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_fiftyeight : digit3 (4 * 58 * op114_b2_E 3) 3 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 58 3 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_sixtyfour : digit3 (4 * 64 * op114_b2_E 2) 2 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 64 2 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_sixtyseven : digit3 (4 * 67 * op114_b2_E 2) 2 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 67 2 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_seventythree : digit3 (4 * 73 * op114_b2_E 3) 3 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 73 3 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

-- LABEL: NEW (kernel decision: the front trit of u through the rows 7 + q of 4 · u · ((R − 1)/9),
-- R = 64 ^ (3 ^ 7) mod (9 · 3 ^ 15))
theorem op114_n06b_B_trit_seventysix : digit3 (4 * 76 * op114_b2_E 4) 4 = 2 := by
  rw [op114_n06b_B_trits_of_residue 7 76 4 56116234 op114_n06b_tower_residue_fifteen (by omega)]
  decide

/-! ## 4. The remaining charts `j ≤ QB(u) − 2` of the eighteen units: the death rows of the sheet, kernel-decided
(N05B's small instances and N04D's rows of the unit 22 are reused in §5, not restated) -/

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_four_two : digit3 (4 * op114_bx1_Z (4 * 3 ^ 2)) 7 = 2 := by
  have hres : 64 ^ (4 * 3 ^ 2) % (9 * 3 ^ 8) = 11746 := by decide
  exact op114_n06b_digit_B_of_residue (4 * 3 ^ 2) 8 7 11746 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_nineteen_two : digit3 (4 * op114_bx1_Z (19 * 3 ^ 2)) 8 = 2 := by
  have hres : 64 ^ (19 * 3 ^ 2) % (9 * 3 ^ 9) = 31186 := by decide
  exact op114_n06b_digit_B_of_residue (19 * 3 ^ 2) 9 8 31186 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_twentyeight_zero : digit3 (4 * op114_bx1_Z (28 * 3 ^ 0)) 3 = 2 := by
  have hres : 64 ^ (28 * 3 ^ 0) % (9 * 3 ^ 4) = 307 := by decide
  exact op114_n06b_digit_B_of_residue (28 * 3 ^ 0) 4 3 307 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_twentyeight_one : digit3 (4 * op114_bx1_Z (28 * 3 ^ 1)) 4 = 2 := by
  have hres : 64 ^ (28 * 3 ^ 1) % (9 * 3 ^ 5) = 433 := by decide
  exact op114_n06b_digit_B_of_residue (28 * 3 ^ 1) 5 4 433 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_twentyeight_two : digit3 (4 * op114_bx1_Z (28 * 3 ^ 2)) 6 = 2 := by
  have hres : 64 ^ (28 * 3 ^ 2) % (9 * 3 ^ 7) = 3484 := by decide
  exact op114_n06b_digit_B_of_residue (28 * 3 ^ 2) 7 6 3484 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_twentyeight_three : digit3 (4 * op114_bx1_Z (28 * 3 ^ 3)) 8 = 2 := by
  have hres : 64 ^ (28 * 3 ^ 3) % (9 * 3 ^ 9) = 30133 := by
    rw [show (3 ^ 3 : Nat) = 27 from by decide]
    have h1 : 64 ^ 28 % (9 * 3 ^ 9) = 170164 := by decide
    have h2 : 170164 ^ 27 % (9 * 3 ^ 9) = 30133 := by decide
    exact op114_n06b_residue_two 64 28 27 (9 * 3 ^ 9) 170164 30133 h1 h2
  exact op114_n06b_digit_B_of_residue (28 * 3 ^ 3) 9 8 30133 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_twentyeight_four : digit3 (4 * op114_bx1_Z (28 * 3 ^ 4)) 10 = 2 := by
  have hres : 64 ^ (28 * 3 ^ 4) % (9 * 3 ^ 11) = 267544 := by
    rw [show (3 ^ 4 : Nat) = 81 from by decide]
    have h1 : 64 ^ 28 % (9 * 3 ^ 11) = 347311 := by decide
    have h2 : 347311 ^ 81 % (9 * 3 ^ 11) = 267544 := by decide
    exact op114_n06b_residue_two 64 28 81 (9 * 3 ^ 11) 347311 267544 h1 h2
  exact op114_n06b_digit_B_of_residue (28 * 3 ^ 4) 11 10 267544 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_twentyeight_five : digit3 (4 * op114_bx1_Z (28 * 3 ^ 5)) 15 = 2 := by
  have hres : 64 ^ (28 * 3 ^ 5) % (9 * 3 ^ 16) = 356336659 := by
    rw [show (3 ^ 5 : Nat) = (81 * 3) from by decide]
    have h1 : 64 ^ 28 % (9 * 3 ^ 16) = 198043363 := by decide
    have h2 : 198043363 ^ 81 % (9 * 3 ^ 16) = 212312503 := by decide
    have h3 : 212312503 ^ 3 % (9 * 3 ^ 16) = 356336659 := by decide
    exact op114_n06b_residue_three 64 28 81 3 (9 * 3 ^ 16) 198043363 212312503 356336659 h1 h2 h3
  exact op114_n06b_digit_B_of_residue (28 * 3 ^ 5) 16 15 356336659 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_thirtyone_zero : digit3 (4 * op114_bx1_Z (31 * 3 ^ 0)) 7 = 2 := by
  have hres : 64 ^ (31 * 3 ^ 0) % (9 * 3 ^ 8) = 26497 := by decide
  exact op114_n06b_digit_B_of_residue (31 * 3 ^ 0) 8 7 26497 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_thirtyone_one : digit3 (4 * op114_bx1_Z (31 * 3 ^ 1)) 10 = 2 := by
  have hres : 64 ^ (31 * 3 ^ 1) % (9 * 3 ^ 11) = 329779 := by decide
  exact op114_n06b_digit_B_of_residue (31 * 3 ^ 1) 11 10 329779 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_thirtyone_two : digit3 (4 * op114_bx1_Z (31 * 3 ^ 2)) 10 = 2 := by
  have hres : 64 ^ (31 * 3 ^ 2) % (9 * 3 ^ 11) = 1463914 := by
    rw [show (3 ^ 2 : Nat) = 9 from by decide]
    have h1 : 64 ^ 31 % (9 * 3 ^ 11) = 85546 := by decide
    have h2 : 85546 ^ 9 % (9 * 3 ^ 11) = 1463914 := by decide
    exact op114_n06b_residue_two 64 31 9 (9 * 3 ^ 11) 85546 1463914 h1 h2
  exact op114_n06b_digit_B_of_residue (31 * 3 ^ 2) 11 10 1463914 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_thirtyseven_zero : digit3 (4 * op114_bx1_Z (37 * 3 ^ 0)) 3 = 2 := by
  have hres : 64 ^ (37 * 3 ^ 0) % (9 * 3 ^ 4) = 145 := by decide
  exact op114_n06b_digit_B_of_residue (37 * 3 ^ 0) 4 3 145 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_forty_zero : digit3 (4 * op114_bx1_Z (40 * 3 ^ 0)) 8 = 2 := by
  have hres : 64 ^ (40 * 3 ^ 0) % (9 * 3 ^ 9) = 124750 := by decide
  exact op114_n06b_digit_B_of_residue (40 * 3 ^ 0) 9 8 124750 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_fortysix_zero : digit3 (4 * op114_bx1_Z (46 * 3 ^ 0)) 2 = 2 := by
  have hres : 64 ^ (46 * 3 ^ 0) % (9 * 3 ^ 3) = 226 := by decide
  exact op114_n06b_digit_B_of_residue (46 * 3 ^ 0) 3 2 226 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_fortysix_one : digit3 (4 * op114_bx1_Z (46 * 3 ^ 1)) 5 = 2 := by
  have hres : 64 ^ (46 * 3 ^ 1) % (9 * 3 ^ 6) = 6022 := by decide
  exact op114_n06b_digit_B_of_residue (46 * 3 ^ 1) 6 5 6022 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_fortysix_two : digit3 (4 * op114_bx1_Z (46 * 3 ^ 2)) 9 = 2 := by
  have hres : 64 ^ (46 * 3 ^ 2) % (9 * 3 ^ 10) = 243325 := by
    rw [show (3 ^ 2 : Nat) = 9 from by decide]
    have h1 : 64 ^ 46 % (9 * 3 ^ 10) = 414784 := by decide
    have h2 : 414784 ^ 9 % (9 * 3 ^ 10) = 243325 := by decide
    exact op114_n06b_residue_two 64 46 9 (9 * 3 ^ 10) 414784 243325 h1 h2
  exact op114_n06b_digit_B_of_residue (46 * 3 ^ 2) 10 9 243325 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_fortynine_zero : digit3 (4 * op114_bx1_Z (49 * 3 ^ 0)) 2 = 2 := by
  have hres : 64 ^ (49 * 3 ^ 0) % (9 * 3 ^ 3) = 172 := by decide
  exact op114_n06b_digit_B_of_residue (49 * 3 ^ 0) 3 2 172 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_fortynine_one : digit3 (4 * op114_bx1_Z (49 * 3 ^ 1)) 5 = 2 := by
  have hres : 64 ^ (49 * 3 ^ 1) % (9 * 3 ^ 6) = 2944 := by decide
  exact op114_n06b_digit_B_of_residue (49 * 3 ^ 1) 6 5 2944 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_fiftyfive_zero : digit3 (4 * op114_bx1_Z (55 * 3 ^ 0)) 13 = 2 := by
  have hres : 64 ^ (55 * 3 ^ 0) % (9 * 3 ^ 14) = 19531189 := by decide
  exact op114_n06b_digit_B_of_residue (55 * 3 ^ 0) 14 13 19531189 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_fiftyfive_one : digit3 (4 * op114_bx1_Z (55 * 3 ^ 1)) 11 = 2 := by
  have hres : 64 ^ (55 * 3 ^ 1) % (9 * 3 ^ 12) = 3336337 := by decide
  exact op114_n06b_digit_B_of_residue (55 * 3 ^ 1) 12 11 3336337 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_fiftyfive_two : digit3 (4 * op114_bx1_Z (55 * 3 ^ 2)) 6 = 2 := by
  have hres : 64 ^ (55 * 3 ^ 2) % (9 * 3 ^ 7) = 18793 := by
    rw [show (3 ^ 2 : Nat) = 9 from by decide]
    have h1 : 64 ^ 55 % (9 * 3 ^ 7) = 5653 := by decide
    have h2 : 5653 ^ 9 % (9 * 3 ^ 7) = 18793 := by decide
    exact op114_n06b_residue_two 64 55 9 (9 * 3 ^ 7) 5653 18793 h1 h2
  exact op114_n06b_digit_B_of_residue (55 * 3 ^ 2) 7 6 18793 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_fiftyfive_three : digit3 (4 * op114_bx1_Z (55 * 3 ^ 3)) 9 = 2 := by
  have hres : 64 ^ (55 * 3 ^ 3) % (9 * 3 ^ 10) = 489403 := by
    rw [show (3 ^ 3 : Nat) = 27 from by decide]
    have h1 : 64 ^ 55 % (9 * 3 ^ 10) = 399313 := by decide
    have h2 : 399313 ^ 27 % (9 * 3 ^ 10) = 489403 := by decide
    exact op114_n06b_residue_two 64 55 27 (9 * 3 ^ 10) 399313 489403 h1 h2
  exact op114_n06b_digit_B_of_residue (55 * 3 ^ 3) 10 9 489403 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_fiftyfive_four : digit3 (4 * op114_bx1_Z (55 * 3 ^ 4)) 12 = 2 := by
  have hres : 64 ^ (55 * 3 ^ 4) % (9 * 3 ^ 13) = 10148410 := by
    rw [show (3 ^ 4 : Nat) = 81 from by decide]
    have h1 : 64 ^ 55 % (9 * 3 ^ 13) = 5182282 := by decide
    have h2 : 5182282 ^ 81 % (9 * 3 ^ 13) = 10148410 := by decide
    exact op114_n06b_residue_two 64 55 81 (9 * 3 ^ 13) 5182282 10148410 h1 h2
  exact op114_n06b_digit_B_of_residue (55 * 3 ^ 4) 13 12 10148410 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_fiftyeight_zero : digit3 (4 * op114_bx1_Z (58 * 3 ^ 0)) 3 = 2 := by
  have hres : 64 ^ (58 * 3 ^ 0) % (9 * 3 ^ 4) = 496 := by decide
  exact op114_n06b_digit_B_of_residue (58 * 3 ^ 0) 4 3 496 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_fiftyeight_one : digit3 (4 * op114_bx1_Z (58 * 3 ^ 1)) 9 = 2 := by
  have hres : 64 ^ (58 * 3 ^ 1) % (9 * 3 ^ 10) = 243028 := by decide
  exact op114_n06b_digit_B_of_residue (58 * 3 ^ 1) 10 9 243028 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_sixtyfour_zero : digit3 (4 * op114_bx1_Z (64 * 3 ^ 0)) 7 = 2 := by
  have hres : 64 ^ (64 * 3 ^ 0) % (9 * 3 ^ 8) = 55792 := by decide
  exact op114_n06b_digit_B_of_residue (64 * 3 ^ 0) 8 7 55792 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_sixtyseven_zero : digit3 (4 * op114_bx1_Z (67 * 3 ^ 0)) 3 = 2 := by
  have hres : 64 ^ (67 * 3 ^ 0) % (9 * 3 ^ 4) = 334 := by decide
  exact op114_n06b_digit_B_of_residue (67 * 3 ^ 0) 4 3 334 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_seventythree_zero : digit3 (4 * op114_bx1_Z (73 * 3 ^ 0)) 2 = 2 := by
  have hres : 64 ^ (73 * 3 ^ 0) % (9 * 3 ^ 3) = 226 := by decide
  exact op114_n06b_digit_B_of_residue (73 * 3 ^ 0) 3 2 226 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_seventythree_one : digit3 (4 * op114_bx1_Z (73 * 3 ^ 1)) 5 = 2 := by
  have hres : 64 ^ (73 * 3 ^ 1) % (9 * 3 ^ 6) = 4564 := by decide
  exact op114_n06b_digit_B_of_residue (73 * 3 ^ 1) 6 5 4564 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_seventysix_zero : digit3 (4 * op114_bx1_Z (76 * 3 ^ 0)) 2 = 2 := by
  have hres : 64 ^ (76 * 3 ^ 0) % (9 * 3 ^ 3) = 172 := by decide
  exact op114_n06b_digit_B_of_residue (76 * 3 ^ 0) 3 2 172 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_seventysix_one : digit3 (4 * op114_bx1_Z (76 * 3 ^ 1)) 4 = 2 := by
  have hres : 64 ^ (76 * 3 ^ 1) % (9 * 3 ^ 5) = 1486 := by decide
  exact op114_n06b_digit_B_of_residue (76 * 3 ^ 1) 5 4 1486 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: the death row of the sheet 4 · Z_(u · 3^j) through the residue of
-- 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod when u · 3^j > 256)
theorem op114_n06b_row_seventysix_two : digit3 (4 * op114_bx1_Z (76 * 3 ^ 2)) 9 = 2 := by
  have hres : 64 ^ (76 * 3 ^ 2) % (9 * 3 ^ 10) = 105058 := by
    rw [show (3 ^ 2 : Nat) = 9 from by decide]
    have h1 : 64 ^ 76 % (9 * 3 ^ 10) = 130663 := by decide
    have h2 : 130663 ^ 9 % (9 * 3 ^ 10) = 105058 := by decide
    exact op114_n06b_residue_two 64 76 9 (9 * 3 ^ 10) 130663 105058 h1 h2
  exact op114_n06b_digit_B_of_residue (76 * 3 ^ 2) 10 9 105058 (by omega) hres (by decide)

/-! ## 5. The chart theorems: every chart of every unit below 81 dies in the second tree -/

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + N05B op114_n05b_small_one_three_B
-- at the remaining chart j = 1; the chart j = 0 is the paid exception)
theorem op114_n06b_chart_B_one (j : Nat) (hex : ¬ (1 = 1 ∧ j = 0)) :
    hasTernaryTwo (4 * op114_bx1_Z (1 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n01c_B_has_two_of_trit 1 j 3 (by omega) op114_n06b_B_trit_one
  · rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact absurd ⟨rfl, h0⟩ hex
    · have hj1 : j = 1 := by omega
      rw [hj1]
      exact op114_n05b_small_one_three_B

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_four (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (4 * 3 ^ j)) = true := by
  by_cases hj : 3 ≤ j
  · exact op114_n01c_B_has_two_of_trit 4 j 4 (by omega) op114_n06b_B_trit_four
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact op114_n05b_small_four_B
    · exact op114_n05b_small_twelve_B
    · exact hasTernaryTwo_of_digit _ 7 op114_n06b_row_four_two

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_ten (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (10 * 3 ^ j)) = true := by
  by_cases hj : 1 ≤ j
  · exact op114_n01c_B_has_two_of_trit 10 j 2 (by omega) op114_n06b_B_trit_ten
  · rcases (by omega : j = 0) with rfl
    · exact op114_n05b_small_ten_B

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_thirteen (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (13 * 3 ^ j)) = true := by
  by_cases hj : 1 ≤ j
  · exact op114_n01c_B_has_two_of_trit 13 j 2 (by omega) op114_n06b_B_trit_thirteen
  · rcases (by omega : j = 0) with rfl
    · exact op114_n05b_small_thirteen_B

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_nineteen (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (19 * 3 ^ j)) = true := by
  by_cases hj : 3 ≤ j
  · exact op114_n01c_B_has_two_of_trit 19 j 4 (by omega) op114_n06b_B_trit_nineteen
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact op114_n05b_small_nineteen_B
    · exact op114_n05b_small_fiftyseven_B
    · exact hasTernaryTwo_of_digit _ 8 op114_n06b_row_nineteen_two

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_twentytwo (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (22 * 3 ^ j)) = true := by
  by_cases hj : 5 ≤ j
  · exact op114_n01c_B_has_two_of_trit 22 j 6 (by omega) op114_n06b_B_trit_twentytwo
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact op114_n05b_small_twentytwo_B
    · exact op114_n05b_small_sixtysix_B
    · exact hasTernaryTwo_of_digit _ 8 op114_n04d_twentytwo_two_eight.2
    · exact hasTernaryTwo_of_digit _ 8 op114_n04d_twentytwo_three_eight.2
    · exact hasTernaryTwo_of_digit _ 12 op114_n04d_twentytwo_four_twelve.2

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_twentyeight (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (28 * 3 ^ j)) = true := by
  by_cases hj : 6 ≤ j
  · exact op114_n01c_B_has_two_of_trit 28 j 7 (by omega) op114_n06b_B_trit_twentyeight
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hasTernaryTwo_of_digit _ 3 op114_n06b_row_twentyeight_zero
    · exact hasTernaryTwo_of_digit _ 4 op114_n06b_row_twentyeight_one
    · exact hasTernaryTwo_of_digit _ 6 op114_n06b_row_twentyeight_two
    · exact hasTernaryTwo_of_digit _ 8 op114_n06b_row_twentyeight_three
    · exact hasTernaryTwo_of_digit _ 10 op114_n06b_row_twentyeight_four
    · exact hasTernaryTwo_of_digit _ 15 op114_n06b_row_twentyeight_five

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_thirtyone (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (31 * 3 ^ j)) = true := by
  by_cases hj : 3 ≤ j
  · exact op114_n01c_B_has_two_of_trit 31 j 4 (by omega) op114_n06b_B_trit_thirtyone
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact hasTernaryTwo_of_digit _ 7 op114_n06b_row_thirtyone_zero
    · exact hasTernaryTwo_of_digit _ 10 op114_n06b_row_thirtyone_one
    · exact hasTernaryTwo_of_digit _ 10 op114_n06b_row_thirtyone_two

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_thirtyseven (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (37 * 3 ^ j)) = true := by
  by_cases hj : 1 ≤ j
  · exact op114_n01c_B_has_two_of_trit 37 j 2 (by omega) op114_n06b_B_trit_thirtyseven
  · rcases (by omega : j = 0) with rfl
    · exact hasTernaryTwo_of_digit _ 3 op114_n06b_row_thirtyseven_zero

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_forty (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (40 * 3 ^ j)) = true := by
  by_cases hj : 1 ≤ j
  · exact op114_n01c_B_has_two_of_trit 40 j 2 (by omega) op114_n06b_B_trit_forty
  · rcases (by omega : j = 0) with rfl
    · exact hasTernaryTwo_of_digit _ 8 op114_n06b_row_forty_zero

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_fortysix (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (46 * 3 ^ j)) = true := by
  by_cases hj : 3 ≤ j
  · exact op114_n01c_B_has_two_of_trit 46 j 4 (by omega) op114_n06b_B_trit_fortysix
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact hasTernaryTwo_of_digit _ 2 op114_n06b_row_fortysix_zero
    · exact hasTernaryTwo_of_digit _ 5 op114_n06b_row_fortysix_one
    · exact hasTernaryTwo_of_digit _ 9 op114_n06b_row_fortysix_two

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_fortynine (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (49 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n01c_B_has_two_of_trit 49 j 3 (by omega) op114_n06b_B_trit_fortynine
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 2 op114_n06b_row_fortynine_zero
    · exact hasTernaryTwo_of_digit _ 5 op114_n06b_row_fortynine_one

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_fiftyfive (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (55 * 3 ^ j)) = true := by
  by_cases hj : 5 ≤ j
  · exact op114_n01c_B_has_two_of_trit 55 j 6 (by omega) op114_n06b_B_trit_fiftyfive
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact hasTernaryTwo_of_digit _ 13 op114_n06b_row_fiftyfive_zero
    · exact hasTernaryTwo_of_digit _ 11 op114_n06b_row_fiftyfive_one
    · exact hasTernaryTwo_of_digit _ 6 op114_n06b_row_fiftyfive_two
    · exact hasTernaryTwo_of_digit _ 9 op114_n06b_row_fiftyfive_three
    · exact hasTernaryTwo_of_digit _ 12 op114_n06b_row_fiftyfive_four

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_fiftyeight (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (58 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n01c_B_has_two_of_trit 58 j 3 (by omega) op114_n06b_B_trit_fiftyeight
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 3 op114_n06b_row_fiftyeight_zero
    · exact hasTernaryTwo_of_digit _ 9 op114_n06b_row_fiftyeight_one

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_sixtyfour (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (64 * 3 ^ j)) = true := by
  by_cases hj : 1 ≤ j
  · exact op114_n01c_B_has_two_of_trit 64 j 2 (by omega) op114_n06b_B_trit_sixtyfour
  · rcases (by omega : j = 0) with rfl
    · exact hasTernaryTwo_of_digit _ 7 op114_n06b_row_sixtyfour_zero

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_sixtyseven (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (67 * 3 ^ j)) = true := by
  by_cases hj : 1 ≤ j
  · exact op114_n01c_B_has_two_of_trit 67 j 2 (by omega) op114_n06b_B_trit_sixtyseven
  · rcases (by omega : j = 0) with rfl
    · exact hasTernaryTwo_of_digit _ 3 op114_n06b_row_sixtyseven_zero

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_seventythree (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (73 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n01c_B_has_two_of_trit 73 j 3 (by omega) op114_n06b_B_trit_seventythree
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 2 op114_n06b_row_seventythree_zero
    · exact hasTernaryTwo_of_digit _ 5 op114_n06b_row_seventythree_one

-- LABEL: NEW (op114_n01c_B_has_two_of_trit above the front trit + the death rows of the remaining
-- charts of the unit (this file, N05B, N04D))
theorem op114_n06b_chart_B_seventysix (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (76 * 3 ^ j)) = true := by
  by_cases hj : 3 ≤ j
  · exact op114_n01c_B_has_two_of_trit 76 j 4 (by omega) op114_n06b_B_trit_seventysix
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact hasTernaryTwo_of_digit _ 2 op114_n06b_row_seventysix_zero
    · exact hasTernaryTwo_of_digit _ 4 op114_n06b_row_seventysix_one
    · exact hasTernaryTwo_of_digit _ 9 op114_n06b_row_seventysix_two

/-- **THE UNIT THEOREM OF THE SECOND TREE BELOW 81, CHART FORM**: for every chart `j` and every unit
`1 ≤ u < 81`, the sheet `4 · Z_(u · 3^j)` has a ternary digit 2, except the paid exception `(u, j) = (1, 0)`
(`4 · Z_1 = 28 = 1001_3`).  The eighteen units with a remaining chart are §5; every other unit below 81 has a
B-socket trit `i ≤ 1` (`op114_n06b_table_small`), which lies below `j + 2` at every chart. -/
-- LABEL: NEW (the eighteen chart theorems of this section + op114_n06b_table_small + op114_n04d_least
-- + op114_n06b_B_trits_of_residue + op114_n01c_B_has_two_of_trit)
theorem op114_n06b_chart_B_units (j : Nat) (u : Nat) (hu1 : 1 ≤ u) (hu : u < 81) (hu3 : u % 3 ≠ 0)
    (hex : ¬ (u = 1 ∧ j = 0)) : hasTernaryTwo (4 * op114_bx1_Z (u * 3 ^ j)) = true := by
  by_cases h1 : u = 1
  · subst h1
    exact op114_n06b_chart_B_one j hex
  by_cases h4 : u = 4
  · subst h4
    exact op114_n06b_chart_B_four j
  by_cases h10 : u = 10
  · subst h10
    exact op114_n06b_chart_B_ten j
  by_cases h13 : u = 13
  · subst h13
    exact op114_n06b_chart_B_thirteen j
  by_cases h19 : u = 19
  · subst h19
    exact op114_n06b_chart_B_nineteen j
  by_cases h22 : u = 22
  · subst h22
    exact op114_n06b_chart_B_twentytwo j
  by_cases h28 : u = 28
  · subst h28
    exact op114_n06b_chart_B_twentyeight j
  by_cases h31 : u = 31
  · subst h31
    exact op114_n06b_chart_B_thirtyone j
  by_cases h37 : u = 37
  · subst h37
    exact op114_n06b_chart_B_thirtyseven j
  by_cases h40 : u = 40
  · subst h40
    exact op114_n06b_chart_B_forty j
  by_cases h46 : u = 46
  · subst h46
    exact op114_n06b_chart_B_fortysix j
  by_cases h49 : u = 49
  · subst h49
    exact op114_n06b_chart_B_fortynine j
  by_cases h55 : u = 55
  · subst h55
    exact op114_n06b_chart_B_fiftyfive j
  by_cases h58 : u = 58
  · subst h58
    exact op114_n06b_chart_B_fiftyeight j
  by_cases h64 : u = 64
  · subst h64
    exact op114_n06b_chart_B_sixtyfour j
  by_cases h67 : u = 67
  · subst h67
    exact op114_n06b_chart_B_sixtyseven j
  by_cases h73 : u = 73
  · subst h73
    exact op114_n06b_chart_B_seventythree j
  by_cases h76 : u = 76
  · subst h76
    exact op114_n06b_chart_B_seventysix j
  have htab := op114_n06b_table_small u hu hu1 hu3
    ⟨h1, h4, h10, h13, h19, h22, h28, h31, h37, h40, h46, h49, h55, h58, h64, h67, h73, h76⟩
  obtain ⟨i, hi, hq, h2⟩ := op114_n04d_least 2 (4 * u * ((56116234 - 1) / 9) / 3 ^ 7) htab
  have ht : digit3 (4 * u * op114_b2_E i) i = 2 := by
    rw [op114_n06b_B_trits_table u i (by omega)]
    exact h2
  exact op114_n01c_B_has_two_of_trit u j i (by omega) ht

/-! ## 6. The unit-part theorems and the master consequence -/

/-- **THE UNIT-PART THEOREM, STATEMENT (B) BELOW 81**: every index `m ≥ 2` whose unit part `m / 3 ^ (v3 m)` is
below 81 has a ternary digit 2 in `4 · Z_m` (the hypothesis `2 ≤ m` excludes the exception `m = 1`,
`4 · Z_1 = 28 = 1001_3`). -/
-- LABEL: NEW (op114_n01c_unit + op114_n06b_chart_B_units: the index form of the chart theorem)
theorem op114_n06b_B_unit_part_81 (m : Nat) (hm : 2 ≤ m) (h : m / 3 ^ op114_a2_v3 m < 81) :
    hasTernaryTwo (4 * op114_bx1_Z m) = true := by
  obtain ⟨hm', hu1, hu3⟩ := op114_n01c_unit m (by omega)
  have hum : m / 3 ^ op114_a2_v3 m * 3 ^ op114_a2_v3 m = m := by
    rw [Nat.mul_comm]
    exact hm'
  have hex : ¬ ((m / 3 ^ op114_a2_v3 m) = 1 ∧ op114_a2_v3 m = 0) := by
    intro hc
    obtain ⟨hr, hr'⟩ := hc
    rw [hr, hr'] at hum
    have hm1 : m = 1 := by
      rw [← hum]
      rfl
    omega
  rw [← hum]
  exact op114_n06b_chart_B_units (op114_a2_v3 m) (m / 3 ^ op114_a2_v3 m) hu1 h hu3 hex

/-- **THE TARGET INSTANCE `K ≡ 1 (mod 3)` BELOW 81**: `4 ^ (3m + 1)` has a ternary digit 2 for every `m ≥ 2` with
unit part below 81 (BX1 `op114_bx1_has_two_one_iff`: rows `≥ 2` of `4 ^ (3m + 1)` are the rows of `4 · Z_m`). -/
-- LABEL: NEW (op114_n06b_B_unit_part_81 + op114_bx1_has_two_one_iff)
theorem op114_n06b_target_81 (m : Nat) (hm : 2 ≤ m) (h : m / 3 ^ op114_a2_v3 m < 81) :
    hasTernaryTwo (4 ^ (3 * m + 1)) = true :=
  (op114_bx1_has_two_one_iff m).2 (op114_n06b_B_unit_part_81 m hm h)

/-- **THE TARGET ON THE INDEX SET IN `K`**: every `K ≡ 1 (mod 3)` with `K / 3 ≥ 2` whose index `m = K / 3` has
unit part below 81 satisfies `hasTernaryTwo (4 ^ K) = true`. -/
-- LABEL: NEW (op114_n06b_target_81 through Nat.div_add_mod)
theorem op114_n06b_target_index_81 (K : Nat) (h1 : K % 3 = 1) (h2 : 2 ≤ K / 3)
    (h : (K / 3) / 3 ^ op114_a2_v3 (K / 3) < 81) : hasTernaryTwo (4 ^ K) = true := by
  have hdm : 3 * (K / 3) + K % 3 = K := Nat.div_add_mod K 3
  rw [show K = 3 * (K / 3) + 1 from by omega]
  exact op114_n06b_target_81 (K / 3) h2 h

/-- **THE REMAINING CHARTS OF THE SECOND TREE ON THE UNITS `81 ≤ u`** (UNPROVED INPUT): N05B's restricted input
`op114_n05b_remaining_charts_B_restricted` ranges over the units `27 ≤ u`; by `op114_n06b_chart_B_units` the units
below 81 are settled at every chart, so the input shrinks to the units `81 ≤ u`.  The exclusion of `(u, j) = (1, 0)`
is void here.  `op114_n06b_remaining_B_shrinks` proves that it replaces the restricted input in
`op114_n05b_target_of_remaining`. -/
-- LABEL: NEW (statement; UNPROVED INPUT)
def op114_n06b_remaining_charts_B_81 : Prop :=
  ∀ u : Nat, 1 ≤ u → u % 3 ≠ 0 → 81 ≤ u → ∀ j : Nat,
    (∀ q : Nat, q < j + 2 → digit3 (4 * u * op114_b2_E q) q ≠ 2) →
    hasTernaryTwo (4 * op114_bx1_Z (u * 3 ^ j)) = true

/-- **THE INPUT SHRINKS EXACTLY TO THE UNITS `81 ≤ u`**: the remaining-charts input of the second tree on the units
`81 ≤ u` is equivalent to N05B's restricted input on the units `27 ≤ u`.  The units `27 ≤ u < 81` are settled by
the unit theorem of the second tree below 81; the converse is immediate. -/
-- LABEL: NEW (op114_n06b_chart_B_units for 27 ≤ u < 81 + the definition of op114_n05b_remaining_charts_B_restricted)
theorem op114_n06b_remaining_B_shrinks :
    op114_n06b_remaining_charts_B_81 ↔ op114_n05b_remaining_charts_B_restricted := by
  constructor
  · intro h u hu1 hu3 h27 j hex hsp
    by_cases h81 : 81 ≤ u
    · exact h u hu1 hu3 h81 j hsp
    · exact op114_n06b_chart_B_units j u hu1 (by omega) hu3 hex
  · intro h u hu1 hu3 h81 j hsp
    refine h u hu1 hu3 (by omega) j ?_ hsp
    intro hc
    have h1 := hc.1
    omega

/-- **THE MASTER LAW OF THE TARGET SIDE WITH THE SHRUNK INPUT**: the target follows from the digit socket, the B
socket, the remaining charts of the first tree (`27 ≤ u` and the five units `7, 12, 16, 21, 22`: N05B's restricted
input) and the remaining charts of the second tree on the units `81 ≤ u` only. -/
-- LABEL: NEW (op114_n05b_target_of_remaining × op114_n06b_remaining_B_shrinks)
theorem op114_n06b_target_of_remaining_81 (hsock : op114_n01c_socket) (hsockB : op114_n01c_socket_B)
    (hremA : op114_n05b_remaining_charts_restricted) (hremB : op114_n06b_remaining_charts_B_81) : sz1Target :=
  op114_n05b_target_of_remaining hsock hsockB hremA (op114_n06b_remaining_B_shrinks).1 hremB

/-- **THE SAME THROUGH THE SOCKET OF THE SURVIVOR SET OF `ℤ_[3]`**: the digit socket in the form of N04A
(`op114_n04a_digit_socket_z`, no natural but 0 in the survivor set `Sd`) pays the digit socket of the chart. -/
-- LABEL: NEW (N04A op114_n04a_digit_socket_z_iff × op114_n06b_target_of_remaining_81)
theorem op114_n06b_target_of_socket_sets_81 (hdigit : op114_n04a_digit_socket_z)
    (hsockB : op114_n01c_socket_B) (hremA : op114_n05b_remaining_charts_restricted)
    (hremB : op114_n06b_remaining_charts_B_81) : sz1Target :=
  op114_n06b_target_of_remaining_81 ((op114_n04a_digit_socket_z_iff).1 hdigit) hsockB hremA hremB

#print axioms op114_n06b_Z_mod
#print axioms op114_n06b_pow_mod_split
#print axioms op114_n06b_residue_two
#print axioms op114_n06b_residue_three
#print axioms op114_n06b_digit_B_of_residue
#print axioms op114_n06b_B_trits_of_residue
#print axioms op114_n06b_tower_residue_fifteen
#print axioms op114_n06b_digit_div_pow
#print axioms op114_n06b_B_trits_table
#print axioms op114_n06b_table_front
#print axioms op114_n06b_table_small
#print axioms op114_n06b_table_sharp
#print axioms op114_n06b_B_socket_front
#print axioms op114_n06b_B_socket_front_chart
#print axioms op114_n06b_charts_above_front
#print axioms op114_n06b_QB_le_seven
#print axioms op114_n06b_QB_twentyeight
#print axioms op114_n06b_B_trit_one
#print axioms op114_n06b_B_trit_four
#print axioms op114_n06b_B_trit_ten
#print axioms op114_n06b_B_trit_thirteen
#print axioms op114_n06b_B_trit_nineteen
#print axioms op114_n06b_B_trit_twentytwo
#print axioms op114_n06b_B_trit_twentyeight
#print axioms op114_n06b_B_trit_thirtyone
#print axioms op114_n06b_B_trit_thirtyseven
#print axioms op114_n06b_B_trit_forty
#print axioms op114_n06b_B_trit_fortysix
#print axioms op114_n06b_B_trit_fortynine
#print axioms op114_n06b_B_trit_fiftyfive
#print axioms op114_n06b_B_trit_fiftyeight
#print axioms op114_n06b_B_trit_sixtyfour
#print axioms op114_n06b_B_trit_sixtyseven
#print axioms op114_n06b_B_trit_seventythree
#print axioms op114_n06b_B_trit_seventysix
#print axioms op114_n06b_row_four_two
#print axioms op114_n06b_row_nineteen_two
#print axioms op114_n06b_row_twentyeight_zero
#print axioms op114_n06b_row_twentyeight_one
#print axioms op114_n06b_row_twentyeight_two
#print axioms op114_n06b_row_twentyeight_three
#print axioms op114_n06b_row_twentyeight_four
#print axioms op114_n06b_row_twentyeight_five
#print axioms op114_n06b_row_thirtyone_zero
#print axioms op114_n06b_row_thirtyone_one
#print axioms op114_n06b_row_thirtyone_two
#print axioms op114_n06b_row_thirtyseven_zero
#print axioms op114_n06b_row_forty_zero
#print axioms op114_n06b_row_fortysix_zero
#print axioms op114_n06b_row_fortysix_one
#print axioms op114_n06b_row_fortysix_two
#print axioms op114_n06b_row_fortynine_zero
#print axioms op114_n06b_row_fortynine_one
#print axioms op114_n06b_row_fiftyfive_zero
#print axioms op114_n06b_row_fiftyfive_one
#print axioms op114_n06b_row_fiftyfive_two
#print axioms op114_n06b_row_fiftyfive_three
#print axioms op114_n06b_row_fiftyfive_four
#print axioms op114_n06b_row_fiftyeight_zero
#print axioms op114_n06b_row_fiftyeight_one
#print axioms op114_n06b_row_sixtyfour_zero
#print axioms op114_n06b_row_sixtyseven_zero
#print axioms op114_n06b_row_seventythree_zero
#print axioms op114_n06b_row_seventythree_one
#print axioms op114_n06b_row_seventysix_zero
#print axioms op114_n06b_row_seventysix_one
#print axioms op114_n06b_row_seventysix_two
#print axioms op114_n06b_chart_B_one
#print axioms op114_n06b_chart_B_four
#print axioms op114_n06b_chart_B_ten
#print axioms op114_n06b_chart_B_thirteen
#print axioms op114_n06b_chart_B_nineteen
#print axioms op114_n06b_chart_B_twentytwo
#print axioms op114_n06b_chart_B_twentyeight
#print axioms op114_n06b_chart_B_thirtyone
#print axioms op114_n06b_chart_B_thirtyseven
#print axioms op114_n06b_chart_B_forty
#print axioms op114_n06b_chart_B_fortysix
#print axioms op114_n06b_chart_B_fortynine
#print axioms op114_n06b_chart_B_fiftyfive
#print axioms op114_n06b_chart_B_fiftyeight
#print axioms op114_n06b_chart_B_sixtyfour
#print axioms op114_n06b_chart_B_sixtyseven
#print axioms op114_n06b_chart_B_seventythree
#print axioms op114_n06b_chart_B_seventysix
#print axioms op114_n06b_chart_B_units
#print axioms op114_n06b_B_unit_part_81
#print axioms op114_n06b_target_81
#print axioms op114_n06b_target_index_81
#print axioms op114_n06b_remaining_B_shrinks
#print axioms op114_n06b_target_of_remaining_81
#print axioms op114_n06b_target_of_socket_sets_81
