-- Operation 114, seat N05D (round 5: THE UNIT-PART THEOREM): every index `m` whose unit part `m / 3 ^ (v3 m)` is
-- below 27 has a ternary digit 2 in `Z_m` (statement (A) on an infinite family) and — for `m ≥ 2` — in `4 · Z_m`
-- (statement (B) on the family); hence the target instances `4 ^ (3m)` (`m ≥ 1`) and `4 ^ (3m + 1)` (`m ≥ 2`).
-- Repository mathematics only (GST framework): the repunit state `Z_m` of BX1RepunitReductionLaw
-- (`9 Z_m + 1 = 64 ^ m`, the row identifications `op114_bx1_has_two_zero_iff`, `op114_bx1_has_two_one_iff`), the
-- chart unit `E_j = Z_(3^j) / 3^j` of B2SpineLaw (`op114_b2_E_mul`, `op114_b2_digit_shift`), the digit congruence
-- `my49_digit3_congr` of MY49QuietTilingLaw, the chart socket `op114_n01c_socket` of N01CSocketLaw (an UNPROVED
-- INPUT, never proved here) with its death row `op114_n01c_death_row` / `op114_n01c_has_two_of_trit` and its unit
-- decomposition `op114_n01c_unit` on the 3-adic valuation `op114_a2_v3` of A2BinomialLaw, the second-tree unit
-- theorem `op114_n04d_all_units` of N04DSecondTreeUnitsLaw, and the monolith's `hasTernaryTwo_of_digit`.
-- THE ROUTE: the family is `{u · 3^j : u a unit below 27, j ≥ 0}`.  N01C's socket `op114_n01c_socket` is an unproved
-- input, but its FINITE FRONT on the units below 27 is decidable: the first socket trits are `Q(u) ≤ 14`.  By
-- `op114_n01c_death_row` the front settles every chart `j ≥ Q(u) − 1` of each unit; the REMAINING charts
-- `j ≤ Q(u) − 2` (25 of them: `u = 7` at `j = 0 .. 12`, `u = 22` at `j = 0 .. 4`, `u = 16` at `j = 0 .. 2`,
-- `u = 4` at `j = 0, 1`, `u = 13` and `u = 25` at `j = 0`) are decided entry by entry: a row `r` of `Z_m` is read off
-- the residue `64 ^ m % (9 · 3 ^ (r + 1))` (`op114_n05d_Z_mod`), computed by splitting the exponent with
-- `Nat.pow_mul` / `Nat.pow_mod` (`op114_n05d_pow_mod_split`, chains of at most four factors; every literal exponent
-- decided is at most 81, the largest modulus is `9 · 3 ^ 30`).  The second tree is N04D's at `j ≥ 2`; the charts
-- `j = 0, 1` of the 18 units are decided the same way on the sheet `4 · Z_m`.
-- Tactics: exact, refine, obtain, rcases, rw, by_cases, omega, ring (one rearrangement of products), decide on closed
-- numerals and on the bounded quantifiers `∀ u < 27`, `∀ j < 13`, `∀ j < 5`, `∀ j < 3`, `∀ j < 2`.  No exponent
-- above 81 is decided.  No sorry / admit / axiom / native_decide / set_option.
-- Every theorem is preceded by a `-- LABEL: NEW (...)` line naming what it combines or decides.
--
-- THE TARGET (every `4^K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE.  What is proved: statement (A) and
-- statement (B) for every index whose unit part is below 27, i.e. for the 18 geometric families `u · 3^j`, and the
-- target instances `4 ^ (3m)` and `4 ^ (3m + 1)` on them.  In terms of the exponent `K`: every `K ≡ 0 (mod 3)` with
-- `K / 3 ≥ 1` and every `K ≡ 1 (mod 3)` with `K / 3 ≥ 2` (that is `K ≥ 3`, resp. `K ≥ 7`) whose index
-- `m = K / 3` has unit part `m / 3 ^ (v3 m)` below 27 (`op114_n05d_target_index`).  What remains: the units
-- `u ≥ 27` — for them the socket (`op114_n01c_socket`, `op114_n01c_socket_B`) is still an unproved input and their
-- remaining charts `j ≤ Q(u) − 2` are undecided.  (`K ≡ 2 (mod 3)` is dead for every `K` by MY21
-- `op114_my21_dead_class`, not restated here; the exception `K = 4`, `4 ^ 4 = 256 = 100111_3`, is below the target.)
--
-- CONTENTS:
--   §1 READING A ROW OFF A RESIDUE: `Z_m % 3 ^ L = ((64 ^ m % (9 · 3 ^ L) − 1) / 9) % 3 ^ L`; the split of a
--      residue (`a ^ (b · c) % M = (a ^ b % M) ^ c % M`) and its chains of two, three, four factors; row `r` of
--      `Z_m` and of `4 · Z_m` from the residue; the socket trit `Q` of `k · u · E_Q` from the residue of
--      `64 ^ (3 ^ Q)`; the unit list and the chart lists (bounded decisions)
--   §2 THE SOCKET FRONT OF THE UNITS BELOW 27: the 18 first socket trits `Q(u)` (maximum 14) and the 18 first
--      B-socket trits `QB(u)` (maximum 6), kernel-decided; the existential forms `∃ q ≤ 14`, `∃ q ≤ 6`; the chart
--      form (every chart `j ≥ Q(u) − 1` dies at row `j + Q(u)`)
--   §3 THE REMAINING CHARTS of the first tree (`j ≤ Q(u) − 2`): 25 death rows, kernel-decided
--   §4 THE SECOND TREE AT THE CHARTS `j = 0, 1`: 35 death rows of the sheet `4 · Z_(u · 3^j)` (`(u, j) = (1, 0)`
--      is the paid exception `4 · Z_1 = 28 = 1001_3`)
--   §5 THE CHART THEOREMS: every chart of every unit below 27 dies, in both trees
--   §6 THE UNIT-PART THEOREMS (`m / 3 ^ (v3 m) < 27`): (A), (B), the target instances `4 ^ (3m)`, `4 ^ (3m + 1)`
--      and the index form in `K`
--
-- DUPLICATE CHECK (branch head e63abce8; `bash $S/dupcheck.sh "<regex>"`; digests grepped; N01C, N01A, N04D read):
--   "unit_part|m / 3 \^ op114_a2_v3|socket_front|all_units"  ->  N04D `op114_n04d_all_units (j ≥ 2) (0 < u < 27) :
--       hasTernaryTwo (4 * Z (u * 3^j)) = true` (the second tree at `j ≥ 2`, the chart form) and
--       `op114_n04d_all_units_target`; MX3 `mx3_good3_table`, AX3 `op114_ax3_*_classes` (classes mod 27 of other
--       objects).  No statement about the unit part `m / 3 ^ op114_a2_v3 m` of an index; no `socket_front`.
--   "remaining|front|chart.*j = 0|j = 1"  ->  nothing on the chart (GSTTheAct `front_law` is another object).
--   "E 14|E 6\)|3 \^ 29|3 \^ 30|248378288768371|trit_of_residue|_Z_mod|pow_mod_split|residue_two|…"  ->  N01A
--       `op114_n01a_E_residue_four` (`E_j % 3^4`, j ≥ 2), `op114_n01a_seven_residue_two/_three/_four` (residues of
--       `7 · E_j` at j = 2, 3, 4), B2 `op114_b2_E_residue_two` (mod 9), C3TwoScale `op114_c3_Z_mod_three
--       (Z_m % 3 = m % 3)`, QW1 `op114_qw1_trit_of_residue` (a trit of `b / 3^j`, another object).  No residue of
--       `E_Q` or of `Z_(u · 3^j)` above `3 ^ 7`; `op114_n05d_Z_mod` is the general law behind `Z_m % 3 = m % 3`
--       (every level `L`, through the residue of `64 ^ m`): NEW.
--   "digit3 \(4 \* op114_bx1_Z [0-9]+\)|digit3 \(op114_bx1_Z [0-9]+ \* 3 \^ [01]\)"  ->  no hit: the death rows of
--       `Z_u`, `Z_(3u)` and of the sheets `4 · Z_u`, `4 · Z_(3u)` are in no file (N01D decides units 4, 7, 12, 13 at
--       one chart each through the spine; N04D starts at `j = 2`).
--   "op114_bx1_Z \(7 \* 3|op114_bx1_Z \(22 \* 3|op114_bx1_Z \(16 \* 3|…"  ->  N01A `op114_n01a_seven_first_two_two`
--       (`first2 (Z_(7 · 9)) 6`) and `op114_n01a_seven_first_two_four` (`first2 (Z_(7 · 81)) 10`): the two chart
--       instances of the family 7 are REUSED here (`op114_n05d_row_seven_two`, `_four`); N01A
--       `op114_n01a_seven_quiet_three` (quiet through row 8 at chart 3): the death row 19 at that chart is NEW;
--       N04D `op114_n04d_twentytwo_two_eight` / `_three_eight` / `_four_twelve` are the second tree at `j ≥ 2`.
--   "op114_n01c_socket|op114_n04d_all_units|op114_n01a_target_units|op114_n01c_A_reduction|op114_n01c_B_reduction"
--       ->  N01C `op114_n01c_socket` / `_socket_B` (the unproved inputs), `op114_n01c_A_reduction` /
--       `op114_n01c_B_reduction` (under the socket, (A) and (B) reduce to the remaining charts `j + 2 ≤ Q(u)`);
--       N04B `op114_n04b_digit_socket_iff`, N04A `op114_n04a_digit_socket_z_iff` (other forms of the socket input).
--       Nothing decides a socket trit: the socket front below 27, the remaining charts and the unit-part theorems
--       are NEW (they are the two sides of N01C's reduction, paid for the 18 units below 27).
--   "K % 3 = 0|K % 3 = 1|target_index|4 \^ K\) = true"  ->  MY21 `op114_my21_dead_class` (`K ≡ 2 (mod 3)`),
--       MY28 `op114_my28_exponents_five_to_twelve` (`5 ≤ K ≤ 12`), C3 `op114_c3_finite_13` (`K < 59049`), N14
--       `op114_n14_target_of_row3` (`K % 27` in a class list).  None states the target on the family of indices with
--       unit part below 27 (an unbounded family of `K`): `op114_n05d_target_index` is NEW.
--   Digests: "unit part" occurs only in digest-R3 (a remark on `4 ^ (3^s) − 1`); "socket front" in none.
--
-- CALCULATION (scripts/swarm/calc/N05DUnitPartLaw.py, python3 -I, 27 checks, 0 failures; `Z m % 3^L = ((64^m %
-- (9 · 3^L) − 1) / 9) % 3^L` checked against `Z m` on 206 indices × 6 levels):
--   THE SOCKET FRONT `Q(u)` (the first q with `digit3 (u · E q) q = 2`) for u = 1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16,
--   17, 19, 20, 22, 23, 25, 26: 1, 0, 3, 0, 14, 0, 1, 0, 2, 0, 4, 0, 1, 0, 6, 0, 2, 0 — maximum 14 (u = 7);
--   the B-socket front `QB(u)` (first q with `digit3 (4 · u · E q) q = 2`): 3, 0, 4, 0, 1, 0, 2, 0, 2, 0, 1, 0, 4, 0,
--   6, 0, 1, 0 — maximum 6 (u = 22); `digit3 (Z_(u · 3^j)) (j + Q(u)) = 2` whenever `Q(u) < j + 2` (u < 27, j < 8).
--   DEATH ROWS `D(u, j)` of `Z_(u · 3^j)` (first row with digit 2), j = 0 .. 12:
--     u \ j   0   1   2   3   4   5   6   7   8   9  10  11  12
--      1  :   1   2   3   4   5   6   7   8   9  10  11  12  13        13  :   3   3   4   5   6   7   8   9  10  11  12  13  14
--      2  :   0   1   2   3   4   5   6   7   8   9  10  11  12        14  :   0   1   2   3   4   5   6   7   8   9  10  11  12
--      4  :   8   9   5   6   7   8   9  10  11  12  13  14  15        16  :   3   4  12   7   8   9  10  11  12  13  14  15  16
--      5  :   0   1   2   3   4   5   6   7   8   9  10  11  12        17  :   0   1   2   3   4   5   6   7   8   9  10  11  12
--      7  :   2   8   6  19  10  12  14  16  18  20  25  25  29        19  :   1   2   3   4   5   6   7   8   9  10  11  12  13
--      8  :   0   1   2   3   4   5   6   7   8   9  10  11  12        20  :   0   1   2   3   4   5   6   7   8   9  10  11  12
--     10  :   1   2   3   4   5   6   7   8   9  10  11  12  13        22  :   2   5   6   8  12  11  12  13  14  15  16  17  18
--     11  :   0   1   2   3   4   5   6   7   8   9  10  11  12        23  :   0   1   2   3   4   5   6   7   8   9  10  11  12
--     25  :   4   3   4   5   6   7   8   9  10  11  12  13  14        26  :   0   1   2   3   4   5   6   7   8   9  10  11  12
--   On the charts `j ≥ Q(u) − 1` the death row is `j + Q(u)` (the socket front).  THE REMAINING CHARTS
--   (`j ≤ Q(u) − 2`, 25 of them) and their death rows: u = 7: j = 0 .. 12 → 2, 8, 6, 19, 10, 12, 14, 16, 18, 20, 25,
--   25, 29;  u = 22: j = 0 .. 4 → 2, 5, 6, 8, 12;  u = 16: j = 0, 1, 2 → 3, 4, 12;  u = 4: j = 0, 1 → 8, 9;
--   u = 13: j = 0 → 3;  u = 25: j = 0 → 4.  The deepest is `Z_(7 · 3^12) = Z_3720087`, death row 29 (rows 0..29 read
--   00000000000011010100000011100_3).  The rows of the remaining charts `Z_m` below the death row:
--     (4, 0): 100010102   (4, 1): 0101110012   (7, 0): 112   (7, 1): 011000102   (7, 2): 0011012
--     (7, 3): 00011010001100110002   (7, 4): 00001101012   (7, 5): 0000011010102   (7, 6): 000000110101002
--     (7, 7): 00000001101010002   (7, 8): 0000000011010100002   (7, 9): 000000000110101000002
--     (7, 10): 00000000001101010000000102   (7, 11): 00000000000110101000000102
--     (13, 0): 1012   (16, 0): 1102   (16, 1): 01112   (16, 2): 0011101110112   (22, 0): 102   (22, 1): 010002
--     (22, 2): 0010012   (22, 3): 000100102   (22, 4): 0000100100102   (25, 0): 11112
--   THE SECOND TREE at `j = 0` (death rows of `4 · Z_u` for u = 1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22,
--   23, 25, 26): none, 0, 8, 0, 1, 0, 4, 0, 7, 0, 1, 0, 2, 0, 2, 0, 1, 0 (u = 1 is the exception `4 · Z_1 = 28`);
--   at `j = 1` (death rows of `4 · Z_(3u)`): 5, 1, 4, 1, 2, 1, 3, 1, 3, 1, 2, 1, 4, 1, 5, 1, 2, 1.
--   THE UNIT-PART THEOREMS on the range `m < 3^8 = 6561`: all 116 indices with unit part below 27 have a digit 2 in
--   `Z_m`; all of them with `m ≥ 2` have one in `4 · Z_m`; `m = 1` is among them (`4 · Z_1 = 28` has no digit 2).
--   The target instances `4 ^ (3m)` (`1 ≤ m < 3^6`) and `4 ^ (3m + 1)` (`2 ≤ m < 3^6`) on the computed directly on
--   the powers: all have a digit 2.  166 exponents `5 ≤ K < 3000` are covered.
--   REFUTATIONS RECORDED: (1) the planned conjunction `hasTernaryTwo (4 ^ (3m)) = true ∧ hasTernaryTwo (4 ^ (3m+1)) = true`
--   for `1 ≤ m` is FALSE at `m = 1`: `4 ^ (3 · 1 + 1) = 4 ^ 4 = 256 = 100111_3` has no digit 2 — the second
--   component needs `2 ≤ m` (`op114_n05d_target_one`), the first holds at `m = 1` (`4 ^ 3 = 64 = 2101_3`).
--   (2) the guess that both trees die at the same row at `j = 0` is false: `Z_7` dies at row 2, `4 · Z_7 = 196`
--   at row 1.
-- THE TARGET IS NOT PROVED HERE (see above: the units `u ≥ 27`, their socket and their remaining charts).
import ErdosTernary2
import MY49QuietTilingLaw
import BX1RepunitReductionLaw
import A2BinomialLaw
import B2SpineLaw
import SZ2QuietPassLaw
import C4MinusHalfLaw
import N01AZoneFamiliesLaw
import N01CSocketLaw
import N01DBTreeZoneLaw
import N04DSecondTreeUnitsLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 1. Reading a row of `Z_m` off a residue of `64 ^ m` -/

/-- **THE ROWS OF `Z_m` THROUGH A RESIDUE.**  `9 Z_m + 1 = 64 ^ m`, so `Z_m = (64 ^ m − 1) / 9`: the rows `0 .. L−1`
of `Z_m` are the rows of `(R − 1) / 9`, where `R` is the residue of `64 ^ m` modulo `9 · 3 ^ L`. -/
-- LABEL: NEW (op114_bx1_Z_pow + Nat.div_add_mod)
theorem op114_n05d_Z_mod (m L R : Nat) (h : 64 ^ m % (9 * 3 ^ L) = R) :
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

/-- **THE SPLIT OF A RESIDUE**: `a ^ (b · c) % M = (a ^ b % M) ^ c % M` (core `Nat.pow_mul`, `Nat.pow_mod`): a residue
of a power with a large exponent is computed from residues whose literal exponents stay small. -/
-- LABEL: NEW (core Nat.pow_mul + Nat.pow_mod)
theorem op114_n05d_pow_mod_split (a b c M : Nat) : a ^ (b * c) % M = (a ^ b % M) ^ c % M := by
  rw [Nat.pow_mul a b c, Nat.pow_mod (a ^ b) c M]

/-- A chain of two splits: from the residues `R1` of `a ^ b` and `R2` of `R1 ^ c`. -/
-- LABEL: NEW (op114_n05d_pow_mod_split twice)
theorem op114_n05d_residue_two (a b c M R1 R2 : Nat) (h1 : a ^ b % M = R1) (h2 : R1 ^ c % M = R2) :
    a ^ (b * c) % M = R2 := by
  rw [op114_n05d_pow_mod_split a b c M, h1, h2]

/-- A chain of three splits. -/
-- LABEL: NEW (op114_n05d_pow_mod_split three times)
theorem op114_n05d_residue_three (a b c d M R1 R2 R3 : Nat) (h1 : a ^ b % M = R1) (h2 : R1 ^ c % M = R2)
    (h3 : R2 ^ d % M = R3) : a ^ (b * (c * d)) % M = R3 := by
  rw [op114_n05d_pow_mod_split a b (c * d) M, op114_n05d_pow_mod_split (a ^ b % M) c d M, h1, h2, h3]

/-- A chain of four splits (the longest chain used below: `3 ^ 14 = 81 · 81 · 81 · 9`). -/
-- LABEL: NEW (op114_n05d_pow_mod_split four times)
theorem op114_n05d_residue_four (a b c d e M R1 R2 R3 R4 : Nat) (h1 : a ^ b % M = R1) (h2 : R1 ^ c % M = R2)
    (h3 : R2 ^ d % M = R3) (h4 : R3 ^ e % M = R4) : a ^ (b * (c * (d * e))) % M = R4 := by
  rw [op114_n05d_pow_mod_split a b (c * (d * e)) M, op114_n05d_pow_mod_split (a ^ b % M) c (d * e) M,
    op114_n05d_pow_mod_split ((a ^ b % M) ^ c % M) d e M, h1, h2, h3, h4]

/-- **ROW `r` OF `Z_m` FROM THE RESIDUE**: if `r < L` and `64 ^ m ≡ R (mod 9 · 3 ^ L)`, row `r` of `Z_m` is row `r`
of `(R − 1) / 9`. -/
-- LABEL: NEW (op114_n05d_Z_mod + my49_digit3_congr)
theorem op114_n05d_digit_A_of_residue (m L r R : Nat) (hr : r < L) (h : 64 ^ m % (9 * 3 ^ L) = R)
    (hd : digit3 ((R - 1) / 9) r = 2) : digit3 (op114_bx1_Z m) r = 2 :=
  (my49_digit3_congr (op114_bx1_Z m) ((R - 1) / 9) L r (op114_n05d_Z_mod m L R h) hr).trans hd

/-- **ROW `r` OF THE SHEET `4 · Z_m` FROM THE RESIDUE**: the same rows, multiplied by 4. -/
-- LABEL: NEW (op114_n05d_Z_mod + Nat.mul_mod + my49_digit3_congr)
theorem op114_n05d_digit_B_of_residue (m L r R : Nat) (hr : r < L) (h : 64 ^ m % (9 * 3 ^ L) = R)
    (hd : digit3 (4 * ((R - 1) / 9)) r = 2) : digit3 (4 * op114_bx1_Z m) r = 2 := by
  have hz := op114_n05d_Z_mod m L R h
  have hc : (4 * op114_bx1_Z m) % 3 ^ L = (4 * ((R - 1) / 9)) % 3 ^ L := by
    rw [Nat.mul_mod 4 (op114_bx1_Z m) (3 ^ L), hz, ← Nat.mul_mod 4 ((R - 1) / 9) (3 ^ L)]
  exact (my49_digit3_congr (4 * op114_bx1_Z m) (4 * ((R - 1) / 9)) L r hc hr).trans hd

/-- **THE SOCKET TRIT OF `k · u` FROM A RESIDUE OF THE TOWER**: trit `Q` of `k · u · E_Q` is row `2Q` of
`k · u · Z_(3^Q)` (B2: `3 ^ Q · E_Q = Z_(3^Q)`, digit shift by `Q`), and the rows of `Z_(3^Q)` below `2Q + 1` are read
off the residue `R` of `64 ^ (3 ^ Q)` modulo `9 · 3 ^ (2Q + 1)`.  `k = 1` reads the socket trits, `k = 4` the
B-socket trits (the sheet `4 · Z`). -/
-- LABEL: NEW (op114_b2_E_mul + op114_b2_digit_shift + op114_n05d_Z_mod + Nat.mul_mod + my49_digit3_congr)
theorem op114_n05d_trit_of_residue (k u Q R : Nat) (h : 64 ^ 3 ^ Q % (9 * 3 ^ (2 * Q + 1)) = R)
    (hd : digit3 (k * u * ((R - 1) / 9)) (Q + Q) = 2) : digit3 (k * u * op114_b2_E Q) Q = 2 := by
  have hz := op114_n05d_Z_mod (3 ^ Q) (2 * Q + 1) R h
  have hmul : 3 ^ Q * (k * u * op114_b2_E Q) = k * u * op114_bx1_Z (3 ^ Q) := by
    rw [← op114_b2_E_mul Q]
    ring
  have hc : (k * u * op114_bx1_Z (3 ^ Q)) % 3 ^ (2 * Q + 1) = (k * u * ((R - 1) / 9)) % 3 ^ (2 * Q + 1) := by
    rw [Nat.mul_mod (k * u) (op114_bx1_Z (3 ^ Q)) (3 ^ (2 * Q + 1)), hz,
      ← Nat.mul_mod (k * u) ((R - 1) / 9) (3 ^ (2 * Q + 1))]
  rw [← op114_b2_digit_shift Q Q (k * u * op114_b2_E Q), hmul]
  exact (my49_digit3_congr (k * u * op114_bx1_Z (3 ^ Q)) (k * u * ((R - 1) / 9)) (2 * Q + 1) (Q + Q) hc (by omega)).trans hd

/-- The units below 27: a bounded decision on 26 indices (the multiples of 3 are excluded). -/
-- LABEL: NEW (kernel numerals: 26 indices)
theorem op114_n05d_units_data : ∀ u < 27, 1 ≤ u → u % 3 ≠ 0 →
    u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8 ∨ u = 10 ∨ u = 11 ∨ u = 13 ∨ u = 14 ∨ u = 16 ∨ u = 17 ∨
      u = 19 ∨ u = 20 ∨ u = 22 ∨ u = 23 ∨ u = 25 ∨ u = 26 := by
  decide

/-- The charts below 13 (the remaining charts of the unit 7): a bounded decision. -/
-- LABEL: NEW (kernel numerals: 13 charts)
theorem op114_n05d_below_thirteen : ∀ j < 13,
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by
  decide

/-- The charts below 5 (the remaining charts of the unit 22). -/
-- LABEL: NEW (kernel numerals: 5 charts)
theorem op114_n05d_below_five : ∀ j < 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
  decide

/-- The charts below 3 (the remaining charts of the unit 16). -/
-- LABEL: NEW (kernel numerals: 3 charts)
theorem op114_n05d_below_three : ∀ j < 3, j = 0 ∨ j = 1 ∨ j = 2 := by
  decide

/-- The charts below 2 (the remaining charts of the unit 4). -/
-- LABEL: NEW (kernel numerals: 2 charts)
theorem op114_n05d_below_two : ∀ j < 2, j = 0 ∨ j = 1 := by
  decide

/-! ## 2. The socket front of the units below 27: the first socket trits, kernel-decided -/

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_one : digit3 (1 * op114_b2_E 1) 1 = 2 := by
  have hres : 64 ^ 3 ^ 1 % (9 * 3 ^ (2 * 1 + 1)) = 190 := by decide
  exact op114_n05d_trit_of_residue 1 1 1 190 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_two : digit3 (2 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 1 2 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_four : digit3 (4 * op114_b2_E 3) 3 = 2 := by
  have hres : 64 ^ 3 ^ 3 % (9 * 3 ^ (2 * 3 + 1)) = 3889 := by decide
  exact op114_n05d_trit_of_residue 1 4 3 3889 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_five : digit3 (5 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 1 5 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_seven : digit3 (7 * op114_b2_E 14) 14 = 2 := by
  have hres : 64 ^ 3 ^ 14 % (9 * 3 ^ (2 * 14 + 1)) = 248378288768371 := by
    rw [show (3 ^ 14 : Nat) = (81 * (81 * (81 * 9))) from by decide]
    have h1 : 64 ^ 81 % (9 * 3 ^ (2 * 14 + 1)) = 541068712654456 := by decide
    have h2 : 541068712654456 ^ 81 % (9 * 3 ^ (2 * 14 + 1)) = 561409649276644 := by decide
    have h3 : 561409649276644 ^ 81 % (9 * 3 ^ (2 * 14 + 1)) = 347872682010385 := by decide
    have h4 : 347872682010385 ^ 9 % (9 * 3 ^ (2 * 14 + 1)) = 248378288768371 := by decide
    exact op114_n05d_residue_four 64 81 81 81 9 (9 * 3 ^ (2 * 14 + 1)) 541068712654456 561409649276644 347872682010385 248378288768371 h1 h2 h3 h4
  exact op114_n05d_trit_of_residue 1 7 14 248378288768371 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_eight : digit3 (8 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 1 8 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_ten : digit3 (10 * op114_b2_E 1) 1 = 2 := by
  have hres : 64 ^ 3 ^ 1 % (9 * 3 ^ (2 * 1 + 1)) = 190 := by decide
  exact op114_n05d_trit_of_residue 1 10 1 190 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_eleven : digit3 (11 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 1 11 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_thirteen : digit3 (13 * op114_b2_E 2) 2 = 2 := by
  have hres : 64 ^ 3 ^ 2 % (9 * 3 ^ (2 * 2 + 1)) = 1297 := by decide
  exact op114_n05d_trit_of_residue 1 13 2 1297 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_fourteen : digit3 (14 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 1 14 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_sixteen : digit3 (16 * op114_b2_E 4) 4 = 2 := by
  have hres : 64 ^ 3 ^ 4 % (9 * 3 ^ (2 * 4 + 1)) = 129763 := by decide
  exact op114_n05d_trit_of_residue 1 16 4 129763 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_seventeen : digit3 (17 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 1 17 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_nineteen : digit3 (19 * op114_b2_E 1) 1 = 2 := by
  have hres : 64 ^ 3 ^ 1 % (9 * 3 ^ (2 * 1 + 1)) = 190 := by decide
  exact op114_n05d_trit_of_residue 1 19 1 190 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_twenty : digit3 (20 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 1 20 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_twentytwo : digit3 (22 * op114_b2_E 6) 6 = 2 := by
  have hres : 64 ^ 3 ^ 6 % (9 * 3 ^ (2 * 6 + 1)) = 4356505 := by
    rw [show (3 ^ 6 : Nat) = (81 * 9) from by decide]
    have h1 : 64 ^ 81 % (9 * 3 ^ (2 * 6 + 1)) = 12707200 := by decide
    have h2 : 12707200 ^ 9 % (9 * 3 ^ (2 * 6 + 1)) = 4356505 := by decide
    exact op114_n05d_residue_two 64 81 9 (9 * 3 ^ (2 * 6 + 1)) 12707200 4356505 h1 h2
  exact op114_n05d_trit_of_residue 1 22 6 4356505 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_twentythree : digit3 (23 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 1 23 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_twentyfive : digit3 (25 * op114_b2_E 2) 2 = 2 := by
  have hres : 64 ^ 3 ^ 2 % (9 * 3 ^ (2 * 2 + 1)) = 1297 := by decide
  exact op114_n05d_trit_of_residue 1 25 2 1297 hres (by decide)

-- LABEL: NEW (kernel decision: the socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_trit_twentysix : digit3 (26 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 1 26 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_one : digit3 (4 * 1 * op114_b2_E 3) 3 = 2 := by
  have hres : 64 ^ 3 ^ 3 % (9 * 3 ^ (2 * 3 + 1)) = 3889 := by decide
  exact op114_n05d_trit_of_residue 4 1 3 3889 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_two : digit3 (4 * 2 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 4 2 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_four : digit3 (4 * 4 * op114_b2_E 4) 4 = 2 := by
  have hres : 64 ^ 3 ^ 4 % (9 * 3 ^ (2 * 4 + 1)) = 129763 := by decide
  exact op114_n05d_trit_of_residue 4 4 4 129763 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_five : digit3 (4 * 5 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 4 5 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_seven : digit3 (4 * 7 * op114_b2_E 1) 1 = 2 := by
  have hres : 64 ^ 3 ^ 1 % (9 * 3 ^ (2 * 1 + 1)) = 190 := by decide
  exact op114_n05d_trit_of_residue 4 7 1 190 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_eight : digit3 (4 * 8 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 4 8 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_ten : digit3 (4 * 10 * op114_b2_E 2) 2 = 2 := by
  have hres : 64 ^ 3 ^ 2 % (9 * 3 ^ (2 * 2 + 1)) = 1297 := by decide
  exact op114_n05d_trit_of_residue 4 10 2 1297 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_eleven : digit3 (4 * 11 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 4 11 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_thirteen : digit3 (4 * 13 * op114_b2_E 2) 2 = 2 := by
  have hres : 64 ^ 3 ^ 2 % (9 * 3 ^ (2 * 2 + 1)) = 1297 := by decide
  exact op114_n05d_trit_of_residue 4 13 2 1297 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_fourteen : digit3 (4 * 14 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 4 14 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_sixteen : digit3 (4 * 16 * op114_b2_E 1) 1 = 2 := by
  have hres : 64 ^ 3 ^ 1 % (9 * 3 ^ (2 * 1 + 1)) = 190 := by decide
  exact op114_n05d_trit_of_residue 4 16 1 190 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_seventeen : digit3 (4 * 17 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 4 17 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_nineteen : digit3 (4 * 19 * op114_b2_E 4) 4 = 2 := by
  have hres : 64 ^ 3 ^ 4 % (9 * 3 ^ (2 * 4 + 1)) = 129763 := by decide
  exact op114_n05d_trit_of_residue 4 19 4 129763 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_twenty : digit3 (4 * 20 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 4 20 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_twentytwo : digit3 (4 * 22 * op114_b2_E 6) 6 = 2 := by
  have hres : 64 ^ 3 ^ 6 % (9 * 3 ^ (2 * 6 + 1)) = 4356505 := by
    rw [show (3 ^ 6 : Nat) = (81 * 9) from by decide]
    have h1 : 64 ^ 81 % (9 * 3 ^ (2 * 6 + 1)) = 12707200 := by decide
    have h2 : 12707200 ^ 9 % (9 * 3 ^ (2 * 6 + 1)) = 4356505 := by decide
    exact op114_n05d_residue_two 64 81 9 (9 * 3 ^ (2 * 6 + 1)) 12707200 4356505 h1 h2
  exact op114_n05d_trit_of_residue 4 22 6 4356505 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_twentythree : digit3 (4 * 23 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 4 23 0 10 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_twentyfive : digit3 (4 * 25 * op114_b2_E 1) 1 = 2 := by
  have hres : 64 ^ 3 ^ 1 % (9 * 3 ^ (2 * 1 + 1)) = 190 := by decide
  exact op114_n05d_trit_of_residue 4 25 1 190 hres (by decide)

-- LABEL: NEW (kernel decision: the B-socket trit of u through the residue of 64 ^ (3 ^ Q) modulo 9 · 3 ^ (2Q + 1))
theorem op114_n05d_B_trit_twentysix : digit3 (4 * 26 * op114_b2_E 0) 0 = 2 := by
  have hres : 64 ^ 3 ^ 0 % (9 * 3 ^ (2 * 0 + 1)) = 10 := by decide
  exact op114_n05d_trit_of_residue 4 26 0 10 hres (by decide)


/-- **THE SOCKET FRONT OF THE UNITS BELOW 27**: every unit `1 ≤ u < 27` has a socket trit `q ≤ 14`.  This is the
finite front of the chart socket `op114_n01c_socket` on the units below 27 (the socket itself is an unproved input). -/
-- LABEL: NEW (the 18 trit decisions of this section + op114_n05d_units_data)
theorem op114_n05d_socket_front (u : Nat) (hu1 : 1 ≤ u) (hu : u < 27) (hu3 : u % 3 ≠ 0) :
    ∃ q : Nat, q ≤ 14 ∧ digit3 (u * op114_b2_E q) q = 2 := by
  rcases op114_n05d_units_data u hu hu1 hu3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by omega, op114_n05d_trit_one⟩
  · exact ⟨0, by omega, op114_n05d_trit_two⟩
  · exact ⟨3, by omega, op114_n05d_trit_four⟩
  · exact ⟨0, by omega, op114_n05d_trit_five⟩
  · exact ⟨14, by omega, op114_n05d_trit_seven⟩
  · exact ⟨0, by omega, op114_n05d_trit_eight⟩
  · exact ⟨1, by omega, op114_n05d_trit_ten⟩
  · exact ⟨0, by omega, op114_n05d_trit_eleven⟩
  · exact ⟨2, by omega, op114_n05d_trit_thirteen⟩
  · exact ⟨0, by omega, op114_n05d_trit_fourteen⟩
  · exact ⟨4, by omega, op114_n05d_trit_sixteen⟩
  · exact ⟨0, by omega, op114_n05d_trit_seventeen⟩
  · exact ⟨1, by omega, op114_n05d_trit_nineteen⟩
  · exact ⟨0, by omega, op114_n05d_trit_twenty⟩
  · exact ⟨6, by omega, op114_n05d_trit_twentytwo⟩
  · exact ⟨0, by omega, op114_n05d_trit_twentythree⟩
  · exact ⟨2, by omega, op114_n05d_trit_twentyfive⟩
  · exact ⟨0, by omega, op114_n05d_trit_twentysix⟩

/-- **THE SOCKET FRONT ON THE CHARTS**: every unit below 27 has a trit `q ≤ 14` that kills every chart `j ≥ q − 1`
at row `j + q` (N01C `op114_n01c_death_row` on the front): the charts `j ≥ Q(u) − 1` of each unit are settled. -/
-- LABEL: NEW (op114_n05d_socket_front + op114_n01c_death_row)
theorem op114_n05d_socket_front_chart (u : Nat) (hu1 : 1 ≤ u) (hu : u < 27) (hu3 : u % 3 ≠ 0) :
    ∃ q : Nat, q ≤ 14 ∧ ∀ j : Nat, q < j + 2 → digit3 (op114_bx1_Z (u * 3 ^ j)) (j + q) = 2 := by
  obtain ⟨q, hq, ht⟩ := op114_n05d_socket_front u hu1 hu hu3
  exact ⟨q, hq, fun j hj => op114_n01c_death_row u j q hj ht⟩

/-- **THE B-SOCKET FRONT OF THE UNITS BELOW 27**: every unit below 27 has a B-socket trit `q ≤ 6` (a trit `q` with
trit `q` of `4 · u · E_q` equal to 2); the front of the B-socket `op114_n01c_socket_B` on the units below 27. -/
-- LABEL: NEW (the 18 B-trit decisions of this section + op114_n05d_units_data)
theorem op114_n05d_B_socket_front (u : Nat) (hu1 : 1 ≤ u) (hu : u < 27) (hu3 : u % 3 ≠ 0) :
    ∃ q : Nat, q ≤ 6 ∧ digit3 (4 * u * op114_b2_E q) q = 2 := by
  rcases op114_n05d_units_data u hu hu1 hu3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, by omega, op114_n05d_B_trit_one⟩
  · exact ⟨0, by omega, op114_n05d_B_trit_two⟩
  · exact ⟨4, by omega, op114_n05d_B_trit_four⟩
  · exact ⟨0, by omega, op114_n05d_B_trit_five⟩
  · exact ⟨1, by omega, op114_n05d_B_trit_seven⟩
  · exact ⟨0, by omega, op114_n05d_B_trit_eight⟩
  · exact ⟨2, by omega, op114_n05d_B_trit_ten⟩
  · exact ⟨0, by omega, op114_n05d_B_trit_eleven⟩
  · exact ⟨2, by omega, op114_n05d_B_trit_thirteen⟩
  · exact ⟨0, by omega, op114_n05d_B_trit_fourteen⟩
  · exact ⟨1, by omega, op114_n05d_B_trit_sixteen⟩
  · exact ⟨0, by omega, op114_n05d_B_trit_seventeen⟩
  · exact ⟨4, by omega, op114_n05d_B_trit_nineteen⟩
  · exact ⟨0, by omega, op114_n05d_B_trit_twenty⟩
  · exact ⟨6, by omega, op114_n05d_B_trit_twentytwo⟩
  · exact ⟨0, by omega, op114_n05d_B_trit_twentythree⟩
  · exact ⟨1, by omega, op114_n05d_B_trit_twentyfive⟩
  · exact ⟨0, by omega, op114_n05d_B_trit_twentysix⟩

/-! ## 3. The remaining charts of the first tree (`j ≤ Q(u) − 2`): the death rows, kernel-decided -/

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_four_zero : digit3 (op114_bx1_Z (4 * 3 ^ 0)) 8 = 2 := by
  have hres : 64 ^ (4 * 3 ^ 0) % (9 * 3 ^ 9) = 125398 := by decide
  exact op114_n05d_digit_A_of_residue (4 * 3 ^ 0) 9 8 125398 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_four_one : digit3 (op114_bx1_Z (4 * 3 ^ 1)) 9 = 2 := by
  have hres : 64 ^ (4 * 3 ^ 1) % (9 * 3 ^ 10) = 416530 := by decide
  exact op114_n05d_digit_A_of_residue (4 * 3 ^ 1) 10 9 416530 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_seven_zero : digit3 (op114_bx1_Z (7 * 3 ^ 0)) 2 = 2 := by
  have hres : 64 ^ (7 * 3 ^ 0) % (9 * 3 ^ 3) = 199 := by decide
  exact op114_n05d_digit_A_of_residue (7 * 3 ^ 0) 3 2 199 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_seven_one : digit3 (op114_bx1_Z (7 * 3 ^ 1)) 8 = 2 := by
  have hres : 64 ^ (7 * 3 ^ 1) % (9 * 3 ^ 9) = 124768 := by decide
  exact op114_n05d_digit_A_of_residue (7 * 3 ^ 1) 9 8 124768 (by omega) hres (by decide)

-- LABEL: NEW (the digit component of N01A op114_n01a_seven_first_two_two: the death row 6 of Z_(7 · 9))
theorem op114_n05d_row_seven_two : digit3 (op114_bx1_Z (7 * 3 ^ 2)) 6 = 2 :=
  op114_n01a_seven_first_two_two.2

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_seven_three : digit3 (op114_bx1_Z (7 * 3 ^ 3)) 19 = 2 := by
  have hres : 64 ^ (7 * 3 ^ 3) % (9 * 3 ^ 20) = 21095026588 := by decide
  exact op114_n05d_digit_A_of_residue (7 * 3 ^ 3) 20 19 21095026588 (by omega) hres (by decide)

-- LABEL: NEW (the digit component of N01A op114_n01a_seven_first_two_four: the death row 10 of Z_(7 · 81))
theorem op114_n05d_row_seven_four : digit3 (op114_bx1_Z (7 * 3 ^ 4)) 10 = 2 :=
  op114_n01a_seven_first_two_four.2

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_seven_five : digit3 (op114_bx1_Z (7 * 3 ^ 5)) 12 = 2 := by
  have hres : 64 ^ (7 * 3 ^ 5) % (9 * 3 ^ 13) = 10165177 := by
    rw [show (3 ^ 5 : Nat) = (81 * 3) from by decide]
    have h1 : 64 ^ 7 % (9 * 3 ^ 13) = 6073255 := by decide
    have h2 : 6073255 ^ 81 % (9 * 3 ^ 13) = 4451275 := by decide
    have h3 : 4451275 ^ 3 % (9 * 3 ^ 13) = 10165177 := by decide
    exact op114_n05d_residue_three 64 7 81 3 (9 * 3 ^ 13) 6073255 4451275 10165177 h1 h2 h3
  exact op114_n05d_digit_A_of_residue (7 * 3 ^ 5) 13 12 10165177 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_seven_six : digit3 (op114_bx1_Z (7 * 3 ^ 6)) 14 = 2 := by
  have hres : 64 ^ (7 * 3 ^ 6) % (9 * 3 ^ 15) = 87891157 := by
    rw [show (3 ^ 6 : Nat) = (81 * 9) from by decide]
    have h1 : 64 ^ 7 % (9 * 3 ^ 15) = 49119976 := by decide
    have h2 : 49119976 ^ 81 % (9 * 3 ^ 15) = 61846903 := by decide
    have h3 : 61846903 ^ 9 % (9 * 3 ^ 15) = 87891157 := by decide
    exact op114_n05d_residue_three 64 7 81 9 (9 * 3 ^ 15) 49119976 61846903 87891157 h1 h2 h3
  exact op114_n05d_digit_A_of_residue (7 * 3 ^ 6) 15 14 87891157 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_seven_seven : digit3 (op114_bx1_Z (7 * 3 ^ 7)) 16 = 2 := by
  have hres : 64 ^ (7 * 3 ^ 7) % (9 * 3 ^ 17) = 780234121 := by
    rw [show (3 ^ 7 : Nat) = (81 * 27) from by decide]
    have h1 : 64 ^ 7 % (9 * 3 ^ 17) = 49119976 := by decide
    have h2 : 49119976 ^ 81 % (9 * 3 ^ 17) = 61846903 := by decide
    have h3 : 61846903 ^ 27 % (9 * 3 ^ 17) = 780234121 := by decide
    exact op114_n05d_residue_three 64 7 81 27 (9 * 3 ^ 17) 49119976 61846903 780234121 h1 h2 h3
  exact op114_n05d_digit_A_of_residue (7 * 3 ^ 7) 17 16 780234121 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_seven_eight : digit3 (op114_bx1_Z (7 * 3 ^ 8)) 18 = 2 := by
  have hres : 64 ^ (7 * 3 ^ 8) % (9 * 3 ^ 19) = 6989748229 := by
    rw [show (3 ^ 8 : Nat) = (81 * 81) from by decide]
    have h1 : 64 ^ 7 % (9 * 3 ^ 19) = 4698165844 := by decide
    have h2 : 4698165844 ^ 81 % (9 * 3 ^ 19) = 1224108370 := by decide
    have h3 : 1224108370 ^ 81 % (9 * 3 ^ 19) = 6989748229 := by decide
    exact op114_n05d_residue_three 64 7 81 81 (9 * 3 ^ 19) 4698165844 1224108370 6989748229 h1 h2 h3
  exact op114_n05d_digit_A_of_residue (7 * 3 ^ 8) 19 18 6989748229 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_seven_nine : digit3 (op114_bx1_Z (7 * 3 ^ 9)) 20 = 2 := by
  have hres : 64 ^ (7 * 3 ^ 9) % (9 * 3 ^ 21) = 62810657497 := by
    rw [show (3 ^ 9 : Nat) = (81 * (81 * 3)) from by decide]
    have h1 : 64 ^ 7 % (9 * 3 ^ 21) = 67460285062 := by decide
    have h2 : 67460285062 ^ 81 % (9 * 3 ^ 21) = 84906933994 := by decide
    have h3 : 84906933994 ^ 81 % (9 * 3 ^ 21) = 59291514244 := by decide
    have h4 : 59291514244 ^ 3 % (9 * 3 ^ 21) = 62810657497 := by decide
    exact op114_n05d_residue_four 64 7 81 81 3 (9 * 3 ^ 21) 67460285062 84906933994 59291514244 62810657497 h1 h2 h3 h4
  exact op114_n05d_digit_A_of_residue (7 * 3 ^ 9) 21 20 62810657497 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_seven_ten : digit3 (op114_bx1_Z (7 * 3 ^ 10)) 25 = 2 := by
  have hres : 64 ^ (7 * 3 ^ 10) % (9 * 3 ^ 26) = 16098629194252 := by
    rw [show (3 ^ 10 : Nat) = (81 * (81 * 9)) from by decide]
    have h1 : 64 ^ 7 % (9 * 3 ^ 26) = 4398046511104 := by decide
    have h2 : 4398046511104 ^ 81 % (9 * 3 ^ 26) = 12700092896812 := by decide
    have h3 : 12700092896812 ^ 81 % (9 * 3 ^ 26) = 22277081717416 := by decide
    have h4 : 22277081717416 ^ 9 % (9 * 3 ^ 26) = 16098629194252 := by decide
    exact op114_n05d_residue_four 64 7 81 81 9 (9 * 3 ^ 26) 4398046511104 12700092896812 22277081717416 16098629194252 h1 h2 h3 h4
  exact op114_n05d_digit_A_of_residue (7 * 3 ^ 10) 26 25 16098629194252 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_seven_eleven : digit3 (op114_bx1_Z (7 * 3 ^ 11)) 25 = 2 := by
  have hres : 64 ^ (7 * 3 ^ 11) % (9 * 3 ^ 26) = 16098920423920 := by
    rw [show (3 ^ 11 : Nat) = (81 * (81 * 27)) from by decide]
    have h1 : 64 ^ 7 % (9 * 3 ^ 26) = 4398046511104 := by decide
    have h2 : 4398046511104 ^ 81 % (9 * 3 ^ 26) = 12700092896812 := by decide
    have h3 : 12700092896812 ^ 81 % (9 * 3 ^ 26) = 22277081717416 := by decide
    have h4 : 22277081717416 ^ 27 % (9 * 3 ^ 26) = 16098920423920 := by decide
    exact op114_n05d_residue_four 64 7 81 81 27 (9 * 3 ^ 26) 4398046511104 12700092896812 22277081717416 16098920423920 h1 h2 h3 h4
  exact op114_n05d_digit_A_of_residue (7 * 3 ^ 11) 26 25 16098920423920 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_seven_twelve : digit3 (op114_bx1_Z (7 * 3 ^ 12)) 29 = 2 := by
  have hres : 64 ^ (7 * 3 ^ 12) % (9 * 3 ^ 30) = 1268392358869678 := by
    rw [show (3 ^ 12 : Nat) = (81 * (81 * 81)) from by decide]
    have h1 : 64 ^ 7 % (9 * 3 ^ 30) = 4398046511104 := by decide
    have h2 : 4398046511104 ^ 81 % (9 * 3 ^ 30) = 561743111815876 := by decide
    have h3 : 561743111815876 ^ 81 % (9 * 3 ^ 30) = 1188993496920427 := by decide
    have h4 : 1188993496920427 ^ 81 % (9 * 3 ^ 30) = 1268392358869678 := by decide
    exact op114_n05d_residue_four 64 7 81 81 81 (9 * 3 ^ 30) 4398046511104 561743111815876 1188993496920427 1268392358869678 h1 h2 h3 h4
  exact op114_n05d_digit_A_of_residue (7 * 3 ^ 12) 30 29 1268392358869678 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_thirteen_zero : digit3 (op114_bx1_Z (13 * 3 ^ 0)) 3 = 2 := by
  have hres : 64 ^ (13 * 3 ^ 0) % (9 * 3 ^ 4) = 577 := by decide
  exact op114_n05d_digit_A_of_residue (13 * 3 ^ 0) 4 3 577 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_sixteen_zero : digit3 (op114_bx1_Z (16 * 3 ^ 0)) 3 = 2 := by
  have hres : 64 ^ (16 * 3 ^ 0) % (9 * 3 ^ 4) = 523 := by decide
  exact op114_n05d_digit_A_of_residue (16 * 3 ^ 0) 4 3 523 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_sixteen_one : digit3 (op114_bx1_Z (16 * 3 ^ 1)) 4 = 2 := by
  have hres : 64 ^ (16 * 3 ^ 1) % (9 * 3 ^ 5) = 1810 := by decide
  exact op114_n05d_digit_A_of_residue (16 * 3 ^ 1) 5 4 1810 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_sixteen_two : digit3 (op114_bx1_Z (16 * 3 ^ 2)) 12 = 2 := by
  have hres : 64 ^ (16 * 3 ^ 2) % (9 * 3 ^ 13) = 11778049 := by decide
  exact op114_n05d_digit_A_of_residue (16 * 3 ^ 2) 13 12 11778049 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_twentytwo_zero : digit3 (op114_bx1_Z (22 * 3 ^ 0)) 2 = 2 := by
  have hres : 64 ^ (22 * 3 ^ 0) % (9 * 3 ^ 3) = 172 := by decide
  exact op114_n05d_digit_A_of_residue (22 * 3 ^ 0) 3 2 172 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_twentytwo_one : digit3 (op114_bx1_Z (22 * 3 ^ 1)) 5 = 2 := by
  have hres : 64 ^ (22 * 3 ^ 1) % (9 * 3 ^ 6) = 4402 := by decide
  exact op114_n05d_digit_A_of_residue (22 * 3 ^ 1) 6 5 4402 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_twentytwo_two : digit3 (op114_bx1_Z (22 * 3 ^ 2)) 6 = 2 := by
  have hres : 64 ^ (22 * 3 ^ 2) % (9 * 3 ^ 7) = 15391 := by decide
  exact op114_n05d_digit_A_of_residue (22 * 3 ^ 2) 7 6 15391 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_twentytwo_three : digit3 (op114_bx1_Z (22 * 3 ^ 3)) 8 = 2 := by
  have hres : 64 ^ (22 * 3 ^ 3) % (9 * 3 ^ 9) = 124903 := by
    rw [show (3 ^ 3 : Nat) = 27 from by decide]
    have h1 : 64 ^ 22 % (9 * 3 ^ 9) = 13537 := by decide
    have h2 : 13537 ^ 27 % (9 * 3 ^ 9) = 124903 := by decide
    exact op114_n05d_residue_two 64 22 27 (9 * 3 ^ 9) 13537 124903 h1 h2
  exact op114_n05d_digit_A_of_residue (22 * 3 ^ 3) 9 8 124903 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_twentytwo_four : digit3 (op114_bx1_Z (22 * 3 ^ 4)) 12 = 2 := by
  have hres : 64 ^ (22 * 3 ^ 4) % (9 * 3 ^ 13) = 10117792 := by
    rw [show (3 ^ 4 : Nat) = 81 from by decide]
    have h1 : 64 ^ 22 % (9 * 3 ^ 13) = 13476709 := by decide
    have h2 : 13476709 ^ 81 % (9 * 3 ^ 13) = 10117792 := by decide
    exact op114_n05d_residue_two 64 22 81 (9 * 3 ^ 13) 13476709 10117792 h1 h2
  exact op114_n05d_digit_A_of_residue (22 * 3 ^ 4) 13 12 10117792 (by omega) hres (by decide)

-- LABEL: NEW (kernel decision: a death row of Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1), split with Nat.pow_mul / Nat.pow_mod)
theorem op114_n05d_row_twentyfive_zero : digit3 (op114_bx1_Z (25 * 3 ^ 0)) 4 = 2 := by
  have hres : 64 ^ (25 * 3 ^ 0) % (9 * 3 ^ 5) = 1819 := by decide
  exact op114_n05d_digit_A_of_residue (25 * 3 ^ 0) 5 4 1819 (by omega) hres (by decide)


/-! ## 4. The second tree at the charts `j = 0, 1`: the death rows of the sheet `4 · Z_(u · 3^j)`, kernel-decided
(N04D `op114_n04d_all_units` settles every chart `j ≥ 2`; `(u, j) = (1, 0)` is the paid exception `4 · Z_1 = 28`) -/

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_one_one : digit3 (4 * op114_bx1_Z (1 * 3 ^ 1)) 5 = 2 :=
  op114_n05d_digit_B_of_residue (1 * 3 ^ 1) 6 5 6265 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_two_zero : digit3 (4 * op114_bx1_Z (2 * 3 ^ 0)) 0 = 2 :=
  op114_n05d_digit_B_of_residue (2 * 3 ^ 0) 1 0 19 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_two_one : digit3 (4 * op114_bx1_Z (2 * 3 ^ 1)) 1 = 2 :=
  op114_n05d_digit_B_of_residue (2 * 3 ^ 1) 2 1 55 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_four_zero : digit3 (4 * op114_bx1_Z (4 * 3 ^ 0)) 8 = 2 :=
  op114_n05d_digit_B_of_residue (4 * 3 ^ 0) 9 8 125398 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_four_one : digit3 (4 * op114_bx1_Z (4 * 3 ^ 1)) 4 = 2 :=
  op114_n05d_digit_B_of_residue (4 * 3 ^ 1) 5 4 1000 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_five_zero : digit3 (4 * op114_bx1_Z (5 * 3 ^ 0)) 0 = 2 :=
  op114_n05d_digit_B_of_residue (5 * 3 ^ 0) 1 0 19 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_five_one : digit3 (4 * op114_bx1_Z (5 * 3 ^ 1)) 1 = 2 :=
  op114_n05d_digit_B_of_residue (5 * 3 ^ 1) 2 1 55 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_seven_zero : digit3 (4 * op114_bx1_Z (7 * 3 ^ 0)) 1 = 2 :=
  op114_n05d_digit_B_of_residue (7 * 3 ^ 0) 2 1 37 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_seven_one : digit3 (4 * op114_bx1_Z (7 * 3 ^ 1)) 2 = 2 :=
  op114_n05d_digit_B_of_residue (7 * 3 ^ 1) 3 2 109 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_eight_zero : digit3 (4 * op114_bx1_Z (8 * 3 ^ 0)) 0 = 2 :=
  op114_n05d_digit_B_of_residue (8 * 3 ^ 0) 1 0 19 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_eight_one : digit3 (4 * op114_bx1_Z (8 * 3 ^ 1)) 1 = 2 :=
  op114_n05d_digit_B_of_residue (8 * 3 ^ 1) 2 1 55 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_ten_zero : digit3 (4 * op114_bx1_Z (10 * 3 ^ 0)) 4 = 2 :=
  op114_n05d_digit_B_of_residue (10 * 3 ^ 0) 5 4 2089 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_ten_one : digit3 (4 * op114_bx1_Z (10 * 3 ^ 1)) 3 = 2 :=
  op114_n05d_digit_B_of_residue (10 * 3 ^ 1) 4 3 676 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_eleven_zero : digit3 (4 * op114_bx1_Z (11 * 3 ^ 0)) 0 = 2 :=
  op114_n05d_digit_B_of_residue (11 * 3 ^ 0) 1 0 19 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_eleven_one : digit3 (4 * op114_bx1_Z (11 * 3 ^ 1)) 1 = 2 :=
  op114_n05d_digit_B_of_residue (11 * 3 ^ 1) 2 1 55 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_thirteen_zero : digit3 (4 * op114_bx1_Z (13 * 3 ^ 0)) 7 = 2 :=
  op114_n05d_digit_B_of_residue (13 * 3 ^ 0) 8 7 26821 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_thirteen_one : digit3 (4 * op114_bx1_Z (13 * 3 ^ 1)) 3 = 2 :=
  op114_n05d_digit_B_of_residue (13 * 3 ^ 1) 4 3 514 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_fourteen_zero : digit3 (4 * op114_bx1_Z (14 * 3 ^ 0)) 0 = 2 :=
  op114_n05d_digit_B_of_residue (14 * 3 ^ 0) 1 0 19 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_fourteen_one : digit3 (4 * op114_bx1_Z (14 * 3 ^ 1)) 1 = 2 :=
  op114_n05d_digit_B_of_residue (14 * 3 ^ 1) 2 1 55 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_sixteen_zero : digit3 (4 * op114_bx1_Z (16 * 3 ^ 0)) 1 = 2 :=
  op114_n05d_digit_B_of_residue (16 * 3 ^ 0) 2 1 37 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_sixteen_one : digit3 (4 * op114_bx1_Z (16 * 3 ^ 1)) 2 = 2 :=
  op114_n05d_digit_B_of_residue (16 * 3 ^ 1) 3 2 109 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_seventeen_zero : digit3 (4 * op114_bx1_Z (17 * 3 ^ 0)) 0 = 2 :=
  op114_n05d_digit_B_of_residue (17 * 3 ^ 0) 1 0 19 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_seventeen_one : digit3 (4 * op114_bx1_Z (17 * 3 ^ 1)) 1 = 2 :=
  op114_n05d_digit_B_of_residue (17 * 3 ^ 1) 2 1 55 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_nineteen_zero : digit3 (4 * op114_bx1_Z (19 * 3 ^ 0)) 2 = 2 :=
  op114_n05d_digit_B_of_residue (19 * 3 ^ 0) 3 2 226 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_nineteen_one : digit3 (4 * op114_bx1_Z (19 * 3 ^ 1)) 4 = 2 :=
  op114_n05d_digit_B_of_residue (19 * 3 ^ 1) 5 4 919 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_twenty_zero : digit3 (4 * op114_bx1_Z (20 * 3 ^ 0)) 0 = 2 :=
  op114_n05d_digit_B_of_residue (20 * 3 ^ 0) 1 0 19 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_twenty_one : digit3 (4 * op114_bx1_Z (20 * 3 ^ 1)) 1 = 2 :=
  op114_n05d_digit_B_of_residue (20 * 3 ^ 1) 2 1 55 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_twentytwo_zero : digit3 (4 * op114_bx1_Z (22 * 3 ^ 0)) 2 = 2 :=
  op114_n05d_digit_B_of_residue (22 * 3 ^ 0) 3 2 172 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_twentytwo_one : digit3 (4 * op114_bx1_Z (22 * 3 ^ 1)) 5 = 2 :=
  op114_n05d_digit_B_of_residue (22 * 3 ^ 1) 6 5 4402 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_twentythree_zero : digit3 (4 * op114_bx1_Z (23 * 3 ^ 0)) 0 = 2 :=
  op114_n05d_digit_B_of_residue (23 * 3 ^ 0) 1 0 19 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_twentythree_one : digit3 (4 * op114_bx1_Z (23 * 3 ^ 1)) 1 = 2 :=
  op114_n05d_digit_B_of_residue (23 * 3 ^ 1) 2 1 55 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_twentyfive_zero : digit3 (4 * op114_bx1_Z (25 * 3 ^ 0)) 1 = 2 :=
  op114_n05d_digit_B_of_residue (25 * 3 ^ 0) 2 1 37 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_twentyfive_one : digit3 (4 * op114_bx1_Z (25 * 3 ^ 1)) 2 = 2 :=
  op114_n05d_digit_B_of_residue (25 * 3 ^ 1) 3 2 109 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_twentysix_zero : digit3 (4 * op114_bx1_Z (26 * 3 ^ 0)) 0 = 2 :=
  op114_n05d_digit_B_of_residue (26 * 3 ^ 0) 1 0 19 (by omega) (by decide) (by decide)

-- LABEL: NEW (kernel decision: a death row of the sheet 4 · Z_(u · 3^j) through the residue of 64 ^ (u · 3^j) modulo 9 · 3 ^ (r + 1))
theorem op114_n05d_B_row_twentysix_one : digit3 (4 * op114_bx1_Z (26 * 3 ^ 1)) 1 = 2 :=
  op114_n05d_digit_B_of_residue (26 * 3 ^ 1) 2 1 55 (by omega) (by decide) (by decide)


/-! ## 5. The chart theorems: every chart of every unit below 27 dies, in both trees -/

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_one (j : Nat) : hasTernaryTwo (op114_bx1_Z (1 * 3 ^ j)) = true := by
  exact op114_n01c_has_two_of_trit 1 j 1 (by omega) op114_n05d_trit_one

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_two (j : Nat) : hasTernaryTwo (op114_bx1_Z (2 * 3 ^ j)) = true := by
  exact op114_n01c_has_two_of_trit 2 j 0 (by omega) op114_n05d_trit_two

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_four (j : Nat) : hasTernaryTwo (op114_bx1_Z (4 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n01c_has_two_of_trit 4 j 3 (by omega) op114_n05d_trit_four
  · rcases op114_n05d_below_two j (by omega) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 8 op114_n05d_row_four_zero
    · exact hasTernaryTwo_of_digit _ 9 op114_n05d_row_four_one

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_five (j : Nat) : hasTernaryTwo (op114_bx1_Z (5 * 3 ^ j)) = true := by
  exact op114_n01c_has_two_of_trit 5 j 0 (by omega) op114_n05d_trit_five

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_seven (j : Nat) : hasTernaryTwo (op114_bx1_Z (7 * 3 ^ j)) = true := by
  by_cases hj : 13 ≤ j
  · exact op114_n01c_has_two_of_trit 7 j 14 (by omega) op114_n05d_trit_seven
  · rcases op114_n05d_below_thirteen j (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hasTernaryTwo_of_digit _ 2 op114_n05d_row_seven_zero
    · exact hasTernaryTwo_of_digit _ 8 op114_n05d_row_seven_one
    · exact hasTernaryTwo_of_digit _ 6 op114_n05d_row_seven_two
    · exact hasTernaryTwo_of_digit _ 19 op114_n05d_row_seven_three
    · exact hasTernaryTwo_of_digit _ 10 op114_n05d_row_seven_four
    · exact hasTernaryTwo_of_digit _ 12 op114_n05d_row_seven_five
    · exact hasTernaryTwo_of_digit _ 14 op114_n05d_row_seven_six
    · exact hasTernaryTwo_of_digit _ 16 op114_n05d_row_seven_seven
    · exact hasTernaryTwo_of_digit _ 18 op114_n05d_row_seven_eight
    · exact hasTernaryTwo_of_digit _ 20 op114_n05d_row_seven_nine
    · exact hasTernaryTwo_of_digit _ 25 op114_n05d_row_seven_ten
    · exact hasTernaryTwo_of_digit _ 25 op114_n05d_row_seven_eleven
    · exact hasTernaryTwo_of_digit _ 29 op114_n05d_row_seven_twelve

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_eight (j : Nat) : hasTernaryTwo (op114_bx1_Z (8 * 3 ^ j)) = true := by
  exact op114_n01c_has_two_of_trit 8 j 0 (by omega) op114_n05d_trit_eight

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_ten (j : Nat) : hasTernaryTwo (op114_bx1_Z (10 * 3 ^ j)) = true := by
  exact op114_n01c_has_two_of_trit 10 j 1 (by omega) op114_n05d_trit_ten

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_eleven (j : Nat) : hasTernaryTwo (op114_bx1_Z (11 * 3 ^ j)) = true := by
  exact op114_n01c_has_two_of_trit 11 j 0 (by omega) op114_n05d_trit_eleven

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_thirteen (j : Nat) : hasTernaryTwo (op114_bx1_Z (13 * 3 ^ j)) = true := by
  by_cases hj : 1 ≤ j
  · exact op114_n01c_has_two_of_trit 13 j 2 (by omega) op114_n05d_trit_thirteen
  · rcases (by omega : j = 0) with rfl
    exact hasTernaryTwo_of_digit _ 3 op114_n05d_row_thirteen_zero

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_fourteen (j : Nat) : hasTernaryTwo (op114_bx1_Z (14 * 3 ^ j)) = true := by
  exact op114_n01c_has_two_of_trit 14 j 0 (by omega) op114_n05d_trit_fourteen

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_sixteen (j : Nat) : hasTernaryTwo (op114_bx1_Z (16 * 3 ^ j)) = true := by
  by_cases hj : 3 ≤ j
  · exact op114_n01c_has_two_of_trit 16 j 4 (by omega) op114_n05d_trit_sixteen
  · rcases op114_n05d_below_three j (by omega) with rfl | rfl | rfl
    · exact hasTernaryTwo_of_digit _ 3 op114_n05d_row_sixteen_zero
    · exact hasTernaryTwo_of_digit _ 4 op114_n05d_row_sixteen_one
    · exact hasTernaryTwo_of_digit _ 12 op114_n05d_row_sixteen_two

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_seventeen (j : Nat) : hasTernaryTwo (op114_bx1_Z (17 * 3 ^ j)) = true := by
  exact op114_n01c_has_two_of_trit 17 j 0 (by omega) op114_n05d_trit_seventeen

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_nineteen (j : Nat) : hasTernaryTwo (op114_bx1_Z (19 * 3 ^ j)) = true := by
  exact op114_n01c_has_two_of_trit 19 j 1 (by omega) op114_n05d_trit_nineteen

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_twenty (j : Nat) : hasTernaryTwo (op114_bx1_Z (20 * 3 ^ j)) = true := by
  exact op114_n01c_has_two_of_trit 20 j 0 (by omega) op114_n05d_trit_twenty

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_twentytwo (j : Nat) : hasTernaryTwo (op114_bx1_Z (22 * 3 ^ j)) = true := by
  by_cases hj : 5 ≤ j
  · exact op114_n01c_has_two_of_trit 22 j 6 (by omega) op114_n05d_trit_twentytwo
  · rcases op114_n05d_below_five j (by omega) with rfl | rfl | rfl | rfl | rfl
    · exact hasTernaryTwo_of_digit _ 2 op114_n05d_row_twentytwo_zero
    · exact hasTernaryTwo_of_digit _ 5 op114_n05d_row_twentytwo_one
    · exact hasTernaryTwo_of_digit _ 6 op114_n05d_row_twentytwo_two
    · exact hasTernaryTwo_of_digit _ 8 op114_n05d_row_twentytwo_three
    · exact hasTernaryTwo_of_digit _ 12 op114_n05d_row_twentytwo_four

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_twentythree (j : Nat) : hasTernaryTwo (op114_bx1_Z (23 * 3 ^ j)) = true := by
  exact op114_n01c_has_two_of_trit 23 j 0 (by omega) op114_n05d_trit_twentythree

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_twentyfive (j : Nat) : hasTernaryTwo (op114_bx1_Z (25 * 3 ^ j)) = true := by
  by_cases hj : 1 ≤ j
  · exact op114_n01c_has_two_of_trit 25 j 2 (by omega) op114_n05d_trit_twentyfive
  · rcases (by omega : j = 0) with rfl
    exact hasTernaryTwo_of_digit _ 4 op114_n05d_row_twentyfive_zero

-- LABEL: NEW (op114_n01c_has_two_of_trit above the socket front + the death rows of the remaining charts)
theorem op114_n05d_chart_twentysix (j : Nat) : hasTernaryTwo (op114_bx1_Z (26 * 3 ^ j)) = true := by
  exact op114_n01c_has_two_of_trit 26 j 0 (by omega) op114_n05d_trit_twentysix

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_one (j : Nat) (hj : 1 ≤ j) : hasTernaryTwo (4 * op114_bx1_Z (1 * 3 ^ j)) = true := by
  by_cases h2 : 2 ≤ j
  · exact op114_n04d_all_units j h2 1 (by omega) (by omega)
  · rcases (by omega : j = 1) with rfl
    exact hasTernaryTwo_of_digit _ 5 op114_n05d_B_row_one_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_two (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (2 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 2 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 0 op114_n05d_B_row_two_zero
    · exact hasTernaryTwo_of_digit _ 1 op114_n05d_B_row_two_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_four (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (4 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 4 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 8 op114_n05d_B_row_four_zero
    · exact hasTernaryTwo_of_digit _ 4 op114_n05d_B_row_four_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_five (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (5 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 5 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 0 op114_n05d_B_row_five_zero
    · exact hasTernaryTwo_of_digit _ 1 op114_n05d_B_row_five_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_seven (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (7 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 7 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 1 op114_n05d_B_row_seven_zero
    · exact hasTernaryTwo_of_digit _ 2 op114_n05d_B_row_seven_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_eight (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (8 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 8 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 0 op114_n05d_B_row_eight_zero
    · exact hasTernaryTwo_of_digit _ 1 op114_n05d_B_row_eight_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_ten (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (10 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 10 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 4 op114_n05d_B_row_ten_zero
    · exact hasTernaryTwo_of_digit _ 3 op114_n05d_B_row_ten_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_eleven (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (11 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 11 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 0 op114_n05d_B_row_eleven_zero
    · exact hasTernaryTwo_of_digit _ 1 op114_n05d_B_row_eleven_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_thirteen (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (13 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 13 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 7 op114_n05d_B_row_thirteen_zero
    · exact hasTernaryTwo_of_digit _ 3 op114_n05d_B_row_thirteen_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_fourteen (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (14 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 14 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 0 op114_n05d_B_row_fourteen_zero
    · exact hasTernaryTwo_of_digit _ 1 op114_n05d_B_row_fourteen_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_sixteen (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (16 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 16 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 1 op114_n05d_B_row_sixteen_zero
    · exact hasTernaryTwo_of_digit _ 2 op114_n05d_B_row_sixteen_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_seventeen (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (17 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 17 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 0 op114_n05d_B_row_seventeen_zero
    · exact hasTernaryTwo_of_digit _ 1 op114_n05d_B_row_seventeen_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_nineteen (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (19 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 19 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 2 op114_n05d_B_row_nineteen_zero
    · exact hasTernaryTwo_of_digit _ 4 op114_n05d_B_row_nineteen_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_twenty (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (20 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 20 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 0 op114_n05d_B_row_twenty_zero
    · exact hasTernaryTwo_of_digit _ 1 op114_n05d_B_row_twenty_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_twentytwo (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (22 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 22 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 2 op114_n05d_B_row_twentytwo_zero
    · exact hasTernaryTwo_of_digit _ 5 op114_n05d_B_row_twentytwo_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_twentythree (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (23 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 23 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 0 op114_n05d_B_row_twentythree_zero
    · exact hasTernaryTwo_of_digit _ 1 op114_n05d_B_row_twentythree_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_twentyfive (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (25 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 25 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 1 op114_n05d_B_row_twentyfive_zero
    · exact hasTernaryTwo_of_digit _ 2 op114_n05d_B_row_twentyfive_one

-- LABEL: NEW (op114_n04d_all_units at j ≥ 2 + the death rows of the sheet at j = 0, 1)
theorem op114_n05d_chart_B_twentysix (j : Nat) : hasTernaryTwo (4 * op114_bx1_Z (26 * 3 ^ j)) = true := by
  by_cases hj : 2 ≤ j
  · exact op114_n04d_all_units j hj 26 (by omega) (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hasTernaryTwo_of_digit _ 0 op114_n05d_B_row_twentysix_zero
    · exact hasTernaryTwo_of_digit _ 1 op114_n05d_B_row_twentysix_one


/-- **THE UNIT THEOREM OF THE FIRST TREE, CHART FORM**: for every chart `j` and every unit `1 ≤ u < 27`,
`Z_(u · 3^j)` has a ternary digit 2. -/
-- LABEL: NEW (the 18 chart theorems of this section + op114_n05d_units_data)
theorem op114_n05d_chart_units (j : Nat) (u : Nat) (hu1 : 1 ≤ u) (hu : u < 27) (hu3 : u % 3 ≠ 0) :
    hasTernaryTwo (op114_bx1_Z (u * 3 ^ j)) = true := by
  rcases op114_n05d_units_data u hu hu1 hu3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact op114_n05d_chart_one j
  · exact op114_n05d_chart_two j
  · exact op114_n05d_chart_four j
  · exact op114_n05d_chart_five j
  · exact op114_n05d_chart_seven j
  · exact op114_n05d_chart_eight j
  · exact op114_n05d_chart_ten j
  · exact op114_n05d_chart_eleven j
  · exact op114_n05d_chart_thirteen j
  · exact op114_n05d_chart_fourteen j
  · exact op114_n05d_chart_sixteen j
  · exact op114_n05d_chart_seventeen j
  · exact op114_n05d_chart_nineteen j
  · exact op114_n05d_chart_twenty j
  · exact op114_n05d_chart_twentytwo j
  · exact op114_n05d_chart_twentythree j
  · exact op114_n05d_chart_twentyfive j
  · exact op114_n05d_chart_twentysix j

/-- **THE UNIT THEOREM OF THE SECOND TREE, CHART FORM**: for every chart `j` and every unit `1 ≤ u < 27`, the sheet
`4 · Z_(u · 3^j)` has a ternary digit 2, except the paid exception `(u, j) = (1, 0)`. -/
-- LABEL: NEW (the 18 chart theorems of the second tree + op114_n05d_units_data)
theorem op114_n05d_chart_B_units (j : Nat) (u : Nat) (hu1 : 1 ≤ u) (hu : u < 27) (hu3 : u % 3 ≠ 0)
    (hex : ¬ (u = 1 ∧ j = 0)) : hasTernaryTwo (4 * op114_bx1_Z (u * 3 ^ j)) = true := by
  rcases op114_n05d_units_data u hu hu1 hu3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · exact absurd ⟨rfl, hj0⟩ hex
    · exact op114_n05d_chart_B_one j hj1
  · exact op114_n05d_chart_B_two j
  · exact op114_n05d_chart_B_four j
  · exact op114_n05d_chart_B_five j
  · exact op114_n05d_chart_B_seven j
  · exact op114_n05d_chart_B_eight j
  · exact op114_n05d_chart_B_ten j
  · exact op114_n05d_chart_B_eleven j
  · exact op114_n05d_chart_B_thirteen j
  · exact op114_n05d_chart_B_fourteen j
  · exact op114_n05d_chart_B_sixteen j
  · exact op114_n05d_chart_B_seventeen j
  · exact op114_n05d_chart_B_nineteen j
  · exact op114_n05d_chart_B_twenty j
  · exact op114_n05d_chart_B_twentytwo j
  · exact op114_n05d_chart_B_twentythree j
  · exact op114_n05d_chart_B_twentyfive j
  · exact op114_n05d_chart_B_twentysix j

/-! ## 6. The unit-part theorems -/

/-- **THE UNIT-PART THEOREM, STATEMENT (A)**: every index `m ≥ 1` whose unit part `m / 3 ^ (v3 m)` is below 27 has a
ternary digit 2 in `Z_m`. -/
-- LABEL: NEW (op114_n01c_unit + op114_n05d_chart_units: the index form of the chart theorem)
theorem op114_n05d_A_unit_part (m : Nat) (hm : 1 ≤ m) (h : m / 3 ^ op114_a2_v3 m < 27) :
    hasTernaryTwo (op114_bx1_Z m) = true := by
  obtain ⟨hm', hu1, hu3⟩ := op114_n01c_unit m hm
  have hum : m / 3 ^ op114_a2_v3 m * 3 ^ op114_a2_v3 m = m := by
    rw [Nat.mul_comm]
    exact hm'
  rw [← hum]
  exact op114_n05d_chart_units (op114_a2_v3 m) (m / 3 ^ op114_a2_v3 m) hu1 h hu3

/-- **THE UNIT-PART THEOREM, STATEMENT (B)**: every index `m ≥ 2` whose unit part is below 27 has a ternary digit 2
in `4 · Z_m` (the hypothesis `2 ≤ m` excludes the exception `m = 1`, `4 · Z_1 = 28 = 1001_3`). -/
-- LABEL: NEW (op114_n01c_unit + op114_n05d_chart_B_units: the index form of the chart theorem of the second tree)
theorem op114_n05d_B_unit_part (m : Nat) (hm : 2 ≤ m) (h : m / 3 ^ op114_a2_v3 m < 27) :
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
  exact op114_n05d_chart_B_units (op114_a2_v3 m) (m / 3 ^ op114_a2_v3 m) hu1 h hu3 hex

/-- **THE TARGET INSTANCE `K ≡ 0 (mod 3)`**: `4 ^ (3m)` has a ternary digit 2 for every `m ≥ 1` with unit part
below 27. -/
-- LABEL: NEW (op114_n05d_A_unit_part + op114_bx1_has_two_zero_iff)
theorem op114_n05d_target_zero (m : Nat) (hm : 1 ≤ m) (h : m / 3 ^ op114_a2_v3 m < 27) :
    hasTernaryTwo (4 ^ (3 * m)) = true :=
  (op114_bx1_has_two_zero_iff m).2 (op114_n05d_A_unit_part m hm h)

/-- **THE TARGET INSTANCE `K ≡ 1 (mod 3)`**: `4 ^ (3m + 1)` has a ternary digit 2 for every `m ≥ 2` with unit part
below 27 (`m = 1` is `K = 4`, the exception `4 ^ 4 = 256 = 100111_3`). -/
-- LABEL: NEW (op114_n05d_B_unit_part + op114_bx1_has_two_one_iff)
theorem op114_n05d_target_one (m : Nat) (hm : 2 ≤ m) (h : m / 3 ^ op114_a2_v3 m < 27) :
    hasTernaryTwo (4 ^ (3 * m + 1)) = true :=
  (op114_bx1_has_two_one_iff m).2 (op114_n05d_B_unit_part m hm h)

/-- **THE TARGET INSTANCES TOGETHER**: for every `m ≥ 2` with unit part below 27, both `4 ^ (3m)` and `4 ^ (3m + 1)`
have a ternary digit 2. -/
-- LABEL: NEW (op114_n05d_target_zero + op114_n05d_target_one)
theorem op114_n05d_target (m : Nat) (hm : 2 ≤ m) (h : m / 3 ^ op114_a2_v3 m < 27) :
    hasTernaryTwo (4 ^ (3 * m)) = true ∧ hasTernaryTwo (4 ^ (3 * m + 1)) = true :=
  ⟨op114_n05d_target_zero m (by omega) h, op114_n05d_target_one m hm h⟩

/-- **THE TARGET ON THE INDEX SET IN `K`**: every `K ≡ 0 (mod 3)` with `K / 3 ≥ 1` and every `K ≡ 1 (mod 3)` with
`K / 3 ≥ 2` whose index `m = K / 3` has unit part `m / 3 ^ (v3 m)` below 27 satisfies `hasTernaryTwo (4 ^ K) = true`. -/
-- LABEL: NEW (op114_n05d_target_zero + op114_n05d_target_one through Nat.div_add_mod)
theorem op114_n05d_target_index (K : Nat) (hc : (K % 3 = 0 ∧ 1 ≤ K / 3) ∨ (K % 3 = 1 ∧ 2 ≤ K / 3))
    (h : (K / 3) / 3 ^ op114_a2_v3 (K / 3) < 27) : hasTernaryTwo (4 ^ K) = true := by
  have hdm : 3 * (K / 3) + K % 3 = K := Nat.div_add_mod K 3
  rcases hc with ⟨h0, h1⟩ | ⟨h1, h2⟩
  · rw [show K = 3 * (K / 3) from by omega]
    exact op114_n05d_target_zero (K / 3) h1 h
  · rw [show K = 3 * (K / 3) + 1 from by omega]
    exact op114_n05d_target_one (K / 3) h2 h

#print axioms op114_n05d_Z_mod
#print axioms op114_n05d_pow_mod_split
#print axioms op114_n05d_residue_two
#print axioms op114_n05d_residue_three
#print axioms op114_n05d_residue_four
#print axioms op114_n05d_digit_A_of_residue
#print axioms op114_n05d_digit_B_of_residue
#print axioms op114_n05d_trit_of_residue
#print axioms op114_n05d_units_data
#print axioms op114_n05d_below_thirteen
#print axioms op114_n05d_below_five
#print axioms op114_n05d_below_three
#print axioms op114_n05d_below_two
#print axioms op114_n05d_socket_front
#print axioms op114_n05d_socket_front_chart
#print axioms op114_n05d_B_socket_front
#print axioms op114_n05d_chart_units
#print axioms op114_n05d_chart_B_units
#print axioms op114_n05d_A_unit_part
#print axioms op114_n05d_B_unit_part
#print axioms op114_n05d_target_zero
#print axioms op114_n05d_target_one
#print axioms op114_n05d_target
#print axioms op114_n05d_target_index
#print axioms op114_n05d_trit_one
#print axioms op114_n05d_trit_two
#print axioms op114_n05d_trit_four
#print axioms op114_n05d_trit_five
#print axioms op114_n05d_trit_seven
#print axioms op114_n05d_trit_eight
#print axioms op114_n05d_trit_ten
#print axioms op114_n05d_trit_eleven
#print axioms op114_n05d_trit_thirteen
#print axioms op114_n05d_trit_fourteen
#print axioms op114_n05d_trit_sixteen
#print axioms op114_n05d_trit_seventeen
#print axioms op114_n05d_trit_nineteen
#print axioms op114_n05d_trit_twenty
#print axioms op114_n05d_trit_twentytwo
#print axioms op114_n05d_trit_twentythree
#print axioms op114_n05d_trit_twentyfive
#print axioms op114_n05d_trit_twentysix
#print axioms op114_n05d_B_trit_one
#print axioms op114_n05d_B_trit_two
#print axioms op114_n05d_B_trit_four
#print axioms op114_n05d_B_trit_five
#print axioms op114_n05d_B_trit_seven
#print axioms op114_n05d_B_trit_eight
#print axioms op114_n05d_B_trit_ten
#print axioms op114_n05d_B_trit_eleven
#print axioms op114_n05d_B_trit_thirteen
#print axioms op114_n05d_B_trit_fourteen
#print axioms op114_n05d_B_trit_sixteen
#print axioms op114_n05d_B_trit_seventeen
#print axioms op114_n05d_B_trit_nineteen
#print axioms op114_n05d_B_trit_twenty
#print axioms op114_n05d_B_trit_twentytwo
#print axioms op114_n05d_B_trit_twentythree
#print axioms op114_n05d_B_trit_twentyfive
#print axioms op114_n05d_B_trit_twentysix
#print axioms op114_n05d_row_four_zero
#print axioms op114_n05d_row_four_one
#print axioms op114_n05d_row_seven_zero
#print axioms op114_n05d_row_seven_one
#print axioms op114_n05d_row_seven_two
#print axioms op114_n05d_row_seven_three
#print axioms op114_n05d_row_seven_four
#print axioms op114_n05d_row_seven_five
#print axioms op114_n05d_row_seven_six
#print axioms op114_n05d_row_seven_seven
#print axioms op114_n05d_row_seven_eight
#print axioms op114_n05d_row_seven_nine
#print axioms op114_n05d_row_seven_ten
#print axioms op114_n05d_row_seven_eleven
#print axioms op114_n05d_row_seven_twelve
#print axioms op114_n05d_row_thirteen_zero
#print axioms op114_n05d_row_sixteen_zero
#print axioms op114_n05d_row_sixteen_one
#print axioms op114_n05d_row_sixteen_two
#print axioms op114_n05d_row_twentytwo_zero
#print axioms op114_n05d_row_twentytwo_one
#print axioms op114_n05d_row_twentytwo_two
#print axioms op114_n05d_row_twentytwo_three
#print axioms op114_n05d_row_twentytwo_four
#print axioms op114_n05d_row_twentyfive_zero
#print axioms op114_n05d_B_row_one_one
#print axioms op114_n05d_B_row_two_zero
#print axioms op114_n05d_B_row_two_one
#print axioms op114_n05d_B_row_four_zero
#print axioms op114_n05d_B_row_four_one
#print axioms op114_n05d_B_row_five_zero
#print axioms op114_n05d_B_row_five_one
#print axioms op114_n05d_B_row_seven_zero
#print axioms op114_n05d_B_row_seven_one
#print axioms op114_n05d_B_row_eight_zero
#print axioms op114_n05d_B_row_eight_one
#print axioms op114_n05d_B_row_ten_zero
#print axioms op114_n05d_B_row_ten_one
#print axioms op114_n05d_B_row_eleven_zero
#print axioms op114_n05d_B_row_eleven_one
#print axioms op114_n05d_B_row_thirteen_zero
#print axioms op114_n05d_B_row_thirteen_one
#print axioms op114_n05d_B_row_fourteen_zero
#print axioms op114_n05d_B_row_fourteen_one
#print axioms op114_n05d_B_row_sixteen_zero
#print axioms op114_n05d_B_row_sixteen_one
#print axioms op114_n05d_B_row_seventeen_zero
#print axioms op114_n05d_B_row_seventeen_one
#print axioms op114_n05d_B_row_nineteen_zero
#print axioms op114_n05d_B_row_nineteen_one
#print axioms op114_n05d_B_row_twenty_zero
#print axioms op114_n05d_B_row_twenty_one
#print axioms op114_n05d_B_row_twentytwo_zero
#print axioms op114_n05d_B_row_twentytwo_one
#print axioms op114_n05d_B_row_twentythree_zero
#print axioms op114_n05d_B_row_twentythree_one
#print axioms op114_n05d_B_row_twentyfive_zero
#print axioms op114_n05d_B_row_twentyfive_one
#print axioms op114_n05d_B_row_twentysix_zero
#print axioms op114_n05d_B_row_twentysix_one
#print axioms op114_n05d_chart_one
#print axioms op114_n05d_chart_two
#print axioms op114_n05d_chart_four
#print axioms op114_n05d_chart_five
#print axioms op114_n05d_chart_seven
#print axioms op114_n05d_chart_eight
#print axioms op114_n05d_chart_ten
#print axioms op114_n05d_chart_eleven
#print axioms op114_n05d_chart_thirteen
#print axioms op114_n05d_chart_fourteen
#print axioms op114_n05d_chart_sixteen
#print axioms op114_n05d_chart_seventeen
#print axioms op114_n05d_chart_nineteen
#print axioms op114_n05d_chart_twenty
#print axioms op114_n05d_chart_twentytwo
#print axioms op114_n05d_chart_twentythree
#print axioms op114_n05d_chart_twentyfive
#print axioms op114_n05d_chart_twentysix
#print axioms op114_n05d_chart_B_one
#print axioms op114_n05d_chart_B_two
#print axioms op114_n05d_chart_B_four
#print axioms op114_n05d_chart_B_five
#print axioms op114_n05d_chart_B_seven
#print axioms op114_n05d_chart_B_eight
#print axioms op114_n05d_chart_B_ten
#print axioms op114_n05d_chart_B_eleven
#print axioms op114_n05d_chart_B_thirteen
#print axioms op114_n05d_chart_B_fourteen
#print axioms op114_n05d_chart_B_sixteen
#print axioms op114_n05d_chart_B_seventeen
#print axioms op114_n05d_chart_B_nineteen
#print axioms op114_n05d_chart_B_twenty
#print axioms op114_n05d_chart_B_twentytwo
#print axioms op114_n05d_chart_B_twentythree
#print axioms op114_n05d_chart_B_twentyfive
#print axioms op114_n05d_chart_B_twentysix
