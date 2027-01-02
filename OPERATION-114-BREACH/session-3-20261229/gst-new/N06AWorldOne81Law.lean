/-
N06AWorldOne81Law.lean — seat N06A (round 6), OPERATION 114.
THEME: WORLD ONE BELOW 81 — every chart `(1, k)`, `k ≥ 1`, has an exit for every origin `1 ≤ m < 81` (no complete-bad
orbit, a Navigation witness for the parent world), and the world-one survivor tables by order.

Repository mathematics only.  Objects: the monolith `ErdosTernary2.lean` (`c` L255, `lte_identity` L371, `gstCarry`
L4766, `gstDigit` L4769, `gstNavigationConstant` L5102, `GSTNavigationWitness` L5108, `gstAffineMulCarry` L6777,
`gstOmega` L6870, `gst_omega_parent_projection` L6925, `gst_omega_gate_polynomial_zero_iff` L6943,
`gst_omega_gate_zero_closes_parent` L6973, `GSTOmegaZeroSet` L7009, `gst_omega_noInfiniteBadTrace_iff_zeroSet_nonempty`
L7040, `GSTOmegaInfiniteBadTrace` L7035, `GSTOmegaBadPrefix` L7161), R6 (`op114_r6_badPrefix_iff`), N02A
(`op114_n02a_chart_one_four`, `op114_n02a_survivors_one_four`), N03C (`op114_n03c_chartNumber`, `op114_n03c_cellB`,
`op114_n03c_gate_iff_cellB`, `op114_n03c_table_one_four`, `op114_n03c_table_one_four_orders`,
`op114_n03c_F_one_four`, `op114_n03c_not_bad_one_four`), N03D (`op114_n03d_gf`, `op114_n03d_odometer_free`,
`op114_n03d_tree_twist`, `op114_n03d_exit_closes`, `op114_n03d_aux_gf_congr`), N04C (`op114_n04c_cmod`,
`op114_n04c_cmod_eq`, `op114_n04c_chartNumberF`, `op114_n04c_cellB_chartNumberF`, `op114_n04c_exitRow`) and N05A
(`op114_n05a_echo_cell`).  Mathlib is used inside proofs only (`omega`, `ring`, `decide` on closed numerals,
`Nat.ModEq`, `List` / `Bool` lemmas).

VOCABULARY.  A chart `(s, k, m)` has the parent world `Q s (1 + 3^k m)` and the child world `Q (s+k) m`, where
`Q t n = gstNavigationConstant t n`; the Ω∞ parent cell at index `j` is (`parentDigit`, `parentCarry`) of
`gstOmega s k m j`, and a Happy Gate at index `j` is a zero of `GSTOmegaGatePolynomial (gstOmega s k m j)` (parent
digit two with parent carry zero or three).  The FIRST EXIT INDEX of an origin is the least index of a Happy Gate; an
origin SURVIVES the depth `J` when its orbit is bad at all indices `< J` (`GSTOmegaBadPrefix s k m J`).  In world one
`c 1 = 7`, so the charts `(1, k)` are NON-UNIFORM for `k = 1, 2, 3` (seeds 1, 3, 1; seed tails 2, 0, 0) and UNIFORM
for `k ≥ 4` (seed zero, seed tail zero).  On a uniform chart `(1, k)` the parent cell at index `j < k + 2` is the plain
cell of `m · c j · 64` at row `j` (N05A's echo cell), and by N03D's twist the orbit is bad at the indices `≤ t`
(`t ≤ 1 + k`) exactly when the twisted class `64 m` is gate-free on the odometer tree at scale `t`
(`op114_n03d_odometer_free (64 m) t`).  The LEAVING SCALE of the class `64 m` is the least scale at which it is not
gate-free; it is the first exit index of `m` on every uniform chart whose first block reaches it.

DUPLICATE CHECK (dupcheck.sh on the newest branch `f859563e`; nearest statements, none restated):
  * `GSTOmegaInfiniteBadTrace 1`      → N8 `op114_n8_s1_origin_one_not_bad` (origin one only), N03C
                                       `op114_n03c_not_bad_one_four` (chart `(1,4)`, origins `< 81`), N04C
                                       `op114_n04c_world_one_exit` (every chart `(1, k)`, origins `< 27`), MX2
                                       `mx2_one_omega_bad` (origin zero).  The final theorem decides every origin
                                       `1 ≤ m < 81` of EVERY chart `(1, k)`: new (N04C's header names `m ≥ 27` as
                                       remaining).
  * `odometer_free|leave|leaving`     → N03D `op114_n03d_exit_below_leaving` / `_exit_closes` / `_row_shift`,
                                       N04C `op114_n04c_leave_table` / `_leave_thirteen` (classes `64 m`,
                                       `m < 27`, scale 13).  New here: the leaving table of the eighty classes
                                       `64 m`, `m < 81`, at scale 17 (§2), the flag `op114_n06a_freeB` that reads
                                       N03D's odometer tree through N04C's modular tower value, and the sharpness of
                                       the cut 16 (`GSTOmegaBadPrefix 1 15 52 17`).
  * `echo_cell|uniform.*cell`         → N05A `op114_n05a_echo_cell` (the cell of `m c j (1 + 3^(s+1) c s)` at one index
                                       of one chart), N03D `op114_n03d_orbit_cell`.  Used, not restated; new here: the
                                       TRANSFER lemma (the gate at an index inside the first block is a property of the
                                       index and the origin alone, the same on every uniform cut) and the first-exit
                                       law through the leaving scale (§1).
  * `BadPrefix 1 4|one_four`          → N4 `op114_n4_two_block_4`, N02A `op114_n02a_chart_one_four` (depth 4: thirty
                                       classes mod 81), N03C `op114_n03c_table_one_four_orders` / `_table_one_four`
                                       (cell-flag tables at the indices `< 6, 12, 18, 24`).  New here: the survivor
                                       tables of the chart `(1,4)` at the depths `J = 8, 10, 14, 16, 20, 22` (no table of
                                       the branch covers them) and the repository-vocabulary form
                                       `GSTOmegaBadPrefix 1 4 r J ↔ r ∈ L` at every even depth `6..24` (§5).
  * `3 \* m|3 \* m'`                  → nothing on the branch relates the charts `(s, k, 3 m)` and `(s, k+1, m)`.
                                       The ORIGIN SHIFT law of §3 (the two charts share the parent world; a gate of
                                       the one at index `j` is a gate of the other at index `j + 1`): new.
  * `op114_n06a`                      → nothing on the branch (the prefix is free).
  Why every theorem below is new: the exit of world one below 81 is the union of facts no file of the branch states —
  the leaving table at scale 17 for eighty classes, the transfer across the uniform cuts, the origin shift, fourteen
  kernel-decided exit tables of the unit origins (the non-uniform cuts and the uniform cuts `5..15`), the survivor tables
  at the even depths of the chart `(1,4)` — and the final theorem combines them.

CALCULATION (`scripts/swarm/calc/N06AWorldOne81Law.py`, `python3 -I`, ALL CHECKS PASSED on 2027-01-02; modular
arithmetic `Z m mod 3^L = (64^m mod (9 · 3^L) − 1) / 9`, `Q t n mod 3^L = Z (3^(t−1) n) mod 3^(L+t−1) / 3^(t−1)`, cells
read from residues):
  * chart facts re-verified: `c t = Q t 1 mod 3^L` (`t ≤ 23`), `4^(3^1) = 64 = 1 + 3^2 c 1`, N03D's twist on the charts
    `(1, k)`, `4 ≤ k ≤ 20`, `t ≤ k + 1`, `m < 81` (19278 instances), the Ω gate at index `j` is the gate of the parent
    world at row `k + j` (3240 cells), and the chart number of order `n` of N03C carries every cell at rows `< n` of the
    81 origins for `k = 1..20` (38151 cells).
  * THE LEAVING SCALES `t(64 m)` of the classes `1 ≤ m < 81` (scale 17 is the maximum):
      1:2 2:0 3:3 4:2 5:0 6:1 7:7 8:0 9:4 10:5 11:0 12:3 13:13 14:0 15:1 16:5 17:0 18:2 19:4 20:0 21:8 22:8 23:0 24:1
      25:9 26:0 27:5 28:2 29:0 30:6 31:2 32:0 33:1 34:4 35:0 36:4 37:6 38:0 39:14 40:3 41:0 42:1 43:12 44:0 45:2 46:10
      47:0 48:6 49:7 50:0 51:1 52:17 53:0 54:3 55:2 56:0 57:5 58:2 59:0 60:1 61:4 62:0 63:9 64:12 65:0 66:9 67:5 68:0 69:1
      70:3 71:0 72:2 73:8 74:0 75:10 76:4 77:0 78:1 79:3 80:0.
    The smallest uniform cut from which the twist alone closes all 80 origins is `K = 16` (`t ≤ 1 + k` for every
    class); the class `64 · 52` is gate-free through scale 16.  The numbers of origins still gate-free at scale `t`
    (`t = 0..17`): 53, 44, 35, 29, 23, 18, 15, 13, 10, 7, 5, 5, 3, 2, 1, 1, 1, 0.
  * THE FIRST EXIT INDEX of the origin `m` (`m = 1..80`, in this order) in the chart `(1, k)`:
      k= 1: 7 2 3 17 2 1 1 8 4 10 17 3 7 3 1 1 7 25 2 26 6 4 7 1 1 9 5 3 2 21 8 2 1 1 5 4 14 6 10 12 4 1 1 3 3 2 6 19 4 8 1 1 3 3 4 2 11 3 2 1 1 19 7 17 5 7 3 6 1 1 5 8 2 27 5 6 7 1 1 4
      k= 2: 2 0 3 2 0 24 5 0 4 20 0 3 9 0 2 18 0 2 10 0 6 6 0 7 4 0 5 2 0 16 2 0 5 14 0 4 6 0 31 3 0 2 12 0 2 5 0 10 5 0 4 23 0 3 2 0 5 2 0 9 9 0 8 10 0 9 4 0 2 3 0 2 4 0 7 6 0 4 3 0
      k= 3: 2 23 3 2 1 1 5 6 4 15 4 3 30 1 1 9 3 2 4 8 7 8 1 1 6 3 5 2 9 6 2 1 1 4 5 4 7 13 18 3 1 1 8 11 2 15 8 6 6 1 1 5 4 3 2 3 5 2 1 1 4 6 20 16 3 15 8 1 1 3 14 2 6 7 16 4 1 1 3 6
      k= 4: 2 0 3 2 0 1 6 0 4 5 0 3 17 0 1 5 0 2 4 0 19 14 0 1 15 0 5 2 0 6 2 0 1 4 0 4 8 0 10 3 0 1 7 0 2 11 0 6 10 0 1 8 0 3 2 0 5 2 0 1 4 0 9 9 0 18 5 0 1 3 0 2 9 0 8 4 0 1 3 0
      k= 5: 2 0 3 2 0 1 18 0 4 5 0 3 9 0 1 5 0 2 4 0 8 17 0 1 7 0 5 2 0 6 2 0 1 4 0 4 6 0 19 3 0 1 25 0 2 7 0 6 20 0 1 8 0 3 2 0 5 2 0 1 4 0 9 10 0 12 5 0 1 3 0 2 8 0 37 4 0 1 3 0
      k= 6: 2 0 3 2 0 1 7 0 4 5 0 3 18 0 1 5 0 2 4 0 8 11 0 1 36 0 5 2 0 6 2 0 1 4 0 4 6 0 14 3 0 1 12 0 2 12 0 6 7 0 1 8 0 3 2 0 5 2 0 1 4 0 9 8 0 9 5 0 1 3 0 2 13 0 21 4 0 1 3 0
      k= 7: 2 0 3 2 0 1 7 0 4 5 0 3 13 0 1 5 0 2 4 0 8 8 0 1 20 0 5 2 0 6 2 0 1 4 0 4 6 0 13 3 0 1 13 0 2 11 0 6 7 0 1 19 0 3 2 0 5 2 0 1 4 0 9 10 0 9 5 0 1 3 0 2 8 0 10 4 0 1 3 0
      k= 8: 2 0 3 2 0 1 7 0 4 5 0 3 12 0 1 5 0 2 4 0 8 8 0 1 9 0 5 2 0 6 2 0 1 4 0 4 6 0 17 3 0 1 11 0 2 14 0 6 7 0 1 11 0 3 2 0 5 2 0 1 4 0 9 18 0 9 5 0 1 3 0 2 8 0 10 4 0 1 3 0
      k= 9: 2 0 3 2 0 1 7 0 4 5 0 3 16 0 1 5 0 2 4 0 8 8 0 1 9 0 5 2 0 6 2 0 1 4 0 4 6 0 13 3 0 1 11 0 2 10 0 6 7 0 1 16 0 3 2 0 5 2 0 1 4 0 9 12 0 9 5 0 1 3 0 2 8 0 10 4 0 1 3 0
      k=10: 2 0 3 2 0 1 7 0 4 5 0 3 12 0 1 5 0 2 4 0 8 8 0 1 9 0 5 2 0 6 2 0 1 4 0 4 6 0 16 3 0 1 14 0 2 10 0 6 7 0 1 12 0 3 2 0 5 2 0 1 4 0 9 22 0 9 5 0 1 3 0 2 8 0 10 4 0 1 3 0
      k=11: 2 0 3 2 0 1 7 0 4 5 0 3 15 0 1 5 0 2 4 0 8 8 0 1 9 0 5 2 0 6 2 0 1 4 0 4 6 0 14 3 0 1 12 0 2 10 0 6 7 0 1 24 0 3 2 0 5 2 0 1 4 0 9 12 0 9 5 0 1 3 0 2 8 0 10 4 0 1 3 0
      k=12: 2 0 3 2 0 1 7 0 4 5 0 3 13 0 1 5 0 2 4 0 8 8 0 1 9 0 5 2 0 6 2 0 1 4 0 4 6 0 14 3 0 1 12 0 2 10 0 6 7 0 1 14 0 3 2 0 5 2 0 1 4 0 9 12 0 9 5 0 1 3 0 2 8 0 10 4 0 1 3 0
      k=13: 2 0 3 2 0 1 7 0 4 5 0 3 13 0 1 5 0 2 4 0 8 8 0 1 9 0 5 2 0 6 2 0 1 4 0 4 6 0 14 3 0 1 12 0 2 10 0 6 7 0 1 24 0 3 2 0 5 2 0 1 4 0 9 12 0 9 5 0 1 3 0 2 8 0 10 4 0 1 3 0
      k=14: 2 0 3 2 0 1 7 0 4 5 0 3 13 0 1 5 0 2 4 0 8 8 0 1 9 0 5 2 0 6 2 0 1 4 0 4 6 0 14 3 0 1 12 0 2 10 0 6 7 0 1 22 0 3 2 0 5 2 0 1 4 0 9 12 0 9 5 0 1 3 0 2 8 0 10 4 0 1 3 0
      k=15: 2 0 3 2 0 1 7 0 4 5 0 3 13 0 1 5 0 2 4 0 8 8 0 1 9 0 5 2 0 6 2 0 1 4 0 4 6 0 14 3 0 1 12 0 2 10 0 6 7 0 1 26 0 3 2 0 5 2 0 1 4 0 9 12 0 9 5 0 1 3 0 2 8 0 10 4 0 1 3 0
      k ≥ 16: the leaving scale `t(64 m)` of the origin (the row of §2), maximal 17 at `m = 52`.
    Maximal first-exit index over the origins `1 ≤ m < 81` for `k = 1..15`: 27, 31, 30, 19, 37, 36, 20, 18, 16, 22, 24,
    14, 24, 22, 26 (then 17 for every `k ≥ 16`); the LARGEST first-exit index over all origins and all charts is 37
    (chart `(1,5)`, origin 75 = 3 · 25: the origin 25 of the chart `(1,6)` exits at 36).  On a uniform chart the first
    exit index equals the leaving scale whenever `t(64 m) ≤ k + 1` and is at least `k + 2` otherwise (1279 instances).
  * THE ORIGIN SHIFT: `1 + 3^k (3 m) = 1 + 3^(k+1) m`; the gate at index `j + 1` of the chart `(1, k, 3 m)` is the gate
    at index `j` of the chart `(1, k+1, m)` (`k ≤ 19`, `m < 27`, `j < 6`).  Every origin `m < 81` is `3^a u` with a unit
    `u < 81`; its exit index in `(1, k)` is at most the exit index of `u` in `(1, k + a)` plus `a` (1244 instances).
    The unit origins (`m % 3 ≠ 0`, fifty-four of them) need the orders `n =` 28, 24, 31, 26, 37, 21, 19, 17, 23, 25, 15,
    25, 23, 27 on the charts `k =` 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 (the chart `(1,4)` is N03C's table).
  * THE ODOMETER TABLE (the origins `m < 81` whose class `64 m` is gate-free at scale `t`):
      t=0 (54): 0 1 3 4 6 7 9 10 12 13 15 16 18 19 21 22 24 25 27 28 30 31 33 34 36 37 39 40 42 43 45 46 48 49 51 52 54 55 57 58 60 61 63 64 66 67 69 70 72 73 75 76 78 79
      t=1 (45): 0 1 3 4 7 9 10 12 13 16 18 19 21 22 25 27 28 30 31 34 36 37 39 40 43 45 46 48 49 52 54 55 57 58 61 63 64 66 67 70 72 73 75 76 79
      t=2 (36): 0 3 7 9 10 12 13 16 19 21 22 25 27 30 34 36 37 39 40 43 46 48 49 52 54 57 61 63 64 66 67 70 73 75 76 79
      t=3 (30): 0 7 9 10 13 16 19 21 22 25 27 30 34 36 37 39 43 46 48 49 52 57 61 63 64 66 67 73 75 76
      t=4 (24): 0 7 10 13 16 21 22 25 27 30 37 39 43 46 48 49 52 57 63 64 66 67 73 75
      t=5 (19): 0 7 13 21 22 25 30 37 39 43 46 48 49 52 63 64 66 73 75   (= N03C's order-1 survivors of the chart (1,4))
      t=6 (16): 0 7 13 21 22 25 39 43 46 49 52 63 64 66 73 75
      t=7 (14): 0 13 21 22 25 39 43 46 52 63 64 66 73 75
      t=8 (11): 0 13 25 39 43 46 52 63 64 66 75
      t=9 (8): 0 13 39 43 46 52 64 75
      t=10, 11 (6): 0 13 39 43 52 64
      t=12 (4): 0 13 39 52
      t=13 (3): 0 39 52
      t=14, 15, 16 (2): 0 52
      t=17 (1): 0.
  * WORLD-ONE SURVIVOR TABLES BY ORDER (chart `(1,4)`, the origins `r < 81` with no exit below index `J`):
      J=4  (30): 0 7 9 10 13 16 19 21 22 25 27 30 34 36 37 39 43 46 48 49 52 57 61 63 64 66 67 73 75 76   (N02A)
      J=6  (19): 0 7 13 21 22 25 30 37 39 43 46 48 49 52 63 64 66 73 75                                 (N03C order 1)
      J=8  (15): 0 13 21 22 25 37 39 46 49 52 63 64 66 73 75
      J=10 (9):  0 13 21 22 25 39 46 49 66
      J=12 (6):  0 13 21 22 25 66                                                        (N03C order 2)
      J=14 (6):  0 13 21 22 25 66
      J=16 (4):  0 13 21 66
      J=18 (3):  0 21 66                                                                (N03C order 3)
      J=20, 22, 24 (1): 0                                                               (N03C order 4: `0` only)
    The survivor table at `J` is the set of origins whose first exit index is at least `J` (2106 instances); the survivor
    sets at depth `J ≤ k + 2` are the same on every uniform chart `(1, k)` (62 tables).

THE TARGET IS NOT PROVED HERE.  Residual termination (`GSTResidualOmegaTermination` L7058) and the target remain
unproved inputs; the gate socket of N03D / N03A stays an unproved input.  What remains unproved by this file:
(i) the exit of the charts `(1, k)` for the origins `m ≥ 81` (the leaving scales of the classes `64 m` beyond 81 are not
decided; the twist would need a leaving table at their maximum) and of EVERY chart of the worlds `s ≥ 2` beyond the seats
N05B / N05C (the direct tables of this file are world-one tables); (ii) the exits beyond the first block of the uniform
charts for a general cut — here they are kernel-decided for the cuts `5 ≤ k ≤ 15` only, and the cut `k = 4` is N03C's
table; (iii) a closed formula for the first exit index of an origin on a uniform chart whose first block the origin
survives (the table above is data); (iv) the survivor tables at odd depths and at depths beyond 24 (the origin `0` of the
chart `(1,4)`, which has no chart, survives every depth).
-/
-- LABELS: every theorem is preceded by a `-- LABEL: NEW` line; the auxiliary lemmas carry `aux` in their name.
-- No sorry / admit / axiom / native_decide / set_option.  `decide` only on closed numerals; the largest power of three
-- the kernel evaluates in a table is `3 ^ 37` (N04C's modular chart numbers at the rows `< 37`), the largest tower
-- value `c 5` (through N03C's chart number of the chart `(1,4)`).
import N04CSeededTreeLaw
import N05ARobustExitLaw

/-! ## §0 Bridges: the odometer flag, the prefix, the exit tables and the survivor tables of 81 origins -/

/-- THE ODOMETER FLAG of the class `r` at scale `t`: no gate cell (digit two with plain carry zero or three) at the rows
`0 .. t` of `r · (c t % 3^(t+1))` — N03D's odometer tree read through N04C's modular tower value.  LABEL: NEW
(definition). -/
-- LABEL: NEW (definition)
def op114_n06a_freeB (r t : Nat) : Bool :=
  (List.range (t + 1)).all (fun j => !op114_n03c_cellB 0 (r * op114_n04c_cmod t (t + 1)) j)

/-- THE ODOMETER FLAG DECIDES N03D'S ODOMETER TREE: the class `r` is gate-free on the odometer tree at scale `t`
exactly when the rows `0 .. t` of its residue odometer carry no gate cell.  LABEL: NEW (`op114_n04c_cmod_eq` ×
`op114_n03d_aux_gf_congr`). -/
-- LABEL: NEW
theorem op114_n06a_freeB_iff (r t : Nat) : op114_n06a_freeB r t = true ↔ op114_n03d_odometer_free r t := by
  have hcarry : ∀ Y j : Nat, gstAffineMulCarry 4 0 Y j = gstCarry Y j := by
    intro Y j
    show (0 + 4 * (Y % 3 ^ j)) / 3 ^ j = (4 * (Y % 3 ^ j)) / 3 ^ j
    rw [Nat.zero_add]
  have hcell : ∀ Y j : Nat, op114_n03c_cellB 0 Y j = false ↔
      ¬ (gstDigit Y j = 2 ∧ (gstCarry Y j = 0 ∨ gstCarry Y j = 3)) := by
    intro Y j
    unfold op114_n03c_cellB
    rw [decide_eq_false_iff_not, hcarry Y j]
  have hflag : op114_n06a_freeB r t = true ↔ op114_n03d_gf (r * op114_n04c_cmod t (t + 1)) (t + 1) := by
    unfold op114_n06a_freeB op114_n03d_gf
    rw [List.all_eq_true]
    constructor
    · intro h j hj hgate
      have hb : (!op114_n03c_cellB 0 (r * op114_n04c_cmod t (t + 1)) j) = true := h j (List.mem_range.2 hj)
      have hf : op114_n03c_cellB 0 (r * op114_n04c_cmod t (t + 1)) j = false := by
        cases hc : op114_n03c_cellB 0 (r * op114_n04c_cmod t (t + 1)) j with
        | false => rfl
        | true => rw [hc] at hb; exact absurd hb (by decide)
      exact (hcell _ j).1 hf hgate
    · intro h j hj
      have hf : op114_n03c_cellB 0 (r * op114_n04c_cmod t (t + 1)) j = false :=
        (hcell _ j).2 (h j (List.mem_range.1 hj))
      show (!op114_n03c_cellB 0 (r * op114_n04c_cmod t (t + 1)) j) = true
      simp only [hf, Bool.not_false]
  rw [hflag]
  unfold op114_n03d_odometer_free
  apply op114_n03d_aux_gf_congr
  rw [op114_n04c_cmod_eq]
  exact Nat.ModEq.mul_left r (Nat.mod_mod (c t) (3 ^ (t + 1)))

/-- A bad prefix is a prefix: bad at the indices `< L'` implies bad at the indices `< L ≤ L'`.  LABEL: NEW (auxiliary;
L7161). -/
-- LABEL: NEW (auxiliary)
theorem op114_n06a_aux_prefix_mono (s k m L L' : Nat) (h : L ≤ L') (hbad : GSTOmegaBadPrefix s k m L') :
    GSTOmegaBadPrefix s k m L := fun j hj => hbad j (Nat.lt_of_lt_of_le hj h)

/-- THE EXIT TABLE BRIDGE (81 origins, the unit origins): if for every `m < 81` either `m` is divisible by three or
N04C's exit row of the modular chart number of order `n` of the chart `(1, k)` finds a gate cell, then every unit origin
`1 ≤ m < 81` has no complete-bad orbit and a Navigation witness.  LABEL: NEW (N04C `op114_n04c_aux_exit_of_table`
on the 81 origins with the unit restriction). -/
-- LABEL: NEW (auxiliary)
theorem op114_n06a_aux_exit_of_table (k n : Nat)
    (hall : (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow k m n) = true)
    (m : Nat) (hm3 : m % 3 ≠ 0) (hm : m < 81) :
    ¬ GSTOmegaInfiniteBadTrace 1 k m ∧ GSTNavigationWitness (gstNavigationConstant 1 (1 + 3 ^ k * m)) := by
  have hall' := (List.all_eq_true).1 hall m (List.mem_range.2 hm)
  have hf : decide (m % 3 = 0) = false := decide_eq_false_iff_not.2 hm3
  rw [hf] at hall'
  rw [Bool.false_or] at hall'
  have hrow : op114_n04c_exitRow k m n = true := hall'
  obtain ⟨j, hjmem, hj⟩ := List.any_eq_true.1 hrow
  have hjn : j < n := List.mem_range.1 hjmem
  have hcell : op114_n03c_cellB ((4 * (c 1 % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber 1 k m n) j = true := by
    rw [← op114_n04c_cellB_chartNumberF _ 1 k m n j]
    exact hj
  have hle : n * 1 ≤ n * (1 + k + 1) := Nat.mul_le_mul_left n (by omega : 1 ≤ 1 + k + 1)
  rw [Nat.mul_one] at hle
  have h0 : GSTOmegaGatePolynomial (gstOmega 1 k m j) = 0 :=
    (op114_n03c_gate_iff_cellB 1 k m n j (by decide) (Nat.lt_of_lt_of_le hjn hle)).2 hcell
  exact ⟨fun hbad => hbad j h0, gst_omega_gate_zero_closes_parent 1 k m (by decide) ⟨j, h0⟩⟩

/-- THE BAD PREFIX OF THE CHART `(1,4)` AT A DEPTH `J ≤ 6 n` READ ON THE CHART NUMBER OF ORDER n: the orbit of `r`
is bad at the indices `< J` exactly when the chart number of order `n` has no gate cell at the rows `< J`.
LABEL: NEW (auxiliary; R6 `op114_r6_badPrefix_iff` × N03C `op114_n03c_gate_iff_cellB`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n06a_aux_badPrefix_iff (n J r : Nat) (hJ : J ≤ n * (1 + 4 + 1)) :
    GSTOmegaBadPrefix 1 4 r J ↔
      ((List.range J).any (fun j =>
        op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r n) j)) = false := by
  rw [op114_r6_badPrefix_iff, Bool.eq_false_iff]
  constructor
  · intro h hany
    obtain ⟨j, hjmem, hj⟩ := List.any_eq_true.1 hany
    exact h j (List.mem_range.1 hjmem)
      ((op114_n03c_gate_iff_cellB 1 4 r n j (by decide) (Nat.lt_of_lt_of_le (List.mem_range.1 hjmem) hJ)).2 hj)
  · intro h j hj h0
    refine h ?_
    rw [List.any_eq_true]
    exact ⟨j, List.mem_range.2 hj,
      (op114_n03c_gate_iff_cellB 1 4 r n j (by decide) (Nat.lt_of_lt_of_le hj hJ)).1 h0⟩

/-- THE SURVIVOR TABLE BRIDGE: if for every `r < 81` the gate flag of the chart number of order `n` of the chart `(1,4)`
at the rows `< J` equals the non-membership of `r` in the list `L`, then the origins `r < 81` surviving the depth `J`
are exactly the members of `L`.  LABEL: NEW (auxiliary; `op114_n06a_aux_badPrefix_iff`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n06a_aux_survivors_of_table (n J : Nat) (L : List Nat)
    (hall : (List.range 81).all (fun r =>
      decide (((List.range J).any (fun j =>
        op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r n) j)) = decide (r ∉ L))) = true)
    (hJ : J ≤ n * (1 + 4 + 1)) (r : Nat) (hr : r < 81) :
    GSTOmegaBadPrefix 1 4 r J ↔ r ∈ L := by
  have h := of_decide_eq_true ((List.all_eq_true).1 hall r (List.mem_range.2 hr))
  rw [op114_n06a_aux_badPrefix_iff n J r hJ, h, decide_eq_false_iff_not, not_not]

/-- THE UNIFORM CUTS OF WORLD ONE: `4 · c 1 = 28 < 3^k` for `k ≥ 4`.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n06a_aux_uniform (k : Nat) (hk : 4 ≤ k) : 4 * c 1 < 3 ^ k := by
  have h4 : (3 : Nat) ^ 4 = 81 := by decide
  have hle : 3 ^ 4 ≤ 3 ^ k := Nat.pow_le_pow_of_le (by decide : 1 < 3) hk
  rw [h4] at hle
  have hc1 : c 1 = 7 := by decide
  omega

/-! ## §1 The uniform charts: the transfer across the cuts and the first exit through the leaving scale -/

/-- THE TRANSFER LEMMA (from the block law of the parent orbit).  On the uniform charts `(1, k)` of world one the
parent cell at an index `j` inside the first block of the child (`j < k + 2`) is the plain cell of `m · c j · 64` at
row `j` — a cell of the index and the origin alone.  Hence the Happy Gate at an index `j < min(k, k') + 2` is the same
on the two uniform charts `(1, k)` and `(1, k')`: an exit at an index inside the first block transfers to every uniform
cut.  LABEL: NEW (N05A `op114_n05a_echo_cell` × L6943). -/
-- LABEL: NEW
theorem op114_n06a_transfer (k k' m j : Nat) (hk : 4 * c 1 < 3 ^ k) (hk' : 4 * c 1 < 3 ^ k')
    (hj : j < k + 2) (hj' : j < k' + 2) :
    GSTOmegaGatePolynomial (gstOmega 1 k m j) = 0 ↔ GSTOmegaGatePolynomial (gstOmega 1 k' m j) = 0 := by
  have hkey : ∀ k : Nat, 4 * c 1 < 3 ^ k → j < k + 2 →
      (GSTOmegaGatePolynomial (gstOmega 1 k m j) = 0 ↔
        (gstDigit (m * c j * 64) j = 2 ∧ (gstCarry (m * c j * 64) j = 0 ∨ gstCarry (m * c j * 64) j = 3))) := by
    intro k hk hj
    obtain ⟨hd, hc⟩ := op114_n05a_echo_cell 1 k m j (by decide : 1 ≤ 1) hk (by omega : j < 1 + k + 1)
    have hB : (1 : Nat) + 3 ^ (1 + 1) * c 1 = 64 := by decide
    rw [gst_omega_gate_polynomial_zero_iff, hd, hc, hB]
  rw [hkey k hk hj, hkey k' hk' hj']

/-- THE FIRST EXIT INDEX IS THE LEAVING SCALE.  On a uniform chart `(1, k)` let the twisted class `64 m` be gate-free
on the odometer tree at every scale `< t` and not gate-free at the scale `t ≤ 1 + k`.  Then the orbit of `m` has no
Happy Gate at the indices `< t` and its Happy Gate at the index `t`: the first exit index of `m` is `t`, the same on
every uniform cut whose first block reaches `t`.  LABEL: NEW (N03D `op114_n03d_tree_twist` at the scales `≤ t` × R6). -/
-- LABEL: NEW
theorem op114_n06a_first_exit_twist (k m t : Nat) (hk : 4 * c 1 < 3 ^ k) (ht : t ≤ 1 + k)
    (hfree : ∀ t' < t, op114_n03d_odometer_free (m * 64) t')
    (hleave : ¬ op114_n03d_odometer_free (m * 64) t) :
    (∀ j, j < t → GSTOmegaGatePolynomial (gstOmega 1 k m j) ≠ 0) ∧
      GSTOmegaGatePolynomial (gstOmega 1 k m t) = 0 := by
  have h64 : (4 : Nat) ^ (3 ^ 1) = 64 := by decide
  have hbad : ∀ j, j < t → GSTOmegaBadPrefix 1 k m (j + 1) := by
    intro j hj
    have h := (op114_n03d_tree_twist 1 k m j (by decide : 1 ≤ 1) hk (by omega : j ≤ 1 + k)).2
    rw [h64] at h
    exact h (hfree j hj)
  have hprefix : GSTOmegaBadPrefix 1 k m t := by
    rcases Nat.eq_zero_or_pos t with h0 | h1
    · subst h0
      intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      exact hbad t' (Nat.lt_succ_self t')
  have hnot : ¬ GSTOmegaBadPrefix 1 k m (t + 1) := by
    intro h
    have h' := (op114_n03d_tree_twist 1 k m t (by decide : 1 ≤ 1) hk ht).1 h
    rw [h64] at h'
    exact hleave h'
  constructor
  · intro j hj
    exact (op114_r6_badPrefix_iff 1 k m t).1 hprefix j hj
  · by_contra h0
    apply hnot
    rw [op114_r6_badPrefix_iff]
    intro j hj
    rcases Nat.lt_or_ge j t with hlt | hge
    · exact (op114_r6_badPrefix_iff 1 k m t).1 hprefix j hlt
    · have hjt : j = t := by omega
      subst hjt
      exact h0

/-! ## §2 The leaving table of the eighty twisted classes `64 m` and the uniform cuts `k ≥ 16` -/

/-- THE ODOMETER TABLE OF WORLD ONE BELOW 81 (kernel-decided): for every scale `t < 18` the origins `m < 81` whose
twisted class `64 m` is gate-free on the odometer tree at scale `t`.  The list at scale `t` is `{0}` together with the
origins whose leaving scale exceeds `t`; the leaving scale of `64 m` is the least `t` at which `m` is absent.
LABEL: NEW (kernel-decided; N04C's modular tower values at the scales `0..17`). -/
-- LABEL: NEW (kernel-decided; 18 lists)
theorem op114_n06a_odometer_table :
    (List.range 18).map (fun t => (List.range 81).filter (fun m => op114_n06a_freeB (64 * m) t)) =
      [[0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 30, 31, 33, 34, 36, 37, 39, 40,
        42, 43, 45, 46, 48, 49, 51, 52, 54, 55, 57, 58, 60, 61, 63, 64, 66, 67, 69, 70, 72, 73, 75, 76, 78, 79],
      [0, 1, 3, 4, 7, 9, 10, 12, 13, 16, 18, 19, 21, 22, 25, 27, 28, 30, 31, 34, 36, 37, 39, 40, 43, 45, 46, 48, 49,
        52, 54, 55, 57, 58, 61, 63, 64, 66, 67, 70, 72, 73, 75, 76, 79],
      [0, 3, 7, 9, 10, 12, 13, 16, 19, 21, 22, 25, 27, 30, 34, 36, 37, 39, 40, 43, 46, 48, 49, 52, 54, 57, 61, 63,
        64, 66, 67, 70, 73, 75, 76, 79],
      [0, 7, 9, 10, 13, 16, 19, 21, 22, 25, 27, 30, 34, 36, 37, 39, 43, 46, 48, 49, 52, 57, 61, 63, 64, 66, 67, 73,
        75, 76],
      [0, 7, 10, 13, 16, 21, 22, 25, 27, 30, 37, 39, 43, 46, 48, 49, 52, 57, 63, 64, 66, 67, 73, 75],
      [0, 7, 13, 21, 22, 25, 30, 37, 39, 43, 46, 48, 49, 52, 63, 64, 66, 73, 75],
      [0, 7, 13, 21, 22, 25, 39, 43, 46, 49, 52, 63, 64, 66, 73, 75],
      [0, 13, 21, 22, 25, 39, 43, 46, 52, 63, 64, 66, 73, 75],
      [0, 13, 25, 39, 43, 46, 52, 63, 64, 66, 75],
      [0, 13, 39, 43, 46, 52, 64, 75],
      [0, 13, 39, 43, 52, 64],
      [0, 13, 39, 43, 52, 64],
      [0, 13, 39, 52],
      [0, 39, 52],
      [0, 52],
      [0, 52],
      [0, 52],
      [0]] := by
  decide

/-- At scale 16 the origin `52` is the only nonzero origin below 81 whose twisted class is still gate-free.
LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_odometer_sixteen :
    (List.range 81).filter (fun m => op114_n06a_freeB (64 * m) 16) = [0, 52] := by
  decide

/-- THE LEAVING TABLE: at scale 17 every nonzero origin below 81 has left the odometer tree with its twisted class.
LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_odometer_seventeen :
    (List.range 81).filter (fun m => op114_n06a_freeB (64 * m) 17) = [0] := by
  decide

/-- The twisted class `64 · 52` is gate-free on the odometer tree through scale 16.  LABEL: NEW
(`op114_n06a_odometer_sixteen` × `op114_n06a_freeB_iff`). -/
-- LABEL: NEW
theorem op114_n06a_free_fifty_two : op114_n03d_odometer_free (52 * 64) 16 := by
  have hmem : 52 ∈ (List.range 81).filter (fun m => op114_n06a_freeB (64 * m) 16) := by
    rw [op114_n06a_odometer_sixteen]
    decide
  have h := (List.mem_filter.1 hmem).2
  rw [Nat.mul_comm 64 52] at h
  exact (op114_n06a_freeB_iff (52 * 64) 16).1 h

/-- Every class `64 m`, `1 ≤ m < 81`, has left the odometer tree by scale 17.  LABEL: NEW
(`op114_n06a_odometer_seventeen` × `op114_n06a_freeB_iff`; N04C's `op114_n04c_leave_thirteen` is the same law for
`m < 27` at scale 13). -/
-- LABEL: NEW
theorem op114_n06a_leave_seventeen (m : Nat) (hm1 : 1 ≤ m) (hm : m < 81) :
    ¬ op114_n03d_odometer_free (m * 64) 17 := by
  intro h
  have hflag : op114_n06a_freeB (64 * m) 17 = true := by
    apply (op114_n06a_freeB_iff (64 * m) 17).2
    rw [Nat.mul_comm 64 m]
    exact h
  have hmem : m ∈ (List.range 81).filter (fun m => op114_n06a_freeB (64 * m) 17) :=
    List.mem_filter.2 ⟨List.mem_range.2 hm, hflag⟩
  rw [op114_n06a_odometer_seventeen] at hmem
  have h0 : m = 0 := List.mem_singleton.1 hmem
  omega

/-- THE ORIGIN 52 SURVIVES THE WHOLE FIRST BLOCK OF THE CHART (1,15): the cut 15 is not closed by the twist alone.
LABEL: NEW (N03D `op114_n03d_tree_twist` at scale 16 × `op114_n06a_free_fifty_two`). -/
-- LABEL: NEW
theorem op114_n06a_sharp_fifteen : GSTOmegaBadPrefix 1 15 52 17 := by
  have h := (op114_n03d_tree_twist 1 15 52 16 (by decide : 1 ≤ 1) (op114_n06a_aux_uniform 15 (by decide))
    (by decide : 16 ≤ 1 + 15)).2
  rw [show (4 : Nat) ^ (3 ^ 1) = 64 from by decide] at h
  exact h op114_n06a_free_fifty_two

/-- EVERY UNIFORM CHART `(1, k)` WITH `k ≥ 16` EXITS for every origin below 81: the first block of the child reaches the
leaving scale 17 of every twisted class `64 m`, `1 ≤ m < 81` (N03D's twist).  LABEL: NEW (N03D `op114_n03d_exit_closes`
× `op114_n06a_leave_seventeen`). -/
-- LABEL: NEW
theorem op114_n06a_exit_one_sixteen (k m : Nat) (hk : 16 ≤ k) (hm1 : 1 ≤ m) (hm : m < 81) :
    ¬ GSTOmegaInfiniteBadTrace 1 k m ∧ GSTNavigationWitness (gstNavigationConstant 1 (1 + 3 ^ k * m)) := by
  have h64 : (4 : Nat) ^ (3 ^ 1) = 64 := by decide
  apply op114_n03d_exit_closes 1 k m 17 (by decide : 1 ≤ 1) (op114_n06a_aux_uniform k (by omega))
    (by omega : 17 ≤ 1 + k)
  rw [h64]
  exact op114_n06a_leave_seventeen m hm1 hm

/-! ## §3 The origin shift: the charts `(s, k, 3 m)` and `(s, k+1, m)` share the parent world -/

/-- The parent worlds of the charts `(s, k, 3 m)` and `(s, k+1, m)` coincide.  LABEL: NEW (auxiliary; `Nat.pow_succ`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n06a_aux_origin_identity (k m : Nat) : 1 + 3 ^ k * (3 * m) = 1 + 3 ^ (k + 1) * m := by
  rw [Nat.pow_succ]
  ring

/-- THE ORIGIN SHIFT LAW.  In every world `s ≥ 1`: if the chart `(s, k+1, m)` has no complete-bad orbit, then the chart
`(s, k, 3 m)` has no complete-bad orbit and its parent world has a Navigation witness — the two charts share the parent
world (the origin `3 m` of the cut `k` is the origin `m` of the cut `k+1`), and the parent rows of the one chart are the
parent rows of the other shifted by one.  LABEL: NEW (L7040 × L6925 × L6943 × L6973). -/
-- LABEL: NEW
theorem op114_n06a_shift_closes (s k m : Nat) (hs : 1 ≤ s)
    (h : ¬ GSTOmegaInfiniteBadTrace s (k + 1) m) :
    ¬ GSTOmegaInfiniteBadTrace s k (3 * m) ∧
      GSTNavigationWitness (gstNavigationConstant s (1 + 3 ^ k * (3 * m))) := by
  obtain ⟨j, hj⟩ := (gst_omega_noInfiniteBadTrace_iff_zeroSet_nonempty s (k + 1) m).1 h
  have hj' : GSTOmegaGatePolynomial (gstOmega s (k + 1) m j) = 0 := hj
  obtain ⟨hgd, hgc⟩ := (gst_omega_gate_polynomial_zero_iff (gstOmega s (k + 1) m j)).1 hj'
  obtain ⟨hp1, hp2⟩ := gst_omega_parent_projection s (k + 1) m j hs
  obtain ⟨hq1, hq2⟩ := gst_omega_parent_projection s k (3 * m) (j + 1) hs
  have hrow : k + (j + 1) = (k + 1) + j := by omega
  have hd : (gstOmega s k (3 * m) (j + 1)).parentDigit = 2 := by
    rw [← hq1, hrow, op114_n06a_aux_origin_identity, hp1]
    exact hgd
  have hcarry : (gstOmega s k (3 * m) (j + 1)).parentCarry = 0 ∨ (gstOmega s k (3 * m) (j + 1)).parentCarry = 3 := by
    rw [← hq2, hrow, op114_n06a_aux_origin_identity, hp2]
    exact hgc
  have h0 : GSTOmegaGatePolynomial (gstOmega s k (3 * m) (j + 1)) = 0 :=
    (gst_omega_gate_polynomial_zero_iff _).2 ⟨hd, hcarry⟩
  exact ⟨fun hbad => hbad (j + 1) h0, gst_omega_gate_zero_closes_parent s k (3 * m) hs ⟨j + 1, h0⟩⟩

/-! ## §4 The direct exit tables of the unit origins (`m % 3 ≠ 0`, `m < 81`) -/

/-- EXIT TABLE of the chart (1,1) (seed 1, seed tail 2): every unit origin `1 ≤ m < 81` has a gate cell of its modular
chart number of order 28 at a row `< 28`.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_table_one_one :
    (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow 1 m 28) = true := by
  decide

/-- EXIT TABLE of the chart (1,2) (seed 3): order 24.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_table_one_two :
    (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow 2 m 24) = true := by
  decide

/-- EXIT TABLE of the chart (1,3) (seed 1): order 31.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_table_one_three :
    (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow 3 m 31) = true := by
  decide

/-- EXIT TABLE of the uniform chart (1,5): order 26.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_table_one_five :
    (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow 5 m 26) = true := by
  decide

/-- EXIT TABLE of the uniform chart (1,6): order 37.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_table_one_six :
    (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow 6 m 37) = true := by
  decide

/-- EXIT TABLE of the uniform chart (1,7): order 21.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_table_one_seven :
    (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow 7 m 21) = true := by
  decide

/-- EXIT TABLE of the uniform chart (1,8): order 19.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_table_one_eight :
    (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow 8 m 19) = true := by
  decide

/-- EXIT TABLE of the uniform chart (1,9): order 17.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_table_one_nine :
    (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow 9 m 17) = true := by
  decide

/-- EXIT TABLE of the uniform chart (1,10): order 23.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_table_one_ten :
    (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow 10 m 23) = true := by
  decide

/-- EXIT TABLE of the uniform chart (1,11): order 25.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_table_one_eleven :
    (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow 11 m 25) = true := by
  decide

/-- EXIT TABLE of the uniform chart (1,12): order 15.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_table_one_twelve :
    (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow 12 m 15) = true := by
  decide

/-- EXIT TABLE of the uniform chart (1,13): order 25.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_table_one_thirteen :
    (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow 13 m 25) = true := by
  decide

/-- EXIT TABLE of the uniform chart (1,14): order 23.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_table_one_fourteen :
    (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow 14 m 23) = true := by
  decide

/-- EXIT TABLE of the uniform chart (1,15): order 27.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06a_table_one_fifteen :
    (List.range 81).all (fun m => decide (m % 3 = 0) || op114_n04c_exitRow 15 m 27) = true := by
  decide

/-! ## §5 The world-one survivor tables by order: the chart `(1,4)`, the origins `r < 81` -/

/-- SURVIVOR TABLE of the chart (1,4) at depth 6 (order 1): kernel-decided from N03C's cell table, in the repository's
bad-prefix vocabulary.  LABEL: NEW (N03C `op114_n03c_table_one_four_orders` × `op114_n06a_aux_badPrefix_iff`). -/
-- LABEL: NEW
theorem op114_n06a_survivors_one_four_six (r : Nat) (hr : r < 81) :
    GSTOmegaBadPrefix 1 4 r 6 ↔ r ∈ [0, 7, 13, 21, 22, 25, 30, 37, 39, 43, 46, 48, 49, 52, 63, 64, 66, 73, 75] := by
  have h1 : ((List.range 6).any (fun j =>
      op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r 1) j)) =
      decide (r ∉ op114_n03c_F_one_four 1) :=
    (decide_eq_true_iff.1 ((List.all_eq_true).1 op114_n03c_table_one_four_orders r (List.mem_range.2 hr))).1
  rw [op114_n06a_aux_badPrefix_iff 1 6 r (by decide), h1, decide_eq_false_iff_not, not_not]
  exact Iff.rfl

/-- KERNEL TABLE of the chart (1,4) at depth 8 (order 2): the origins `r < 81` whose chart number of order 2 has no gate
cell at the rows `< 8`.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided table on 81 origins, 8 rows)
theorem op114_n06a_table_one_four_eight :
    (List.range 81).all (fun r =>
      decide (((List.range 8).any (fun j =>
        op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r 2) j)) =
        decide (r ∉ [0, 13, 21, 22, 25, 37, 39, 46, 49, 52, 63, 64, 66, 73, 75]))) = true := by
  decide

/-- SURVIVOR TABLE of the chart (1,4) at depth 8: the fifteen origins `r < 81` with no exit below index 8.
LABEL: NEW (`op114_n06a_aux_survivors_of_table` × the kernel table). -/
-- LABEL: NEW
theorem op114_n06a_survivors_one_four_eight (r : Nat) (hr : r < 81) :
    GSTOmegaBadPrefix 1 4 r 8 ↔ r ∈ [0, 13, 21, 22, 25, 37, 39, 46, 49, 52, 63, 64, 66, 73, 75] :=
  op114_n06a_aux_survivors_of_table 2 8 [0, 13, 21, 22, 25, 37, 39, 46, 49, 52, 63, 64, 66, 73, 75]
    op114_n06a_table_one_four_eight (by decide) r hr

/-- KERNEL TABLE of the chart (1,4) at depth 10 (order 2).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided table on 81 origins, 10 rows)
theorem op114_n06a_table_one_four_ten :
    (List.range 81).all (fun r =>
      decide (((List.range 10).any (fun j =>
        op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r 2) j)) =
        decide (r ∉ [0, 13, 21, 22, 25, 39, 46, 49, 66]))) = true := by
  decide

/-- SURVIVOR TABLE of the chart (1,4) at depth 10: nine origins.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n06a_survivors_one_four_ten (r : Nat) (hr : r < 81) :
    GSTOmegaBadPrefix 1 4 r 10 ↔ r ∈ [0, 13, 21, 22, 25, 39, 46, 49, 66] :=
  op114_n06a_aux_survivors_of_table 2 10 [0, 13, 21, 22, 25, 39, 46, 49, 66]
    op114_n06a_table_one_four_ten (by decide) r hr

/-- SURVIVOR TABLE of the chart (1,4) at depth 12 (order 2): N03C's order-2 survivors in the bad-prefix vocabulary.
LABEL: NEW (N03C `op114_n03c_table_one_four_orders` × `op114_n06a_aux_badPrefix_iff`). -/
-- LABEL: NEW
theorem op114_n06a_survivors_one_four_twelve (r : Nat) (hr : r < 81) :
    GSTOmegaBadPrefix 1 4 r 12 ↔ r ∈ [0, 13, 21, 22, 25, 66] := by
  have h2 : ((List.range 12).any (fun j =>
      op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r 2) j)) =
      decide (r ∉ op114_n03c_F_one_four 2) :=
    (decide_eq_true_iff.1 ((List.all_eq_true).1 op114_n03c_table_one_four_orders r (List.mem_range.2 hr))).2.1
  rw [op114_n06a_aux_badPrefix_iff 2 12 r (by decide), h2, decide_eq_false_iff_not, not_not]
  exact Iff.rfl

/-- KERNEL TABLE of the chart (1,4) at depth 14 (order 3).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided table on 81 origins, 14 rows)
theorem op114_n06a_table_one_four_fourteen :
    (List.range 81).all (fun r =>
      decide (((List.range 14).any (fun j =>
        op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r 3) j)) =
        decide (r ∉ [0, 13, 21, 22, 25, 66]))) = true := by
  decide

/-- SURVIVOR TABLE of the chart (1,4) at depth 14: the order-2 survivors persist through index 13.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n06a_survivors_one_four_fourteen (r : Nat) (hr : r < 81) :
    GSTOmegaBadPrefix 1 4 r 14 ↔ r ∈ [0, 13, 21, 22, 25, 66] :=
  op114_n06a_aux_survivors_of_table 3 14 [0, 13, 21, 22, 25, 66]
    op114_n06a_table_one_four_fourteen (by decide) r hr

/-- KERNEL TABLE of the chart (1,4) at depth 16 (order 3).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided table on 81 origins, 16 rows)
theorem op114_n06a_table_one_four_sixteen :
    (List.range 81).all (fun r =>
      decide (((List.range 16).any (fun j =>
        op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r 3) j)) =
        decide (r ∉ [0, 13, 21, 66]))) = true := by
  decide

/-- SURVIVOR TABLE of the chart (1,4) at depth 16: four origins.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n06a_survivors_one_four_sixteen (r : Nat) (hr : r < 81) :
    GSTOmegaBadPrefix 1 4 r 16 ↔ r ∈ [0, 13, 21, 66] :=
  op114_n06a_aux_survivors_of_table 3 16 [0, 13, 21, 66]
    op114_n06a_table_one_four_sixteen (by decide) r hr

/-- SURVIVOR TABLE of the chart (1,4) at depth 18 (order 3): N03C's order-3 survivors in the bad-prefix vocabulary.
LABEL: NEW (N03C `op114_n03c_table_one_four_orders` × `op114_n06a_aux_badPrefix_iff`). -/
-- LABEL: NEW
theorem op114_n06a_survivors_one_four_eighteen (r : Nat) (hr : r < 81) :
    GSTOmegaBadPrefix 1 4 r 18 ↔ r ∈ [0, 21, 66] := by
  have h3 : ((List.range 18).any (fun j =>
      op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r 3) j)) =
      decide (r ∉ op114_n03c_F_one_four 3) :=
    (decide_eq_true_iff.1 ((List.all_eq_true).1 op114_n03c_table_one_four_orders r (List.mem_range.2 hr))).2.2
  rw [op114_n06a_aux_badPrefix_iff 3 18 r (by decide), h3, decide_eq_false_iff_not, not_not]
  exact Iff.rfl

/-- KERNEL TABLE of the chart (1,4) at depth 20 (order 4).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided table on 81 origins, 20 rows)
theorem op114_n06a_table_one_four_twenty :
    (List.range 81).all (fun r =>
      decide (((List.range 20).any (fun j =>
        op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r 4) j)) =
        decide (r ∉ [0]))) = true := by
  decide

/-- SURVIVOR TABLE of the chart (1,4) at depth 20: the origin `0` alone (every origin `1 ≤ m < 81` has left by index
19).  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n06a_survivors_one_four_twenty (r : Nat) (hr : r < 81) :
    GSTOmegaBadPrefix 1 4 r 20 ↔ r ∈ [0] :=
  op114_n06a_aux_survivors_of_table 4 20 [0] op114_n06a_table_one_four_twenty (by decide) r hr

/-- KERNEL TABLE of the chart (1,4) at depth 22 (order 4).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided table on 81 origins, 22 rows)
theorem op114_n06a_table_one_four_twenty_two :
    (List.range 81).all (fun r =>
      decide (((List.range 22).any (fun j =>
        op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r 4) j)) =
        decide (r ∉ [0]))) = true := by
  decide

/-- SURVIVOR TABLE of the chart (1,4) at depth 22.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n06a_survivors_one_four_twenty_two (r : Nat) (hr : r < 81) :
    GSTOmegaBadPrefix 1 4 r 22 ↔ r ∈ [0] :=
  op114_n06a_aux_survivors_of_table 4 22 [0] op114_n06a_table_one_four_twenty_two (by decide) r hr

/-- SURVIVOR TABLE of the chart (1,4) at depth 24 (order 4): N03C's order-4 table in the bad-prefix vocabulary.
LABEL: NEW (N03C `op114_n03c_table_one_four` × `op114_n06a_aux_badPrefix_iff`). -/
-- LABEL: NEW
theorem op114_n06a_survivors_one_four_twenty_four (r : Nat) (hr : r < 81) :
    GSTOmegaBadPrefix 1 4 r 24 ↔ r ∈ [0] := by
  have h4 : ((List.range 24).any (fun j =>
      op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r 4) j)) = decide (r ≠ 0) :=
    decide_eq_true_iff.1 ((List.all_eq_true).1 op114_n03c_table_one_four r (List.mem_range.2 hr))
  rw [op114_n06a_aux_badPrefix_iff 4 24 r (by decide), h4, decide_eq_false_iff_not, not_not, List.mem_singleton]

/-! ## §6 The exit of world one below 81 -/

/-- (THE EXIT OF WORLD ONE BELOW 81) For every chart `(1, k)`, `k ≥ 1`, and every origin `1 ≤ m < 81` the parent orbit
has no complete-bad orbit and the parent world has a Navigation witness.  Layers: the unit origins (`m % 3 ≠ 0`) are
decided by the kernel tables of §4 on the cuts `k = 1, 2, 3, 5, …, 15` (N04C's modular chart numbers), by N03C's table on
the cut `k = 4`, and by the twist with the leaving table of §2 on the cuts `k ≥ 16`; the origins divisible by three
reduce to a smaller origin on the next cut by the origin shift of §3 (strong induction on the origin).
LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n06a_world_one_exit_81 (k m : Nat) (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hm : m < 81) :
    ¬ GSTOmegaInfiniteBadTrace 1 k m ∧ GSTNavigationWitness (gstNavigationConstant 1 (1 + 3 ^ k * m)) := by
  have key : ∀ m k : Nat, 1 ≤ k → 1 ≤ m → m < 81 →
      ¬ GSTOmegaInfiniteBadTrace 1 k m ∧ GSTNavigationWitness (gstNavigationConstant 1 (1 + 3 ^ k * m)) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro k hk hm1 hm
      rcases Nat.eq_zero_or_pos (m % 3) with h0 | h3
      · have hd : m = 3 * (m / 3) := by
          have hdm := Nat.div_add_mod m 3
          rw [h0, Nat.add_zero] at hdm
          exact hdm.symm
        have h := ih (m / 3) (by omega) (k + 1) (by omega) (by omega : 1 ≤ m / 3) (by omega : m / 3 < 81)
        have hs := op114_n06a_shift_closes 1 k (m / 3) (by decide : 1 ≤ 1) h.1
        rw [← hd] at hs
        exact hs
      · rcases Nat.lt_or_ge k 16 with hlt | hge
        · have hu : m % 3 ≠ 0 := Nat.ne_of_gt h3
          have hd : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨
              k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact op114_n06a_aux_exit_of_table 1 28 op114_n06a_table_one_one m hu hm
          · exact op114_n06a_aux_exit_of_table 2 24 op114_n06a_table_one_two m hu hm
          · exact op114_n06a_aux_exit_of_table 3 31 op114_n06a_table_one_three m hu hm
          · exact op114_n03c_not_bad_one_four m hm1 hm
          · exact op114_n06a_aux_exit_of_table 5 26 op114_n06a_table_one_five m hu hm
          · exact op114_n06a_aux_exit_of_table 6 37 op114_n06a_table_one_six m hu hm
          · exact op114_n06a_aux_exit_of_table 7 21 op114_n06a_table_one_seven m hu hm
          · exact op114_n06a_aux_exit_of_table 8 19 op114_n06a_table_one_eight m hu hm
          · exact op114_n06a_aux_exit_of_table 9 17 op114_n06a_table_one_nine m hu hm
          · exact op114_n06a_aux_exit_of_table 10 23 op114_n06a_table_one_ten m hu hm
          · exact op114_n06a_aux_exit_of_table 11 25 op114_n06a_table_one_eleven m hu hm
          · exact op114_n06a_aux_exit_of_table 12 15 op114_n06a_table_one_twelve m hu hm
          · exact op114_n06a_aux_exit_of_table 13 25 op114_n06a_table_one_thirteen m hu hm
          · exact op114_n06a_aux_exit_of_table 14 23 op114_n06a_table_one_fourteen m hu hm
          · exact op114_n06a_aux_exit_of_table 15 27 op114_n06a_table_one_fifteen m hu hm
        · exact op114_n06a_exit_one_sixteen k m hge hm1 hm
  exact key m k hk hm1 hm

/-! ## §7 Axiom audit -/

#print axioms op114_n06a_freeB_iff
#print axioms op114_n06a_aux_prefix_mono
#print axioms op114_n06a_aux_exit_of_table
#print axioms op114_n06a_aux_badPrefix_iff
#print axioms op114_n06a_aux_survivors_of_table
#print axioms op114_n06a_aux_uniform
#print axioms op114_n06a_transfer
#print axioms op114_n06a_first_exit_twist
#print axioms op114_n06a_odometer_table
#print axioms op114_n06a_odometer_sixteen
#print axioms op114_n06a_odometer_seventeen
#print axioms op114_n06a_free_fifty_two
#print axioms op114_n06a_leave_seventeen
#print axioms op114_n06a_sharp_fifteen
#print axioms op114_n06a_exit_one_sixteen
#print axioms op114_n06a_aux_origin_identity
#print axioms op114_n06a_shift_closes
#print axioms op114_n06a_table_one_one
#print axioms op114_n06a_table_one_two
#print axioms op114_n06a_table_one_three
#print axioms op114_n06a_table_one_five
#print axioms op114_n06a_table_one_six
#print axioms op114_n06a_table_one_seven
#print axioms op114_n06a_table_one_eight
#print axioms op114_n06a_table_one_nine
#print axioms op114_n06a_table_one_ten
#print axioms op114_n06a_table_one_eleven
#print axioms op114_n06a_table_one_twelve
#print axioms op114_n06a_table_one_thirteen
#print axioms op114_n06a_table_one_fourteen
#print axioms op114_n06a_table_one_fifteen
#print axioms op114_n06a_survivors_one_four_six
#print axioms op114_n06a_table_one_four_eight
#print axioms op114_n06a_survivors_one_four_eight
#print axioms op114_n06a_table_one_four_ten
#print axioms op114_n06a_survivors_one_four_ten
#print axioms op114_n06a_survivors_one_four_twelve
#print axioms op114_n06a_table_one_four_fourteen
#print axioms op114_n06a_survivors_one_four_fourteen
#print axioms op114_n06a_table_one_four_sixteen
#print axioms op114_n06a_survivors_one_four_sixteen
#print axioms op114_n06a_survivors_one_four_eighteen
#print axioms op114_n06a_table_one_four_twenty
#print axioms op114_n06a_survivors_one_four_twenty
#print axioms op114_n06a_table_one_four_twenty_two
#print axioms op114_n06a_survivors_one_four_twenty_two
#print axioms op114_n06a_survivors_one_four_twenty_four
#print axioms op114_n06a_world_one_exit_81
