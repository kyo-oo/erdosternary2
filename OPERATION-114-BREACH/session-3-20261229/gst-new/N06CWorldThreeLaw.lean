/-
N06CWorldThreeLaw.lean — seat N06C (round 6), OPERATION 114.
THEME: WORLD THREE — every chart `(3, k)` of the third world with an origin `1 ≤ m < 27` has an exit (no complete-bad
orbit, a Navigation witness for the parent world), and the world-three tables (seeds and seed tails of the thirty-one
non-uniform cuts, the depth-3 seeded trees of the cuts and their sizes by seed, the exit tables of the cuts through
N03C's chart numbers, the exit-index tables of the origins below 81, the leaving tables of the twisted classes
`m · 4^27`).  The range `m < 81` is carried as well.

Repository mathematics only.  Objects: the monolith `ErdosTernary2.lean` (`c` L255, `lte_identity` L371, `gstCarry`
L4766, `gstDigit` L4769, `gstNavigationConstant` L5102, `gstAffineMulCarry` L6777, `gst_omega_parent_projection`
L6925, `gst_omega_gate_polynomial_zero_iff` L6943, `gst_omega_gate_zero_closes_parent` L6973,
`GSTOmegaInfiniteBadTrace` L7035, `GSTOmegaBadPrefix` L7161), R6 (`op114_r6_residue_mod`), N02C
(`op114_n02c_aux_chart_seed`), N03C (`op114_n03c_chartNumber`, `op114_n03c_cellB`, `op114_n03c_gate_iff_cellB`,
`op114_n03c_aux_c_mod_three`), N03D (`op114_n03d_odometer_free`, `op114_n03d_tree_twist`, `op114_n03d_exit_closes`,
`op114_n03d_exit_below_leaving`, `op114_n03d_aux_gf_congr`, `op114_n03d_aux_c_stable`), N04C (`op114_n04c_cmod`,
`op114_n04c_cmod_eq`, `op114_n04c_freeB`, `op114_n04c_N`, `op114_n04c_badPrefix_iff_class`, `op114_n04c_freeB_scale`,
`op114_n04c_aux_mem_of_filter`), N05C (the chart-number device on explicit tower residues `op114_n05c_cellG`,
`op114_n05c_cellB_chartNumberG`, the exit bridge `op114_n05c_aux_exit_of_zero`, the sizes by seed
`op114_n05c_sizes_by_seed` with the size function `op114_n05c_size`).
Mathlib is used inside proofs only (`omega`, `List.*` lemmas, `decide` on closed numerals and closed lists).

WORLD THREE.  `c 3 = 222399981598543`, so `4 · c 3 = 889599926394172` lies between `3^31 = 617673396283947` and
`3^32 = 1853020188851841`: the cuts `k = 1..31` are the non-uniform charts of world three and the uniform charts start
at `k = 32` (§0).  The seeds of the thirty-one non-uniform cuts are `1, 3, 2, 0, 1, 0, 0, 2, 3, 3, 2, 3, 3, 1, 0, 0, 2,
0, 0, 2, 0, 0, 1, 1, 1, 1, 0, 2, 0, 0, 1` (twelve cuts have seed zero and a nonzero seed tail).  The multiplier of the
world is `4^(3^3) = 4^27 = 18014398509481984`.  By N03D's twist the orbit of a uniform chart `(3, k)` at the indices
`≤ t ≤ k + 3` is the odometer tree twisted by `4^27`; the leaving tables (§1) show that every class `m · 4^27`,
`1 ≤ m < 81`, has left the odometer tree by scale 20 (by scale 19 for `m < 27`), so every cut `k ≥ 32` exits at an
index `≤ 20`.  The cuts `k = 1..31` are decided through N03C's chart numbers of order `n` on the modular device of
N05C (§2): the tower residues `c (3 + k) mod 3^41` are fed as numerals certified by the kernel (`op114_n06c_cres_*`).
Two tables per cut: (i) the scan table — every origin `1 ≤ m < 27` has a gate cell of the chart number of order `n(k)`
at a row `< 40` (origins in two blocks of thirteen, rows in two blocks of twenty); (ii) the exit-index table
`op114_n06c_P k` — for every origin `1 ≤ m ≤ 80` the pair `(m, j(m))` with the first-exit index `j(m)` of the origin
(by calculation) and a gate cell of the chart number of order `n'(k)` at row `j(m) < 41`, the row lying below the entry
row `n'(k) (k + 4)` of the order (decided pair by pair).  The exit-index table is the sharper statement (it names the
index) at a fortieth of the cells of a scan over eighty origins.

KERNEL DEVICES.  The residues are certified modulo `3^41` (one row more than the range `m < 27` needs; the origin
`m = 60` of the cut `k = 4` exits at index 40).  Every exponent the kernel evaluates is small: `3^L` with `L ≤ 41`
inside the residues, `3^(2 t − 1)` with `2 t − 1 ≤ 67` inside the modular recursion of N04C, `3^4` in the multiplier;
the powers of the device are capped at `3^L` with `L ≤ 41` (`op114_n05c_termG`).  The literal `4^27` never has to be
evaluated by the kernel: the multiplier enters the statements as the numeral `18014398509481984` through
`op114_n06c_power` (`lte_identity` at `s = 3`).  No `decide` ranges over a `∀`-quantified bound: every table is a
`List.all` over closed lists (the coverage of an exit-index table is the equation `List.map Prod.fst L = 1, …, 80`).

DUPLICATE CHECK (dupcheck.sh on the newest branch `d176de10`, plus the digests; nearest statements, none restated):
  * `GSTOmegaInfiniteBadTrace 3`       → R2 `op114_r2_termination_s3_of_lift` / `_of_bad_reflection`, T2
                                         `gst_omega_termination_s3` (world three, `k ≤ 7`, under the lift, the boundary
                                         and the child's witness), N03B `op114_n3b_uniform_three` (world three, `k ≥ 26`,
                                         the classes 50 and 69 mod 81), N05C `op114_n05c_world_two_exit` (world two),
                                         N04C `op114_n04c_world_one_exit` (world one), N03D `op114_n03d_socket_reduction`
                                         (the uniform charts of every world under the gate socket).  §3 proves EVERY
                                         origin `1 ≤ m < 81` of EVERY chart `(3, k)`, `k ≥ 1`, with no socket, no lift
                                         and no hypothesis, and adds the Navigation witness: new.
  * `GSTNavigationWitness (gstNavigationConstant 3` → nothing on the branch: new (§3).
  * `4 \* c 3 < 3 ^ k ↔`               → nothing; N4 `op114_n4_uniform_first_block3` takes the inequality as a
                                         hypothesis.  `op114_n06c_uniform_iff` decides it: new.
  * `c 3 = 222399981598543`             → no theorem of the branch states it (N03B `op114_n3b_uniform_three` decides
                                         `c 3` inline; N01A `op114_n01a_E_two` is the spine value `op114_b2_E 2`); used
                                         inline by `decide`, not restated as a theorem.
  * `4 \^ 27|18014398509481984`         → nothing on the branch (`op114_n7_climb_base_27` is about `4^27` as a
                                         power, another object).  `op114_n06c_power` is the multiplier of world three
                                         through `lte_identity`: new.
  * `[Ll]eav`                          → N04C `op114_n04c_leave_table` (classes `64 m`, scale 13), N05C
                                         `op114_n05c_leave_table` / `_leave` (classes `262144 m`, `m < 81`, scale
                                         21).  §1: the classes `18014398509481984 m` at scales 19 (`m < 27`) and 20
                                         (`m < 81`): new.
  * `tree_twist|odometer_free`         → N03D `op114_n03d_tree_twist` (general `s`).  `op114_n06c_twist` is the
                                         world-three instance with the numeral (a bridge, labelled instance).
  * `op114_n05c_cellG|chartNumberG`     → N05C's device is general in `s` and is imported, not restated.  New here: the
                                         row range 40 / 41 (N05C: 32), the certified residues `c (3 + k) mod 3^41`
                                         (N05C: `c (2 + k) mod 3^32`), the scan tables of the thirty-one cuts, and the
                                         exit-index tables (pairs `(m, j)`), which exist in no file of the branch.
  * `GSTOmegaBadPrefix 3 k m 3 ↔`       → N4 `op114_n4_first_block_3_1 .. _3_7`, `_3_32` (depth-4 survivor classes
                                         of the cuts 1..7 and of the uniform chart (3,32), modulo 81), N03B
                                         `op114_n3b_exit_classes_3_8 .. _3_30` (exit at an index `≤ 3` iff the class
                                         mod 81 lies in a list, cuts 8..30), N03D `op114_n03d_survivors_three_two`
                                         (the uniform charts of the worlds `s ≥ 2`: twelve classes).  §4: the depth-3
                                         survivor classes of ALL thirty-one non-uniform cuts of world three through
                                         N04C's seeded tree with the scale value `c 3`: new.
  * `sizes.*seed|op114_n05c_size`       → N05C `op114_n05c_sizes_by_seed` (every seed `≤ 3`, every tail, every scale
                                         value `≡ 1 (mod 3)`).  §4: the world-three instance at the scale value `c 3`
                                         with the seed read from the seed table (a bridge), and the decided size
                                         tables of the thirty-one cuts at depths 1, 2, 3: new data.
  * `op114_n06c`                       → nothing on the branch (the prefix is free).
  Why every theorem below is new: the exit theorem of world three (origins below 81 and below 27), its exit bound
  (an index `< 40` for `m < 27`, `< 41` for `m < 81`), the seeds of the thirty-one cuts, the two leaving tables, the
  certified residues of the tower for the world-three charts, the scan tables, the exit-index tables, the depth-3
  trees of the thirty-one cuts and their sizes exist in no file of the branch; the twist at `s = 3` and the sizes at
  the scale value `c 3` are instances of N03D's and N05C's laws, labelled as bridges.

CALCULATION (`scripts/swarm/calc/N06CWorldThreeLaw.py`, `python3 -I`, ALL CHECKS PASSED on 2027-01-02):
  * chart data: `c 3 = 222399981598543`, `4 · c 3 = 889599926394172`, `3^31 < 4 c 3 < 3^32`, `4^27 = 18014398509481984
    = 1 + 81 · c 3`, `4^27 ≡ 1 (mod 81)`, `4^27 ≡ 568 (mod 729)`.  Seeds `ε_k`, `k = 0..32`: `0, 1, 3, 2, 0, 1, 0, 0,
    2, 3, 3, 2, 3, 3, 1, 0, 0, 2, 0, 0, 2, 0, 0, 1, 1, 1, 1, 0, 2, 0, 0, 1, 0`; seed tails `c 3 / 3^k`: `222399981598543,
    74133327199514, 24711109066504, 8237036355501, 2745678785167, 915226261722, 305075420574, 101691806858,
    33897268952, 11299089650, 3766363216, 1255454405, 418484801, 139494933, 46498311, 15499437, 5166479, 1722159,
    574053, 191351, 63783, 21261, 7087, 2362, 787, 262, 87, 29, 9, 3, 1, 0`.  Fact 2 (parent display) 96 instances,
    fact 9 (parent rows `k + j` = seeded cells with the seed `ε`) 1680 cells, fact 16 (uniform charts `k ≥ 32`,
    `X = m V`) 2997 instances.
  * FIRST EXIT INDEX of the origin `m = 1..26` in the chart `(3, k)`, `k = 1..31` (rows `k`, cuts):
      k= 1: 6 8 1 1 12 13 9 2 4 7 2 1 1 5 10 2 9 3 11 11 1 1 3 4 7 5
      k= 2: 0 12 3 0 9 2 0 3 2 0 2 5 0 2 6 0 5 3 0 8 10 0 3 6 0 5
      k= 3: 2 1 1 4 5 2 9 5 8 9 1 1 10 6 4 4 5 10 4 1 1 5 15 7 2 12
      k= 4: 0 1 7 0 3 9 0 6 6 0 1 4 0 5 2 0 9 2 0 1 9 0 2 8 0 17
      k= 5: 6 8 5 3 1 1 8 7 3 6 4 5 7 1 1 13 5 7 2 39 23 2 1 1 13 4
      k= 6: 4 0 2 4 0 6 22 0 1 3 0 10 8 0 3 4 0 1 3 0 20 2 0 3 2 0
      k= 7: 1 5 0 9 2 0 19 2 0 1 6 0 2 5 0 4 6 0 1 10 0 10 10 0 6 6
      k= 8: 1 6 11 3 8 11 9 20 1 1 4 12 5 2 4 6 2 1 1 7 12 2 7 6 6 4
      k= 9: 10 10 0 11 3 0 11 5 0 3 6 0 5 3 0 16 2 0 3 2 0 2 11 0 2 24
      k=10: 0 3 2 0 2 12 0 2 4 0 5 3 0 6 9 0 3 7 0 10 7 0 6 4 0 7
      k=11: 1 11 3 2 8 6 6 3 1 1 9 5 3 4 8 12 5 1 1 6 6 9 2 15 4 2
      k=12: 2 5 0 4 7 0 5 14 0 6 6 0 9 10 0 4 10 0 4 2 0 13 2 0 2 10
      k=13: 19 0 8 15 0 13 4 0 9 2 0 10 2 0 2 15 0 2 17 0 7 4 0 9 5 0
      k=14: 7 12 8 9 1 1 6 8 4 4 10 5 4 1 1 19 5 8 2 6 6 2 1 1 4 5
      k=15: 7 0 3 4 0 7 5 0 1 6 0 14 2 0 4 2 0 1 4 0 2 9 0 6 6 0
      k=16: 2 6 0 13 3 0 1 5 0 3 4 0 5 12 0 1 6 0 17 2 0 4 2 0 1 4
      k=17: 5 7 20 11 1 1 6 6 4 4 8 9 4 1 1 8 11 13 2 11 6 2 1 1 4 7
      k=18: 19 0 3 8 0 12 5 0 1 16 0 5 2 0 9 2 0 1 8 0 2 10 0 4 11 0
      k=19: 2 11 0 4 8 0 1 3 0 8 7 0 3 21 0 1 3 0 4 2 0 3 2 0 1 5
      k=20: 2 6 4 2 1 1 4 13 2 7 22 12 9 1 1 6 10 4 4 20 5 4 1 1 9 5
      k=21: 3 0 1 11 0 3 4 0 9 5 0 1 6 0 20 2 0 4 2 0 1 4 0 2 10 0
      k=22: 0 2 8 0 19 3 0 1 5 0 3 4 0 5 20 0 1 8 0 6 2 0 4 2 0 1
      k=23: 7 2 4 3 19 7 1 1 3 6 6 12 3 3 4 1 1 3 3 20 2 19 3 2 1 1
      k=24: 3 6 2 11 3 2 1 1 13 3 2 12 5 9 3 1 1 15 12 3 12 4 37 14 1 1
      k=25: 1 1 12 11 2 14 11 13 4 1 1 12 4 9 5 6 18 15 1 1 12 19 7 2 4 9
      k=26: 11 13 3 11 4 14 11 1 1 5 6 12 2 9 7 2 1 1 6 4 2 5 7 4 6 1
      k=27: 2 13 0 11 6 0 1 3 0 7 5 0 3 9 0 1 3 0 6 2 0 3 2 0 1 9
      k=28: 2 5 3 2 1 1 11 3 2 4 5 12 3 1 1 5 18 3 6 6 12 19 1 1 4 9
      k=29: 2 0 1 11 0 2 11 0 13 4 0 1 7 0 7 5 0 7 6 0 1 19 0 14 2 0
      k=30: 0 1 12 0 6 6 0 13 13 0 1 12 0 4 2 0 18 2 0 1 12 0 2 14 0 4
      k=31: 11 5 12 11 1 1 11 13 13 2 4 12 2 1 1 5 18 2 6 3 12 19 1 1 3 4
      k ≥ 32: 11 0 12 11 0 1 11 0 13 2 0 12 2 0 1 5 0 2 6 0 12 19 0 1 3 0 (uniform; the leaving scale of `m · 4^27`).
    Maximal first-exit index over `1 ≤ m < 27`, `k = 1..31`: 13, 12, 15, 17, 39, 22, 19, 20, 24, 12, 15, 14, 19, 19,
    14, 17, 20, 19, 21, 22, 20, 20, 20, 37, 19, 14, 13, 19, 19, 18, 19 (maximum 39 at `k = 5`, `m = 20`; 37 at
    `k = 24`, `m = 23`; 24 at `k = 9`, `m = 26`).  Over `1 ≤ m < 81`: 15, 19, 21, 40, 39, 22, 19, 26, 24, 27, 24, 22,
    21, 19, 18, 17, 20, 22, 21, 22, 21, 21, 38, 37, 19, 19, 19, 20, 19, 20, 20 (maximum 40 at `k = 4`, `m = 60`; 38 at
    `k = 23`, `m = 69`), and 20 for every `k ≥ 32` (`m = 66`).  Every origin `1 ≤ m < 81` of every chart `(3, k)`,
    `k = 1..40`, leaves the bad set below index 80.  The origin 0 exits at index 6, 5, 4, 3, 2, 1, 0, 1 in the charts
    `k = 1..8` and in no chart `k ≥ 28`.
  * THE TWIST: leaving scales `t(m · 4^27)`, `m = 1..26`: 11, 0, 12, 11, 0, 1, 11, 0, 13, 2, 0, 12, 2, 0, 1, 5, 0, 2, 6,
    0, 12, 19, 0, 1, 3, 0 (maximum 19 at `m = 22`); `m = 27..80`: 14, 5, 0, 3, 10, 0, 1, 3, 0, 13, 2, 0, 3, 2, 0, 1, 10,
    0, 2, 15, 0, 6, 3, 0, 1, 7, 0, 3, 7, 0, 7, 12, 0, 1, 5, 0, 13, 2, 0, 20, 2, 0, 1, 6, 0, 2, 5, 0, 4, 6, 0, 1, 8, 0
    (maximum 20 at `m = 66`); the row shift `t(3 r) = t(r) + 1`.  On the uniform charts `32 ≤ k ≤ 34` the survivor at
    depth `J ≤ k + 4` is the twisted class `m · 4^27` gate-free at scale `J − 1` (2997 instances); the exit index is at
    most the leaving scale whenever `t ≤ k + 3` (640 instances).  The twist alone closes every origin `< 81` from
    `k = 32` on; the cuts `k = 1..31` are decided by tables.
  * EXIT TABLES through N03C's chart numbers: for the row range 40 (origins `< 27`) the orders `n(k)` with entry row
    `n (k + 4) ≥ 40`, `k = 1..31`: 8, 7, 6, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2;
    the least orders closing every origin `< 27` (rows below the entry row): 3, 3, 3, 3, 5, 3, 2, 2, 2, 1, 2, 1, 2, 2,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1.  For the exit-index tables (origins `≤ 80`, rows `< 41`) the
    orders `n'(k)`: 4, 4, 4, 6, 5, 3, 2, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1.  The
    device on the literal residues `c (3 + k) mod 3^41` agrees with N03C's chart number at all 32240 cells of the
    scan tables (`k ≤ 31`, `m < 27`, rows `< 40`), at all 101680 cells of the range `m < 81`, rows `< 41`, and at the
    2480 cells of the exit-index tables.  Residues `c (3 + k) mod 3^41`, `k = 1..31` (the numerals of §2):
      31125798525157995895, 8615997271926099367, 35551894263409770685, 17276123020655450446, 6942496640980281451,
      18322871965268916463, 10740728912049295117, 19872259231603680970, 26998887857782960501, 34123135821703912069,
      17702203566005253511, 29499281620634308912, 30861447145314172342, 20470296983854328899, 4890011388663040585,
      25541645851441780972, 1042039308706508437, 24804543352956121240, 23146062731363386843, 18170620866585183652,
      3244295272250574079, 31411311243588318166, 6493370026089191218, 4685539127933383180, 35735042810636745469,
      19464564727234473127, 7126126854198442504, 6583809612261137038, 4956857886449220640, 76002709013471446,
      21906433553877010267; all equal to N04C's modular recursion at every precision `L ≤ 41`.  Leaving-table
    literals: `c 19 mod 3^20 = 235352482` and `c 20 mod 3^21 = 235352482`.
  * SURVIVOR CLASSES BY ORDER (origins whose first-exit index is at least the entry row `n (k + 4)`; `m < 27` and
    `m < 81`): cut `k = 5` — order 1 (row 9): 16, 20, 21, 25 / 16, 20, 21, 25, 28, 35, 36, 39, 40, 44, 53, 58, 63, 64, 67;
    order 2 (row 18): 20, 21 / 20, 21, 58, 63; order 3 (row 27): 20 / 20; order 4 (row 36): 20 / 20; order 5 (row 45):
    none.  Cut `k = 4` — order 1 (row 8): 6, 17, 21, 24, 26 / 6, 17, 21, 24, 26, 39, 41, 44, 48, 53, 54, 60, 63, 68, 75, 80;
    order 2 (row 16): 26 / 26, 41, 60, 63; order 3 (row 24): none / 60, 63; order 4 (row 32): none / 60; order 5
    (row 40): none / 60; order 6 (row 48): none.  Cut `k = 24` (entry rows 28, 56): 23 / 23, 51, 66 at order 1; none
    at order 2.  Cut `k = 23` (rows 27, 54): 5, 22 / 5, 22, 69 at order 1; none at order 2.  Cut `k = 9` (rows 13,
    26): 16, 26 / 16, 26, 35, 65, 80 at order 1; none at order 2.
  * SEEDED TREES of the cuts `(3, k)`, sizes at depths 1..6: seeds 1, 2 (k = 1, 3, 5, 8, 11, 14, 17, 20, 23, 24, 25, 26,
    28, 31): 3, 7, 18, 44, 110, 272; seed 3 (k = 2, 9, 10, 12, 13): 2, 6, 14, 36, 88, 220; seed 0 (the other twelve
    cuts and every `k ≥ 32`): 2, 5, 12, 30, 74, 184.  Depth-3 sizes of the cuts `k = 1..31`: 18, 14, 18, 12, 18, 12,
    12, 18, 14, 14, 18, 14, 14, 18, 12, 12, 18, 12, 12, 18, 12, 12, 18, 18, 18, 18, 12, 18, 12, 12, 18.  The orbit
    survivor at depth `J ≤ 4` is the seeded survivor of `(ε_k, c 3 / 3^k, c (3 + k))` = of `(ε_k, c 3 / 3^k, c 3)`
    (2800 instances).  Canonical sizes `(e, 0, 1)` at depths 1, 2, 3: seed 0: 2, 5, 12; seed 3: 2, 6, 14; seeds 1, 2:
    3, 7, 18.

THE TARGET IS NOT PROVED HERE.  Residual termination (`GSTResidualOmegaTermination` L7058) and the target remain
unproved inputs; the gate socket of N03D / N03A stays an unproved input.  What remains unproved by this file:
(i) the exit of the charts `(3, k)` for the origins `m ≥ 81` and of EVERY chart of the worlds `s ≥ 4`; (ii) the
indices beyond the rows `< 40` (origins `< 27`) and `< 41` (origins `< 81`) of the tables and beyond the leaving
scales 19 / 20 for the general chart; (iii) a closed formula for the sizes of the seeded trees beyond depth 3 and why
the seeds one and two give the same sizes; (iv) that the listed exit indices are the FIRST exit indices of the
origins below 81 (the exit-index tables decide the gate cell at the listed row; the first-exit property is decided by
the scan tables for the origins `< 27` only).
-/
-- LABELS: every theorem is preceded by a `-- LABEL: NEW` line; the auxiliary lemmas carry `aux` in their name.
-- No sorry / admit / axiom / native_decide / set_option.  `decide` only on closed numerals and closed lists; every
-- table is a `List.all` over closed lists in blocks (origins: thirteen or twenty; rows: ten, eleven or twenty).
import ErdosTernary2
import N03CBlockLaw
import N03DOrbitTreeLaw
import N04CSeededTreeLaw
import N05CWorldTwoLaw

/-! ## §0 World three: the tower value, the multiplier, the seeds and the uniform cut -/

/-- THE MULTIPLIER OF WORLD THREE: `4 ^ (3 ^ 3) = 4 ^ 27 = 18014398509481984` (the power identity `lte_identity` at
`s = 3`: `18014398509481984 = 1 + 81 · c 3` with `c 3 = 222399981598543`).  LABEL: NEW (`lte_identity` × kernel
numeral). -/
-- LABEL: NEW
theorem op114_n06c_power : (4 : Nat) ^ (3 ^ 3) = 18014398509481984 := by
  rw [lte_identity 3 (by decide)]
  decide

/-- THE UNIFORM CUTS OF WORLD THREE are exactly the cuts `k ≥ 32`: `4 · c 3 = 889599926394172` lies between `3^31`
and `3^32`.  LABEL: NEW (kernel numerals × `Nat.pow_le_pow_of_le`). -/
-- LABEL: NEW
theorem op114_n06c_uniform_iff (k : Nat) : 4 * c 3 < 3 ^ k ↔ 32 ≤ k := by
  have hc3 : c 3 = 222399981598543 := by decide
  have h31 : (3 : Nat) ^ 31 = 617673396283947 := by decide
  have h32 : (3 : Nat) ^ 32 = 1853020188851841 := by decide
  constructor
  · intro h
    by_contra hk
    have hle : 3 ^ k ≤ 3 ^ 31 := Nat.pow_le_pow_of_le (by decide : 1 < 3) (by omega : k ≤ 31)
    rw [h31] at hle
    omega
  · intro h
    have hle : 3 ^ 32 ≤ 3 ^ k := Nat.pow_le_pow_of_le (by decide : 1 < 3) (by omega : 32 ≤ k)
    rw [h32] at hle
    omega

/-- THE SEEDS AND SEED TAILS OF THE CUTS OF WORLD THREE, `k = 0..32`: seeds `0, 1, 3, 2, 0, 1, 0, 0, 2, 3, 3, 2, 3, 3,
1, 0, 0, 2, 0, 0, 2, 0, 0, 1, 1, 1, 1, 0, 2, 0, 0, 1, 0`, seed tails `222399981598543, 74133327199514, …, 9, 3, 1,
0, 0` (thirty-three entries each).
LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_seed_table :
    ((List.range 33).map (fun k => (4 * (c 3 % 3 ^ k)) / 3 ^ k) = [0, 1, 3, 2, 0, 1, 0, 0, 2, 3, 3, 2, 3, 3, 1, 0, 0, 2, 0, 0, 2, 0, 0, 1, 1, 1, 1, 0, 2, 0, 0, 1, 0]) ∧
      ((List.range 33).map (fun k => c 3 / 3 ^ k) = [222399981598543, 74133327199514, 24711109066504, 8237036355501, 2745678785167, 915226261722, 305075420574, 101691806858, 33897268952, 11299089650, 3766363216, 1255454405, 418484801, 139494933, 46498311, 15499437, 5166479, 1722159, 574053, 191351, 63783, 21261, 7087, 2362, 787, 262, 87, 29, 9, 3, 1, 0, 0]) := by
  decide

/-- The seed of the cut `k` of world three (the table of `op114_n06c_seed_table`, `k = 1..31`; zero elsewhere).
LABEL: NEW (definition; data). -/
-- LABEL: NEW (definition; data)
def op114_n06c_seed : Nat → Nat
  | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 0 | 8 => 2 | 9 => 3 | 10 => 3 | 11 => 2 | 12 => 3
  | 13 => 3 | 14 => 1 | 15 => 0 | 16 => 0 | 17 => 2 | 18 => 0 | 19 => 0 | 20 => 2 | 21 => 0 | 22 => 0 | 23 => 1
  | 24 => 1 | 25 => 1 | 26 => 1 | 27 => 0 | 28 => 2 | 29 => 0 | 30 => 0 | 31 => 1
  | _ => 0

/-- THE SEEDS OF THE THIRTY-ONE NON-UNIFORM CUTS of world three: the bridge seed `(4 (c 3 mod 3^k)) / 3^k` of the
cut `1 ≤ k ≤ 31` is `op114_n06c_seed k`.  LABEL: NEW (kernel-decided cut by cut). -/
-- LABEL: NEW
theorem op114_n06c_seed_of_cut (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 31) :
    (4 * (c 3 % 3 ^ k)) / 3 ^ k = op114_n06c_seed k := by
  have hd : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨
      k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨
      k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The seed of every uniform cut of world three is zero.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n06c_seed_uniform (k : Nat) (hk : 32 ≤ k) : (4 * (c 3 % 3 ^ k)) / 3 ^ k = 0 := by
  have hu : 4 * c 3 < 3 ^ k := (op114_n06c_uniform_iff k).2 hk
  have hcs : c 3 < 3 ^ k := by omega
  rw [Nat.mod_eq_of_lt hcs]
  exact Nat.div_eq_of_lt hu

/-! ## §1 The twist of world three and the leaving tables of the classes `m · 4^27` -/

/-- THE TWIST OF WORLD THREE (instance of N03D's `op114_n03d_tree_twist` at `s = 3`): on a uniform chart `(3, k)`,
for `t ≤ k + 3` the orbit is bad at the indices `≤ t` exactly when the twisted class `m · 4^27 = m · 18014398509481984`
is gate-free on the odometer tree at scale `t`.  LABEL: NEW (instance; bridge). -/
-- LABEL: NEW (instance)
theorem op114_n06c_twist (k m t : Nat) (hk : 4 * c 3 < 3 ^ k) (ht : t ≤ k + 3) :
    GSTOmegaBadPrefix 3 k m (t + 1) ↔ op114_n03d_odometer_free (m * 18014398509481984) t := by
  calc GSTOmegaBadPrefix 3 k m (t + 1) ↔ op114_n03d_odometer_free (m * 4 ^ (3 ^ 3)) t :=
        op114_n03d_tree_twist 3 k m t (by decide) hk (by omega : t ≤ 3 + k)
    _ ↔ op114_n03d_odometer_free (m * 18014398509481984) t := by rw [op114_n06c_power]

/-- The residue of the tower at scale 19: `c 19 mod 3^20` by N04C's modular recursion (the leaving table of the origins
below 27 reads the odometer `r · c 19` through this residue).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_lres_nineteen : op114_n04c_cmod 19 20 = 235352482 := by
  decide

/-- The residue of the tower at scale 20: `c 20 mod 3^21` by N04C's modular recursion (the leaving table of the origins
below 81 reads the odometer `r · c 20` through this residue).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_lres_twenty : op114_n04c_cmod 20 21 = 235352482 := by
  decide

/-- The gate flag of the twisted class `m · 4^27` on the odometer (residue `235352482` of `c 19` modulo `3^20` and of
`c 20` modulo `3^21`).  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n06c_tgate (m j : Nat) : Bool :=
  decide (gstDigit (m * 18014398509481984 * 235352482) j = 2 ∧
    (gstCarry (m * 18014398509481984 * 235352482) j = 0 ∨ gstCarry (m * 18014398509481984 * 235352482) j = 3))

/-- The leaving flag of the twisted class at scale 19: a gate at a row `≤ 19`, in two blocks of ten rows.
LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n06c_leaveB (m : Nat) : Bool :=
  ((List.range 10).any (fun j => op114_n06c_tgate m j) ||
    (List.range 10).any (fun j => op114_n06c_tgate m (j + 10)))

/-- The leaving flag of the twisted class at scale 20: a gate at a row `≤ 20`, in blocks of ten and eleven rows.
LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n06c_leaveC (m : Nat) : Bool :=
  ((List.range 10).any (fun j => op114_n06c_tgate m j) ||
    (List.range 11).any (fun j => op114_n06c_tgate m (j + 10)))

/-- The leaving flag at scale 19 decides the exit of the twisted class from the odometer tree at scale 19.
LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n06c_leaveB_iff (m : Nat) :
    op114_n06c_leaveB m = true ↔ ∃ j, j < 20 ∧ op114_n06c_tgate m j = true := by
  unfold op114_n06c_leaveB
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro (⟨j, hj, ht⟩ | ⟨j, hj, ht⟩)
    · have hj' : j < 10 := List.mem_range.1 hj
      exact ⟨j, by omega, ht⟩
    · have hj' : j < 10 := List.mem_range.1 hj
      exact ⟨j + 10, by omega, ht⟩
  · rintro ⟨j, hj, ht⟩
    rcases Nat.lt_or_ge j 10 with hlt | hge
    · exact Or.inl ⟨j, List.mem_range.2 (by omega), ht⟩
    · refine Or.inr ⟨j - 10, List.mem_range.2 (by omega), ?_⟩
      have hje : j - 10 + 10 = j := Nat.sub_add_cancel hge
      rw [hje]
      exact ht

/-- The leaving flag at scale 20 decides the exit of the twisted class from the odometer tree at scale 20.
LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n06c_leaveC_iff (m : Nat) :
    op114_n06c_leaveC m = true ↔ ∃ j, j < 21 ∧ op114_n06c_tgate m j = true := by
  unfold op114_n06c_leaveC
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro (⟨j, hj, ht⟩ | ⟨j, hj, ht⟩)
    · have hj' : j < 10 := List.mem_range.1 hj
      exact ⟨j, by omega, ht⟩
    · have hj' : j < 11 := List.mem_range.1 hj
      exact ⟨j + 10, by omega, ht⟩
  · rintro ⟨j, hj, ht⟩
    rcases Nat.lt_or_ge j 10 with hlt | hge
    · exact Or.inl ⟨j, List.mem_range.2 (by omega), ht⟩
    · refine Or.inr ⟨j - 10, List.mem_range.2 (by omega), ?_⟩
      have hje : j - 10 + 10 = j := Nat.sub_add_cancel hge
      rw [hje]
      exact ht

/-- THE LEAVING TABLE OF WORLD THREE BELOW 27: every twisted class `m · 4^27`, `1 ≤ m ≤ 26`, has a gate on the
odometer at scale 19 at a row `≤ 19` (read through the residue `c 19 mod 3^20`); the origins `1..26` in two blocks of
thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_leave_table :
    (List.range 13).all (fun i => (op114_n06c_leaveB (i + 1) && op114_n06c_leaveB (i + 14))) = true := by
  decide

/-- THE LEAVING TABLE OF WORLD THREE BELOW 81: every twisted class `m · 4^27`, `1 ≤ m ≤ 80`, has a gate on the
odometer at scale 20 at a row `≤ 20` (read through the residue `c 20 mod 3^21`); the origins `1..80` in four blocks of
twenty.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_leave_table_81 :
    (List.range 20).all (fun i =>
      (op114_n06c_leaveC (i + 1) && op114_n06c_leaveC (i + 21) && op114_n06c_leaveC (i + 41) &&
        op114_n06c_leaveC (i + 61))) = true := by
  decide

/-- Every twisted class `m · 4^27`, `1 ≤ m < 27`, has left the odometer tree by scale 19 (its odometer with `c 19`
has a gate at a row `≤ 19`).  LABEL: NEW (`op114_n06c_leave_table` × `op114_n04c_cmod_eq` × N03D
`op114_n03d_aux_gf_congr`). -/
-- LABEL: NEW
theorem op114_n06c_leave (m : Nat) (hm1 : 1 ≤ m) (hm : m < 27) :
    ¬ op114_n03d_odometer_free (m * 18014398509481984) 19 := by
  obtain ⟨q, i, hi, hq, hqi⟩ : ∃ q i, i < 13 ∧ q ≤ 1 ∧ m - 1 = 13 * q + i :=
    ⟨(m - 1) / 13, (m - 1) % 13, Nat.mod_lt _ (by decide : 0 < 13), by omega, by omega⟩
  have hall' := (List.all_eq_true).1 op114_n06c_leave_table i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true] at hall'
  obtain ⟨h1, h2⟩ := hall'
  have hB : op114_n06c_leaveB m = true := by
    have hq' : q = 0 ∨ q = 1 := by omega
    rcases hq' with rfl | rfl
    · have hm' : m = i + 1 := by omega
      rw [hm']
      exact h1
    · have hm' : m = i + 14 := by omega
      rw [hm']
      exact h2
  obtain ⟨j, hj, ht⟩ := (op114_n06c_leaveB_iff m).1 hB
  unfold op114_n06c_tgate at ht
  have hgate : gstDigit (m * 18014398509481984 * 235352482) j = 2 ∧
      (gstCarry (m * 18014398509481984 * 235352482) j = 0 ∨ gstCarry (m * 18014398509481984 * 235352482) j = 3) :=
    decide_eq_true_iff.1 ht
  intro hfree
  unfold op114_n03d_odometer_free at hfree
  have hres : op114_n04c_cmod 19 20 % 3 ^ 20 = c 19 % 3 ^ 20 := by
    rw [op114_n04c_cmod_eq]
    exact Nat.mod_mod _ _
  have hcongr : (m * 18014398509481984 * c 19) % 3 ^ 20 = (m * 18014398509481984 * 235352482) % 3 ^ 20 := by
    have h1 : (m * 18014398509481984 * c 19) % 3 ^ 20 = (m * 18014398509481984 * op114_n04c_cmod 19 20) % 3 ^ 20 :=
      (Nat.ModEq.mul (Nat.ModEq.refl (m * 18014398509481984)) hres).symm
    rw [op114_n06c_lres_nineteen] at h1
    exact h1
  exact (op114_n03d_aux_gf_congr _ _ _ hcongr).1 hfree j hj hgate

/-- Every twisted class `m · 4^27`, `1 ≤ m < 81`, has left the odometer tree by scale 20 (its odometer with `c 20`
has a gate at a row `≤ 20`).  LABEL: NEW (`op114_n06c_leave_table_81` × `op114_n04c_cmod_eq` × N03D
`op114_n03d_aux_gf_congr`). -/
-- LABEL: NEW
theorem op114_n06c_leave_81 (m : Nat) (hm1 : 1 ≤ m) (hm : m < 81) :
    ¬ op114_n03d_odometer_free (m * 18014398509481984) 20 := by
  obtain ⟨q, i, hi, hq, hqi⟩ : ∃ q i, i < 20 ∧ q ≤ 3 ∧ m - 1 = 20 * q + i :=
    ⟨(m - 1) / 20, (m - 1) % 20, Nat.mod_lt _ (by decide : 0 < 20), by omega, by omega⟩
  have hall' := (List.all_eq_true).1 op114_n06c_leave_table_81 i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true] at hall'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hall'
  have hB : op114_n06c_leaveC m = true := by
    have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases hq' with rfl | rfl | rfl | rfl
    · have hm' : m = i + 1 := by omega
      rw [hm']
      exact h1
    · have hm' : m = i + 21 := by omega
      rw [hm']
      exact h2
    · have hm' : m = i + 41 := by omega
      rw [hm']
      exact h3
    · have hm' : m = i + 61 := by omega
      rw [hm']
      exact h4
  obtain ⟨j, hj, ht⟩ := (op114_n06c_leaveC_iff m).1 hB
  unfold op114_n06c_tgate at ht
  have hgate : gstDigit (m * 18014398509481984 * 235352482) j = 2 ∧
      (gstCarry (m * 18014398509481984 * 235352482) j = 0 ∨ gstCarry (m * 18014398509481984 * 235352482) j = 3) :=
    decide_eq_true_iff.1 ht
  intro hfree
  unfold op114_n03d_odometer_free at hfree
  have hres : op114_n04c_cmod 20 21 % 3 ^ 21 = c 20 % 3 ^ 21 := by
    rw [op114_n04c_cmod_eq]
    exact Nat.mod_mod _ _
  have hcongr : (m * 18014398509481984 * c 20) % 3 ^ 21 = (m * 18014398509481984 * 235352482) % 3 ^ 21 := by
    have h1 : (m * 18014398509481984 * c 20) % 3 ^ 21 = (m * 18014398509481984 * op114_n04c_cmod 20 21) % 3 ^ 21 :=
      (Nat.ModEq.mul (Nat.ModEq.refl (m * 18014398509481984)) hres).symm
    rw [op114_n06c_lres_twenty] at h1
    exact h1
  exact (op114_n03d_aux_gf_congr _ _ _ hcongr).1 hfree j hj hgate

/-- EVERY UNIFORM CHART `(3, k)` WITH `k ≥ 32` EXITS: the first block of the child reaches the leaving scale 20 of
every twisted class `m · 4^27`, `1 ≤ m < 81` (N03D's twist at `s = 3`; the uniform cut is `k ≥ 32` and `20 ≤ 3 + k`).
LABEL: NEW (N03D `op114_n03d_exit_closes` × `op114_n06c_leave_81`). -/
-- LABEL: NEW
theorem op114_n06c_exit_uniform (k m : Nat) (hk : 32 ≤ k) (hm1 : 1 ≤ m) (hm : m < 81) :
    ¬ GSTOmegaInfiniteBadTrace 3 k m ∧ GSTNavigationWitness (gstNavigationConstant 3 (1 + 3 ^ k * m)) := by
  have hu : 4 * c 3 < 3 ^ k := (op114_n06c_uniform_iff k).2 (by omega)
  apply op114_n03d_exit_closes 3 k m 20 (by decide) hu (by omega : 20 ≤ 3 + k)
  rw [op114_n06c_power]
  exact op114_n06c_leave_81 m hm1 hm

/-- For every cut `k ≥ 32` and every origin `1 ≤ m < 27` the gate index is at most the leaving scale 19 of the
twisted class.  LABEL: NEW (`op114_n06c_leave` restricted). -/
-- LABEL: NEW
theorem op114_n06c_exit_bound_uniform_27 (k m : Nat) (hk : 32 ≤ k) (hm1 : 1 ≤ m) (hm : m < 27) :
    ∃ j, j ≤ 19 ∧ GSTOmegaGatePolynomial (gstOmega 3 k m j) = 0 := by
  have hu : 4 * c 3 < 3 ^ k := (op114_n06c_uniform_iff k).2 hk
  have hleave : ¬ op114_n03d_odometer_free (m * 4 ^ (3 ^ 3)) 19 := by
    rw [op114_n06c_power]
    exact op114_n06c_leave m hm1 hm
  obtain ⟨j, hj, h0⟩ := op114_n03d_exit_below_leaving 3 k m 19 (by decide) hu (by omega : 19 ≤ 3 + k) hleave
  exact ⟨j, by omega, h0⟩

/-- For every cut `k ≥ 32` and every origin `1 ≤ m < 81` the gate index is at most the leaving scale 20 of the
twisted class.  LABEL: NEW (`op114_n06c_leave_81` restricted). -/
-- LABEL: NEW
theorem op114_n06c_exit_bound_uniform_81 (k m : Nat) (hk : 32 ≤ k) (hm1 : 1 ≤ m) (hm : m < 81) :
    ∃ j, j ≤ 20 ∧ GSTOmegaGatePolynomial (gstOmega 3 k m j) = 0 := by
  have hu : 4 * c 3 < 3 ^ k := (op114_n06c_uniform_iff k).2 hk
  have hleave : ¬ op114_n03d_odometer_free (m * 4 ^ (3 ^ 3)) 20 := by
    rw [op114_n06c_power]
    exact op114_n06c_leave_81 m hm1 hm
  obtain ⟨j, hj, h0⟩ := op114_n03d_exit_below_leaving 3 k m 20 (by decide) hu (by omega : 20 ≤ 3 + k) hleave
  exact ⟨j, by omega, h0⟩

/-! ## §2 The exit tables of the thirty-one non-uniform cuts through N03C's chart numbers on certified residues -/

/-- The exit flag at the rows `< 40` of the modular chart number of order `n` on the explicit residue `ct` (N05C's
device `op114_n05c_cellG` at the world `s = 3`), in two blocks of twenty rows.  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n06c_exitRow (ct k m n : Nat) : Bool :=
  ((List.range 20).any (fun j => op114_n05c_cellG ct 3 k m n j) ||
    (List.range 20).any (fun j => op114_n05c_cellG ct 3 k m n (j + 20)))

/-- The exit flag decides the presence of a gate cell at a row `< 40`.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n06c_exitRow_iff (ct k m n : Nat) :
    op114_n06c_exitRow ct k m n = true ↔ ∃ j, j < 40 ∧ op114_n05c_cellG ct 3 k m n j = true := by
  unfold op114_n06c_exitRow
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro (⟨j, hj, hc⟩ | ⟨j, hj, hc⟩)
    · have hj' : j < 20 := List.mem_range.1 hj
      exact ⟨j, by omega, hc⟩
    · have hj' : j < 20 := List.mem_range.1 hj
      exact ⟨j + 20, by omega, hc⟩
  · rintro ⟨j, hj, hc⟩
    rcases Nat.lt_or_ge j 20 with hlt | hge
    · exact Or.inl ⟨j, List.mem_range.2 (by omega), hc⟩
    · refine Or.inr ⟨j - 20, List.mem_range.2 (by omega), ?_⟩
      have hje : j - 20 + 20 = j := Nat.sub_add_cancel hge
      rw [hje]
      exact hc

/-- A gate cell of the modular chart number on the certified residue `ct = c (3 + k) mod 3^41` at a row `j < R ≤ 41`
below the entry row `n (k + 4)` of the order is a zero of the gate polynomial of the chart `(3, k, m)`.  LABEL: NEW
(auxiliary; N05C `op114_n05c_cellB_chartNumberG` × N03C `op114_n03c_gate_iff_cellB`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n06c_aux_gate_of_cell (ct k m n j R : Nat) (hj : j < R) (hR : R ≤ 41) (hn : R ≤ n * (k + 4))
    (hct : op114_n04c_cmod (3 + k) 41 = ct) (h : op114_n05c_cellG ct 3 k m n j = true) :
    GSTOmegaGatePolynomial (gstOmega 3 k m j) = 0 := by
  have hres : op114_n04c_cmod (3 + k) 41 % 3 ^ (j + 1) = c (3 + k) % 3 ^ (j + 1) := by
    rw [op114_n04c_cmod_eq]
    exact (op114_r6_residue_mod (c (3 + k)) 41 (j + 1) (by omega : j + 1 ≤ 41)).symm
  rw [hct] at hres
  have hcell : op114_n03c_cellB ((4 * (c 3 % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber 3 k m n) j = true := by
    rw [← op114_n05c_cellB_chartNumberG ct _ 3 k m n j hres]
    exact h
  have hnk : n * (3 + k + 1) = n * (k + 4) := by ring
  have hjn : j < n * (3 + k + 1) := by
    rw [hnk]
    exact Nat.lt_of_lt_of_le hj hn
  exact (op114_n03c_gate_iff_cellB 3 k m n j (by decide) hjn).2 hcell

/-- A decided scan table of the chart `(3, k)` over the origins `1..26` through the modular chart number of order `n`
on the residue `ct = c (3 + k) mod 3^41` (two blocks of thirteen origins): every origin `1 ≤ m < 27` has its gate at
an index `< 40`.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n06c_aux_row_of_table (ct k n : Nat) (hct : op114_n04c_cmod (3 + k) 41 = ct)
    (hn : 40 ≤ n * (k + 4))
    (hall : (List.range 13).all (fun i =>
      (op114_n06c_exitRow ct k (i + 1) n && op114_n06c_exitRow ct k (i + 14) n)) = true)
    (m : Nat) (hm1 : 1 ≤ m) (hm : m < 27) :
    ∃ j, j < 40 ∧ GSTOmegaGatePolynomial (gstOmega 3 k m j) = 0 := by
  obtain ⟨q, i, hi, hq, hqi⟩ : ∃ q i, i < 13 ∧ q ≤ 1 ∧ m - 1 = 13 * q + i :=
    ⟨(m - 1) / 13, (m - 1) % 13, Nat.mod_lt _ (by decide : 0 < 13), by omega, by omega⟩
  have hall' := (List.all_eq_true).1 hall i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true] at hall'
  obtain ⟨h1, h2⟩ := hall'
  have hrow : op114_n06c_exitRow ct k m n = true := by
    have hq' : q = 0 ∨ q = 1 := by omega
    rcases hq' with rfl | rfl
    · have hm' : m = i + 1 := by omega
      rw [hm']
      exact h1
    · have hm' : m = i + 14 := by omega
      rw [hm']
      exact h2
  obtain ⟨j, hj, hc⟩ := (op114_n06c_exitRow_iff ct k m n).1 hrow
  exact ⟨j, hj, op114_n06c_aux_gate_of_cell ct k m n j 40 hj (by decide) hn hct hc⟩

/-- A decided exit-index table of the chart `(3, k)`: a list `L` of pairs `(m, j)` covering every origin `1 ≤ m ≤ 80`
(`List.map Prod.fst L = 1, 2, …, 80`) such that for every pair the row `j` is below 41 and below the entry row
`n (k + 4)` of the order and the modular chart number of order `n` on the residue `ct = c (3 + k) mod 3^41` has a
gate cell at row `j`: every origin `1 ≤ m < 81` has its gate at an index `< 41`.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n06c_aux_row_of_pairs (ct k n : Nat) (L : List (Nat × Nat))
    (hct : op114_n04c_cmod (3 + k) 41 = ct)
    (hall : List.all L (fun p => decide (p.2 < 41) && decide (p.2 < n * (k + 4)) &&
      op114_n05c_cellG ct 3 k p.1 n p.2) = true)
    (hcover : List.map Prod.fst L = List.map (fun i => i + 1) (List.range 80))
    (m : Nat) (hm1 : 1 ≤ m) (hm : m < 81) :
    ∃ j, j < 41 ∧ GSTOmegaGatePolynomial (gstOmega 3 k m j) = 0 := by
  have hmem : m ∈ List.map Prod.fst L := by
    rw [hcover, List.mem_map]
    refine ⟨m - 1, List.mem_range.2 (by omega), ?_⟩
    show m - 1 + 1 = m
    omega
  obtain ⟨p, hp, hpf⟩ := List.mem_map.1 hmem
  have hall' := (List.all_eq_true).1 hall p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall'
  obtain ⟨hj, hnp, hcell⟩ := hall'
  have hcell' : op114_n05c_cellG ct 3 k m n p.2 = true := by
    rw [← hpf]
    exact hcell
  exact ⟨p.2, hj, op114_n06c_aux_gate_of_cell ct k m n p.2 (p.2 + 1) (by omega) (by omega) (by omega) hct hcell'⟩

/-- The residues `c (3 + k) mod 3^41` of the worlds of the cuts `k = 1..31` by N04C's modular recursion (kernel-decided;
the numerals of the exit tables).  LABEL: NEW (kernel-decided). -/

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_one : op114_n04c_cmod (3 + 1) 41 = 31125798525157995895 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_two : op114_n04c_cmod (3 + 2) 41 = 8615997271926099367 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_three : op114_n04c_cmod (3 + 3) 41 = 35551894263409770685 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_four : op114_n04c_cmod (3 + 4) 41 = 17276123020655450446 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_five : op114_n04c_cmod (3 + 5) 41 = 6942496640980281451 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_six : op114_n04c_cmod (3 + 6) 41 = 18322871965268916463 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_seven : op114_n04c_cmod (3 + 7) 41 = 10740728912049295117 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_eight : op114_n04c_cmod (3 + 8) 41 = 19872259231603680970 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_nine : op114_n04c_cmod (3 + 9) 41 = 26998887857782960501 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_ten : op114_n04c_cmod (3 + 10) 41 = 34123135821703912069 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_eleven : op114_n04c_cmod (3 + 11) 41 = 17702203566005253511 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_twelve : op114_n04c_cmod (3 + 12) 41 = 29499281620634308912 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_thirteen : op114_n04c_cmod (3 + 13) 41 = 30861447145314172342 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_fourteen : op114_n04c_cmod (3 + 14) 41 = 20470296983854328899 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_fifteen : op114_n04c_cmod (3 + 15) 41 = 4890011388663040585 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_sixteen : op114_n04c_cmod (3 + 16) 41 = 25541645851441780972 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_seventeen : op114_n04c_cmod (3 + 17) 41 = 1042039308706508437 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_eighteen : op114_n04c_cmod (3 + 18) 41 = 24804543352956121240 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_nineteen : op114_n04c_cmod (3 + 19) 41 = 23146062731363386843 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_twenty : op114_n04c_cmod (3 + 20) 41 = 18170620866585183652 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_twentyone : op114_n04c_cmod (3 + 21) 41 = 3244295272250574079 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_twentytwo : op114_n04c_cmod (3 + 22) 41 = 31411311243588318166 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_twentythree : op114_n04c_cmod (3 + 23) 41 = 6493370026089191218 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_twentyfour : op114_n04c_cmod (3 + 24) 41 = 4685539127933383180 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_twentyfive : op114_n04c_cmod (3 + 25) 41 = 35735042810636745469 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_twentysix : op114_n04c_cmod (3 + 26) 41 = 19464564727234473127 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_twentyseven : op114_n04c_cmod (3 + 27) 41 = 7126126854198442504 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_twentyeight : op114_n04c_cmod (3 + 28) 41 = 6583809612261137038 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_twentynine : op114_n04c_cmod (3 + 29) 41 = 4956857886449220640 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_thirty : op114_n04c_cmod (3 + 30) 41 = 76002709013471446 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n06c_cres_thirtyone : op114_n04c_cmod (3 + 31) 41 = 21906433553877010267 := by decide

/-- EXIT TABLE (scan) of the chart (3,1) (seed 1, seed tail 74133327199514): chart number of order 8, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_one :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 31125798525157995895 1 (i + 1) 8 && op114_n06c_exitRow 31125798525157995895 1 (i + 14) 8)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,2) (seed 3, seed tail 24711109066504): chart number of order 7, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_two :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 8615997271926099367 2 (i + 1) 7 && op114_n06c_exitRow 8615997271926099367 2 (i + 14) 7)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,3) (seed 2, seed tail 8237036355501): chart number of order 6, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_three :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 35551894263409770685 3 (i + 1) 6 && op114_n06c_exitRow 35551894263409770685 3 (i + 14) 6)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,4) (seed 0, seed tail 2745678785167): chart number of order 5, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_four :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 17276123020655450446 4 (i + 1) 5 && op114_n06c_exitRow 17276123020655450446 4 (i + 14) 5)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,5) (seed 1, seed tail 915226261722): chart number of order 5, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_five :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 6942496640980281451 5 (i + 1) 5 && op114_n06c_exitRow 6942496640980281451 5 (i + 14) 5)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,6) (seed 0, seed tail 305075420574): chart number of order 4, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_six :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 18322871965268916463 6 (i + 1) 4 && op114_n06c_exitRow 18322871965268916463 6 (i + 14) 4)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,7) (seed 0, seed tail 101691806858): chart number of order 4, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_seven :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 10740728912049295117 7 (i + 1) 4 && op114_n06c_exitRow 10740728912049295117 7 (i + 14) 4)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,8) (seed 2, seed tail 33897268952): chart number of order 4, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_eight :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 19872259231603680970 8 (i + 1) 4 && op114_n06c_exitRow 19872259231603680970 8 (i + 14) 4)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,9) (seed 3, seed tail 11299089650): chart number of order 4, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_nine :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 26998887857782960501 9 (i + 1) 4 && op114_n06c_exitRow 26998887857782960501 9 (i + 14) 4)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,10) (seed 3, seed tail 3766363216): chart number of order 3, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_ten :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 34123135821703912069 10 (i + 1) 3 && op114_n06c_exitRow 34123135821703912069 10 (i + 14) 3)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,11) (seed 2, seed tail 1255454405): chart number of order 3, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_eleven :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 17702203566005253511 11 (i + 1) 3 && op114_n06c_exitRow 17702203566005253511 11 (i + 14) 3)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,12) (seed 3, seed tail 418484801): chart number of order 3, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_twelve :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 29499281620634308912 12 (i + 1) 3 && op114_n06c_exitRow 29499281620634308912 12 (i + 14) 3)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,13) (seed 3, seed tail 139494933): chart number of order 3, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_thirteen :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 30861447145314172342 13 (i + 1) 3 && op114_n06c_exitRow 30861447145314172342 13 (i + 14) 3)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,14) (seed 1, seed tail 46498311): chart number of order 3, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_fourteen :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 20470296983854328899 14 (i + 1) 3 && op114_n06c_exitRow 20470296983854328899 14 (i + 14) 3)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,15) (seed 0, seed tail 15499437): chart number of order 3, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_fifteen :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 4890011388663040585 15 (i + 1) 3 && op114_n06c_exitRow 4890011388663040585 15 (i + 14) 3)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,16) (seed 0, seed tail 5166479): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_sixteen :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 25541645851441780972 16 (i + 1) 2 && op114_n06c_exitRow 25541645851441780972 16 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,17) (seed 2, seed tail 1722159): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_seventeen :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 1042039308706508437 17 (i + 1) 2 && op114_n06c_exitRow 1042039308706508437 17 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,18) (seed 0, seed tail 574053): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_eighteen :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 24804543352956121240 18 (i + 1) 2 && op114_n06c_exitRow 24804543352956121240 18 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,19) (seed 0, seed tail 191351): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_nineteen :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 23146062731363386843 19 (i + 1) 2 && op114_n06c_exitRow 23146062731363386843 19 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,20) (seed 2, seed tail 63783): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_twenty :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 18170620866585183652 20 (i + 1) 2 && op114_n06c_exitRow 18170620866585183652 20 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,21) (seed 0, seed tail 21261): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_twentyone :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 3244295272250574079 21 (i + 1) 2 && op114_n06c_exitRow 3244295272250574079 21 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,22) (seed 0, seed tail 7087): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_twentytwo :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 31411311243588318166 22 (i + 1) 2 && op114_n06c_exitRow 31411311243588318166 22 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,23) (seed 1, seed tail 2362): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_twentythree :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 6493370026089191218 23 (i + 1) 2 && op114_n06c_exitRow 6493370026089191218 23 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,24) (seed 1, seed tail 787): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_twentyfour :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 4685539127933383180 24 (i + 1) 2 && op114_n06c_exitRow 4685539127933383180 24 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,25) (seed 1, seed tail 262): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_twentyfive :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 35735042810636745469 25 (i + 1) 2 && op114_n06c_exitRow 35735042810636745469 25 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,26) (seed 1, seed tail 87): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_twentysix :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 19464564727234473127 26 (i + 1) 2 && op114_n06c_exitRow 19464564727234473127 26 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,27) (seed 0, seed tail 29): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_twentyseven :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 7126126854198442504 27 (i + 1) 2 && op114_n06c_exitRow 7126126854198442504 27 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,28) (seed 2, seed tail 9): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_twentyeight :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 6583809612261137038 28 (i + 1) 2 && op114_n06c_exitRow 6583809612261137038 28 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,29) (seed 0, seed tail 3): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_twentynine :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 4956857886449220640 29 (i + 1) 2 && op114_n06c_exitRow 4956857886449220640 29 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,30) (seed 0, seed tail 1): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_thirty :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 76002709013471446 30 (i + 1) 2 && op114_n06c_exitRow 76002709013471446 30 (i + 14) 2)) = true := by
  decide

/-- EXIT TABLE (scan) of the chart (3,31) (seed 1, seed tail 0): chart number of order 2, rows `< 40`,
origins `1..26` in two blocks of thirteen.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_table_thirtyone :
    (List.range 13).all (fun i =>
      (op114_n06c_exitRow 21906433553877010267 31 (i + 1) 2 && op114_n06c_exitRow 21906433553877010267 31 (i + 14) 2)) = true := by
  decide

/-- THE EXIT-INDEX TABLES OF THE THIRTY-ONE NON-UNIFORM CUTS OF WORLD THREE: for `k = 1..31` the list of the
pairs `(m, j(m))`, `m = 1..80`, with the first-exit index `j(m)` of the origin `m` in the chart `(3, k)` (by
calculation); the rows are `< 41`, the largest is 40 (`k = 4`, `m = 60`).  LABEL: NEW (definition; data). -/
-- LABEL: NEW (definition; data)
def op114_n06c_P : Nat → List (Nat × Nat)
  | 1 => [
      (1, 6), (2, 8), (3, 1), (4, 1), (5, 12), (6, 13), (7, 9), (8, 2),
      (9, 4), (10, 7), (11, 2), (12, 1), (13, 1), (14, 5), (15, 10), (16, 2),
      (17, 9), (18, 3), (19, 11), (20, 11), (21, 1), (22, 1), (23, 3), (24, 4),
      (25, 7), (26, 5), (27, 3), (28, 3), (29, 8), (30, 1), (31, 1), (32, 3),
      (33, 3), (34, 12), (35, 2), (36, 6), (37, 3), (38, 2), (39, 1), (40, 1),
      (41, 15), (42, 3), (43, 2), (44, 13), (45, 7), (46, 7), (47, 3), (48, 1),
      (49, 1), (50, 11), (51, 6), (52, 3), (53, 12), (54, 4), (55, 9), (56, 8),
      (57, 1), (58, 1), (59, 5), (60, 9), (61, 9), (62, 2), (63, 11), (64, 11),
      (65, 2), (66, 1), (67, 1), (68, 12), (69, 4), (70, 2), (71, 5), (72, 7),
      (73, 4), (74, 6), (75, 1), (76, 1), (77, 6), (78, 6), (79, 8), (80, 6)]
  | 2 => [
      (1, 0), (2, 12), (3, 3), (4, 0), (5, 9), (6, 2), (7, 0), (8, 3),
      (9, 2), (10, 0), (11, 2), (12, 5), (13, 0), (14, 2), (15, 6), (16, 0),
      (17, 5), (18, 3), (19, 0), (20, 8), (21, 10), (22, 0), (23, 3), (24, 6),
      (25, 0), (26, 5), (27, 9), (28, 0), (29, 4), (30, 10), (31, 0), (32, 6),
      (33, 2), (34, 0), (35, 19), (36, 2), (37, 0), (38, 2), (39, 11), (40, 0),
      (41, 2), (42, 7), (43, 0), (44, 4), (45, 5), (46, 0), (47, 10), (48, 5),
      (49, 0), (50, 12), (51, 6), (52, 0), (53, 7), (54, 11), (55, 0), (56, 4),
      (57, 5), (58, 0), (59, 4), (60, 2), (61, 0), (62, 5), (63, 2), (64, 0),
      (65, 2), (66, 6), (67, 0), (68, 2), (69, 16), (70, 0), (71, 4), (72, 8),
      (73, 0), (74, 4), (75, 3), (76, 0), (77, 12), (78, 13), (79, 0), (80, 3)]
  | 3 => [
      (1, 2), (2, 1), (3, 1), (4, 4), (5, 5), (6, 2), (7, 9), (8, 5),
      (9, 8), (10, 9), (11, 1), (12, 1), (13, 10), (14, 6), (15, 4), (16, 4),
      (17, 5), (18, 10), (19, 4), (20, 1), (21, 1), (22, 5), (23, 15), (24, 7),
      (25, 2), (26, 12), (27, 7), (28, 2), (29, 1), (30, 1), (31, 4), (32, 15),
      (33, 2), (34, 4), (35, 3), (36, 5), (37, 21), (38, 1), (39, 1), (40, 3),
      (41, 7), (42, 6), (43, 6), (44, 3), (45, 3), (46, 4), (47, 1), (48, 1),
      (49, 3), (50, 3), (51, 10), (52, 2), (53, 5), (54, 3), (55, 2), (56, 1),
      (57, 1), (58, 8), (59, 3), (60, 2), (61, 4), (62, 5), (63, 10), (64, 3),
      (65, 1), (66, 1), (67, 5), (68, 8), (69, 3), (70, 6), (71, 6), (72, 9),
      (73, 11), (74, 1), (75, 1), (76, 4), (77, 8), (78, 18), (79, 2), (80, 4)]
  | 4 => [
      (1, 0), (2, 1), (3, 7), (4, 0), (5, 3), (6, 9), (7, 0), (8, 6),
      (9, 6), (10, 0), (11, 1), (12, 4), (13, 0), (14, 5), (15, 2), (16, 0),
      (17, 9), (18, 2), (19, 0), (20, 1), (21, 9), (22, 0), (23, 2), (24, 8),
      (25, 0), (26, 17), (27, 4), (28, 0), (29, 1), (30, 7), (31, 0), (32, 7),
      (33, 5), (34, 0), (35, 7), (36, 6), (37, 0), (38, 1), (39, 8), (40, 0),
      (41, 17), (42, 2), (43, 0), (44, 15), (45, 2), (46, 0), (47, 1), (48, 14),
      (49, 0), (50, 2), (51, 6), (52, 0), (53, 11), (54, 8), (55, 0), (56, 1),
      (57, 3), (58, 0), (59, 5), (60, 40), (61, 0), (62, 3), (63, 24), (64, 0),
      (65, 1), (66, 3), (67, 0), (68, 11), (69, 2), (70, 0), (71, 3), (72, 2),
      (73, 0), (74, 1), (75, 14), (76, 0), (77, 2), (78, 5), (79, 0), (80, 14)]
  | 5 => [
      (1, 6), (2, 8), (3, 5), (4, 3), (5, 1), (6, 1), (7, 8), (8, 7),
      (9, 3), (10, 6), (11, 4), (12, 5), (13, 7), (14, 1), (15, 1), (16, 13),
      (17, 5), (18, 7), (19, 2), (20, 39), (21, 23), (22, 2), (23, 1), (24, 1),
      (25, 13), (26, 4), (27, 2), (28, 15), (29, 5), (30, 4), (31, 5), (32, 1),
      (33, 1), (34, 5), (35, 11), (36, 11), (37, 6), (38, 6), (39, 9), (40, 14),
      (41, 1), (42, 1), (43, 5), (44, 9), (45, 4), (46, 2), (47, 7), (48, 5),
      (49, 2), (50, 1), (51, 1), (52, 6), (53, 14), (54, 2), (55, 7), (56, 3),
      (57, 4), (58, 20), (59, 1), (60, 1), (61, 3), (62, 5), (63, 21), (64, 10),
      (65, 3), (66, 3), (67, 12), (68, 1), (69, 1), (70, 3), (71, 3), (72, 4),
      (73, 2), (74, 5), (75, 3), (76, 2), (77, 1), (78, 1), (79, 5), (80, 3)]
  | 6 => [
      (1, 4), (2, 0), (3, 2), (4, 4), (5, 0), (6, 6), (7, 22), (8, 0),
      (9, 1), (10, 3), (11, 0), (12, 10), (13, 8), (14, 0), (15, 3), (16, 4),
      (17, 0), (18, 1), (19, 3), (20, 0), (21, 20), (22, 2), (23, 0), (24, 3),
      (25, 2), (26, 0), (27, 1), (28, 6), (29, 0), (30, 2), (31, 4), (32, 0),
      (33, 7), (34, 3), (35, 0), (36, 1), (37, 13), (38, 0), (39, 3), (40, 9),
      (41, 0), (42, 6), (43, 6), (44, 0), (45, 1), (46, 4), (47, 0), (48, 5),
      (49, 2), (50, 0), (51, 7), (52, 2), (53, 0), (54, 1), (55, 9), (56, 0),
      (57, 2), (58, 19), (59, 0), (60, 11), (61, 4), (62, 0), (63, 1), (64, 14),
      (65, 0), (66, 11), (67, 5), (68, 0), (69, 11), (70, 6), (71, 0), (72, 1),
      (73, 10), (74, 0), (75, 7), (76, 2), (77, 0), (78, 7), (79, 2), (80, 0)]
  | 7 => [
      (1, 1), (2, 5), (3, 0), (4, 9), (5, 2), (6, 0), (7, 19), (8, 2),
      (9, 0), (10, 1), (11, 6), (12, 0), (13, 2), (14, 5), (15, 0), (16, 4),
      (17, 6), (18, 0), (19, 1), (20, 10), (21, 0), (22, 10), (23, 10), (24, 0),
      (25, 6), (26, 6), (27, 0), (28, 1), (29, 16), (30, 0), (31, 4), (32, 2),
      (33, 0), (34, 9), (35, 2), (36, 0), (37, 1), (38, 7), (39, 0), (40, 2),
      (41, 13), (42, 0), (43, 4), (44, 13), (45, 0), (46, 1), (47, 3), (48, 0),
      (49, 9), (50, 5), (51, 0), (52, 3), (53, 6), (54, 0), (55, 1), (56, 3),
      (57, 0), (58, 4), (59, 2), (60, 0), (61, 3), (62, 2), (63, 0), (64, 1),
      (65, 8), (66, 0), (67, 2), (68, 6), (69, 0), (70, 8), (71, 3), (72, 0),
      (73, 1), (74, 8), (75, 0), (76, 3), (77, 4), (78, 0), (79, 8), (80, 7)]
  | 8 => [
      (1, 1), (2, 6), (3, 11), (4, 3), (5, 8), (6, 11), (7, 9), (8, 20),
      (9, 1), (10, 1), (11, 4), (12, 12), (13, 5), (14, 2), (15, 4), (16, 6),
      (17, 2), (18, 1), (19, 1), (20, 7), (21, 12), (22, 2), (23, 7), (24, 6),
      (25, 6), (26, 4), (27, 1), (28, 1), (29, 10), (30, 4), (31, 22), (32, 5),
      (33, 7), (34, 13), (35, 26), (36, 1), (37, 1), (38, 6), (39, 6), (40, 10),
      (41, 2), (42, 4), (43, 11), (44, 2), (45, 1), (46, 1), (47, 17), (48, 17),
      (49, 2), (50, 17), (51, 3), (52, 6), (53, 6), (54, 1), (55, 1), (56, 3),
      (57, 4), (58, 5), (59, 19), (60, 3), (61, 3), (62, 7), (63, 1), (64, 1),
      (65, 3), (66, 3), (67, 6), (68, 2), (69, 12), (70, 3), (71, 2), (72, 1),
      (73, 1), (74, 10), (75, 3), (76, 2), (77, 5), (78, 25), (79, 11), (80, 3)]
  | 9 => [
      (1, 10), (2, 10), (3, 0), (4, 11), (5, 3), (6, 0), (7, 11), (8, 5),
      (9, 0), (10, 3), (11, 6), (12, 0), (13, 5), (14, 3), (15, 0), (16, 16),
      (17, 2), (18, 0), (19, 3), (20, 2), (21, 0), (22, 2), (23, 11), (24, 0),
      (25, 2), (26, 24), (27, 0), (28, 9), (29, 3), (30, 0), (31, 12), (32, 7),
      (33, 0), (34, 3), (35, 14), (36, 0), (37, 7), (38, 12), (39, 0), (40, 4),
      (41, 5), (42, 0), (43, 9), (44, 2), (45, 0), (46, 10), (47, 2), (48, 0),
      (49, 2), (50, 11), (51, 0), (52, 2), (53, 5), (54, 0), (55, 4), (56, 10),
      (57, 0), (58, 5), (59, 8), (60, 0), (61, 6), (62, 6), (63, 0), (64, 8),
      (65, 13), (66, 0), (67, 4), (68, 8), (69, 0), (70, 4), (71, 2), (72, 0),
      (73, 8), (74, 2), (75, 0), (76, 2), (77, 12), (78, 0), (79, 2), (80, 18)]
  | 10 => [
      (1, 0), (2, 3), (3, 2), (4, 0), (5, 2), (6, 12), (7, 0), (8, 2),
      (9, 4), (10, 0), (11, 5), (12, 3), (13, 0), (14, 6), (15, 9), (16, 0),
      (17, 3), (18, 7), (19, 0), (20, 10), (21, 7), (22, 0), (23, 6), (24, 4),
      (25, 0), (26, 7), (27, 2), (28, 0), (29, 17), (30, 2), (31, 0), (32, 2),
      (33, 10), (34, 0), (35, 2), (36, 6), (37, 0), (38, 11), (39, 4), (40, 0),
      (41, 11), (42, 5), (43, 0), (44, 5), (45, 9), (46, 0), (47, 5), (48, 13),
      (49, 0), (50, 6), (51, 6), (52, 0), (53, 27), (54, 2), (55, 0), (56, 5),
      (57, 2), (58, 0), (59, 2), (60, 7), (61, 0), (62, 2), (63, 7), (64, 0),
      (65, 6), (66, 10), (67, 0), (68, 7), (69, 3), (70, 0), (71, 11), (72, 16),
      (73, 0), (74, 3), (75, 5), (76, 0), (77, 10), (78, 3), (79, 0), (80, 8)]
  | 11 => [
      (1, 1), (2, 11), (3, 3), (4, 2), (5, 8), (6, 6), (7, 6), (8, 3),
      (9, 1), (10, 1), (11, 9), (12, 5), (13, 3), (14, 4), (15, 8), (16, 12),
      (17, 5), (18, 1), (19, 1), (20, 6), (21, 6), (22, 9), (23, 2), (24, 15),
      (25, 4), (26, 2), (27, 1), (28, 1), (29, 4), (30, 7), (31, 2), (32, 11),
      (33, 7), (34, 6), (35, 6), (36, 1), (37, 1), (38, 7), (39, 10), (40, 4),
      (41, 4), (42, 11), (43, 5), (44, 4), (45, 1), (46, 1), (47, 16), (48, 5),
      (49, 6), (50, 2), (51, 11), (52, 9), (53, 2), (54, 1), (55, 1), (56, 4),
      (57, 5), (58, 2), (59, 4), (60, 3), (61, 24), (62, 5), (63, 1), (64, 1),
      (65, 3), (66, 14), (67, 7), (68, 9), (69, 3), (70, 3), (71, 4), (72, 1),
      (73, 1), (74, 3), (75, 3), (76, 5), (77, 2), (78, 11), (79, 3), (80, 2)]
  | 12 => [
      (1, 2), (2, 5), (3, 0), (4, 4), (5, 7), (6, 0), (7, 5), (8, 14),
      (9, 0), (10, 6), (11, 6), (12, 0), (13, 9), (14, 10), (15, 0), (16, 4),
      (17, 10), (18, 0), (19, 4), (20, 2), (21, 0), (22, 13), (23, 2), (24, 0),
      (25, 2), (26, 10), (27, 0), (28, 2), (29, 7), (30, 0), (31, 4), (32, 7),
      (33, 0), (34, 4), (35, 3), (36, 0), (37, 7), (38, 5), (39, 0), (40, 3),
      (41, 22), (42, 0), (43, 9), (44, 3), (45, 0), (46, 4), (47, 2), (48, 0),
      (49, 3), (50, 2), (51, 0), (52, 2), (53, 6), (54, 0), (55, 2), (56, 15),
      (57, 0), (58, 8), (59, 3), (60, 0), (61, 4), (62, 10), (63, 0), (64, 3),
      (65, 4), (66, 0), (67, 6), (68, 8), (69, 0), (70, 9), (71, 7), (72, 0),
      (73, 8), (74, 2), (75, 0), (76, 4), (77, 2), (78, 0), (79, 2), (80, 4)]
  | 13 => [
      (1, 19), (2, 0), (3, 8), (4, 15), (5, 0), (6, 13), (7, 4), (8, 0),
      (9, 9), (10, 2), (11, 0), (12, 10), (13, 2), (14, 0), (15, 2), (16, 15),
      (17, 0), (18, 2), (19, 17), (20, 0), (21, 7), (22, 4), (23, 0), (24, 9),
      (25, 5), (26, 0), (27, 5), (28, 6), (29, 0), (30, 5), (31, 7), (32, 0),
      (33, 11), (34, 13), (35, 0), (36, 6), (37, 2), (38, 0), (39, 5), (40, 2),
      (41, 0), (42, 2), (43, 16), (44, 0), (45, 2), (46, 19), (47, 0), (48, 20),
      (49, 21), (50, 0), (51, 6), (52, 3), (53, 0), (54, 9), (55, 7), (56, 0),
      (57, 3), (58, 5), (59, 0), (60, 7), (61, 3), (62, 0), (63, 7), (64, 2),
      (65, 0), (66, 3), (67, 2), (68, 0), (69, 2), (70, 5), (71, 0), (72, 2),
      (73, 7), (74, 0), (75, 5), (76, 3), (77, 0), (78, 6), (79, 6), (80, 0)]
  | 14 => [
      (1, 7), (2, 12), (3, 8), (4, 9), (5, 1), (6, 1), (7, 6), (8, 8),
      (9, 4), (10, 4), (11, 10), (12, 5), (13, 4), (14, 1), (15, 1), (16, 19),
      (17, 5), (18, 8), (19, 2), (20, 6), (21, 6), (22, 2), (23, 1), (24, 1),
      (25, 4), (26, 5), (27, 2), (28, 4), (29, 3), (30, 7), (31, 5), (32, 1),
      (33, 1), (34, 3), (35, 6), (36, 15), (37, 8), (38, 3), (39, 3), (40, 4),
      (41, 1), (42, 1), (43, 3), (44, 3), (45, 5), (46, 2), (47, 8), (48, 3),
      (49, 2), (50, 1), (51, 1), (52, 8), (53, 3), (54, 2), (55, 4), (56, 10),
      (57, 5), (58, 3), (59, 1), (60, 1), (61, 17), (62, 5), (63, 3), (64, 9),
      (65, 10), (66, 10), (67, 7), (68, 1), (69, 1), (70, 4), (71, 5), (72, 7),
      (73, 2), (74, 4), (75, 7), (76, 2), (77, 1), (78, 1), (79, 9), (80, 7)]
  | 15 => [
      (1, 7), (2, 0), (3, 3), (4, 4), (5, 0), (6, 7), (7, 5), (8, 0),
      (9, 1), (10, 6), (11, 0), (12, 14), (13, 2), (14, 0), (15, 4), (16, 2),
      (17, 0), (18, 1), (19, 4), (20, 0), (21, 2), (22, 9), (23, 0), (24, 6),
      (25, 6), (26, 0), (27, 1), (28, 12), (29, 0), (30, 4), (31, 4), (32, 0),
      (33, 5), (34, 4), (35, 0), (36, 1), (37, 9), (38, 0), (39, 6), (40, 2),
      (41, 0), (42, 13), (43, 2), (44, 0), (45, 1), (46, 4), (47, 0), (48, 2),
      (49, 4), (50, 0), (51, 7), (52, 5), (53, 0), (54, 1), (55, 3), (56, 0),
      (57, 18), (58, 8), (59, 0), (60, 3), (61, 4), (62, 0), (63, 1), (64, 3),
      (65, 0), (66, 5), (67, 2), (68, 0), (69, 3), (70, 2), (71, 0), (72, 1),
      (73, 8), (74, 0), (75, 2), (76, 4), (77, 0), (78, 5), (79, 3), (80, 0)]
  | 16 => [
      (1, 2), (2, 6), (3, 0), (4, 13), (5, 3), (6, 0), (7, 1), (8, 5),
      (9, 0), (10, 3), (11, 4), (12, 0), (13, 5), (14, 12), (15, 0), (16, 1),
      (17, 6), (18, 0), (19, 17), (20, 2), (21, 0), (22, 4), (23, 2), (24, 0),
      (25, 1), (26, 4), (27, 0), (28, 2), (29, 7), (30, 0), (31, 6), (32, 13),
      (33, 0), (34, 1), (35, 10), (36, 0), (37, 4), (38, 4), (39, 0), (40, 11),
      (41, 4), (42, 0), (43, 1), (44, 5), (45, 0), (46, 11), (47, 2), (48, 0),
      (49, 9), (50, 2), (51, 0), (52, 1), (53, 4), (54, 0), (55, 2), (56, 4),
      (57, 0), (58, 5), (59, 6), (60, 0), (61, 1), (62, 3), (63, 0), (64, 9),
      (65, 13), (66, 0), (67, 3), (68, 4), (69, 0), (70, 1), (71, 3), (72, 0),
      (73, 6), (74, 2), (75, 0), (76, 3), (77, 2), (78, 0), (79, 1), (80, 10)]
  | 17 => [
      (1, 5), (2, 7), (3, 20), (4, 11), (5, 1), (6, 1), (7, 6), (8, 6),
      (9, 4), (10, 4), (11, 8), (12, 9), (13, 4), (14, 1), (15, 1), (16, 8),
      (17, 11), (18, 13), (19, 2), (20, 11), (21, 6), (22, 2), (23, 1), (24, 1),
      (25, 4), (26, 7), (27, 2), (28, 4), (29, 3), (30, 17), (31, 7), (32, 1),
      (33, 1), (34, 3), (35, 6), (36, 6), (37, 16), (38, 3), (39, 3), (40, 4),
      (41, 1), (42, 1), (43, 3), (44, 3), (45, 10), (46, 2), (47, 11), (48, 3),
      (49, 2), (50, 1), (51, 1), (52, 17), (53, 3), (54, 2), (55, 4), (56, 10),
      (57, 9), (58, 3), (59, 1), (60, 1), (61, 14), (62, 15), (63, 3), (64, 6),
      (65, 17), (66, 11), (67, 13), (68, 1), (69, 1), (70, 4), (71, 7), (72, 5),
      (73, 2), (74, 4), (75, 12), (76, 2), (77, 1), (78, 1), (79, 18), (80, 20)]
  | 18 => [
      (1, 19), (2, 0), (3, 3), (4, 8), (5, 0), (6, 12), (7, 5), (8, 0),
      (9, 1), (10, 16), (11, 0), (12, 5), (13, 2), (14, 0), (15, 9), (16, 2),
      (17, 0), (18, 1), (19, 8), (20, 0), (21, 2), (22, 10), (23, 0), (24, 4),
      (25, 11), (26, 0), (27, 1), (28, 8), (29, 0), (30, 9), (31, 7), (32, 0),
      (33, 8), (34, 7), (35, 0), (36, 1), (37, 14), (38, 0), (39, 4), (40, 2),
      (41, 0), (42, 22), (43, 2), (44, 0), (45, 1), (46, 15), (47, 0), (48, 2),
      (49, 6), (50, 0), (51, 4), (52, 5), (53, 0), (54, 1), (55, 3), (56, 0),
      (57, 5), (58, 8), (59, 0), (60, 3), (61, 12), (62, 0), (63, 1), (64, 3),
      (65, 0), (66, 4), (67, 2), (68, 0), (69, 3), (70, 2), (71, 0), (72, 1),
      (73, 7), (74, 0), (75, 2), (76, 7), (77, 0), (78, 6), (79, 3), (80, 0)]
  | 19 => [
      (1, 2), (2, 11), (3, 0), (4, 4), (5, 8), (6, 0), (7, 1), (8, 3),
      (9, 0), (10, 8), (11, 7), (12, 0), (13, 3), (14, 21), (15, 0), (16, 1),
      (17, 3), (18, 0), (19, 4), (20, 2), (21, 0), (22, 3), (23, 2), (24, 0),
      (25, 1), (26, 5), (27, 0), (28, 2), (29, 10), (30, 0), (31, 13), (32, 3),
      (33, 0), (34, 1), (35, 5), (36, 0), (37, 3), (38, 4), (39, 0), (40, 5),
      (41, 6), (42, 0), (43, 1), (44, 15), (45, 0), (46, 15), (47, 2), (48, 0),
      (49, 4), (50, 2), (51, 0), (52, 1), (53, 4), (54, 0), (55, 2), (56, 9),
      (57, 0), (58, 7), (59, 12), (60, 0), (61, 1), (62, 14), (63, 0), (64, 4),
      (65, 4), (66, 0), (67, 9), (68, 4), (69, 0), (70, 1), (71, 5), (72, 0),
      (73, 10), (74, 2), (75, 0), (76, 17), (77, 2), (78, 0), (79, 1), (80, 4)]
  | 20 => [
      (1, 2), (2, 6), (3, 4), (4, 2), (5, 1), (6, 1), (7, 4), (8, 13),
      (9, 2), (10, 7), (11, 22), (12, 12), (13, 9), (14, 1), (15, 1), (16, 6),
      (17, 10), (18, 4), (19, 4), (20, 20), (21, 5), (22, 4), (23, 1), (24, 1),
      (25, 9), (26, 5), (27, 10), (28, 2), (29, 6), (30, 6), (31, 2), (32, 1),
      (33, 1), (34, 4), (35, 5), (36, 2), (37, 4), (38, 3), (39, 7), (40, 5),
      (41, 1), (42, 1), (43, 3), (44, 6), (45, 21), (46, 15), (47, 3), (48, 3),
      (49, 4), (50, 1), (51, 1), (52, 3), (53, 3), (54, 5), (55, 2), (56, 12),
      (57, 3), (58, 2), (59, 1), (60, 1), (61, 10), (62, 3), (63, 2), (64, 4),
      (65, 11), (66, 5), (67, 3), (68, 1), (69, 1), (70, 9), (71, 5), (72, 3),
      (73, 8), (74, 8), (75, 11), (76, 7), (77, 1), (78, 1), (79, 4), (80, 5)]
  | 21 => [
      (1, 3), (2, 0), (3, 1), (4, 11), (5, 0), (6, 3), (7, 4), (8, 0),
      (9, 9), (10, 5), (11, 0), (12, 1), (13, 6), (14, 0), (15, 20), (16, 2),
      (17, 0), (18, 4), (19, 2), (20, 0), (21, 1), (22, 4), (23, 0), (24, 2),
      (25, 10), (26, 0), (27, 6), (28, 6), (29, 0), (30, 1), (31, 7), (32, 0),
      (33, 4), (34, 4), (35, 0), (36, 5), (37, 4), (38, 0), (39, 1), (40, 12),
      (41, 0), (42, 6), (43, 2), (44, 0), (45, 21), (46, 2), (47, 0), (48, 1),
      (49, 4), (50, 0), (51, 2), (52, 4), (53, 0), (54, 9), (55, 5), (56, 0),
      (57, 1), (58, 3), (59, 0), (60, 7), (61, 18), (62, 0), (63, 3), (64, 4),
      (65, 0), (66, 1), (67, 3), (68, 0), (69, 5), (70, 2), (71, 0), (72, 3),
      (73, 2), (74, 0), (75, 1), (76, 17), (77, 0), (78, 2), (79, 4), (80, 0)]
  | 22 => [
      (1, 0), (2, 2), (3, 8), (4, 0), (5, 19), (6, 3), (7, 0), (8, 1),
      (9, 5), (10, 0), (11, 3), (12, 4), (13, 0), (14, 5), (15, 20), (16, 0),
      (17, 1), (18, 8), (19, 0), (20, 6), (21, 2), (22, 0), (23, 4), (24, 2),
      (25, 0), (26, 1), (27, 4), (28, 0), (29, 2), (30, 7), (31, 0), (32, 8),
      (33, 7), (34, 0), (35, 1), (36, 13), (37, 0), (38, 4), (39, 4), (40, 0),
      (41, 10), (42, 4), (43, 0), (44, 1), (45, 5), (46, 0), (47, 8), (48, 2),
      (49, 0), (50, 11), (51, 2), (52, 0), (53, 1), (54, 4), (55, 0), (56, 2),
      (57, 4), (58, 0), (59, 5), (60, 21), (61, 0), (62, 1), (63, 3), (64, 0),
      (65, 12), (66, 20), (67, 0), (68, 3), (69, 4), (70, 0), (71, 1), (72, 3),
      (73, 0), (74, 10), (75, 2), (76, 0), (77, 3), (78, 2), (79, 0), (80, 1)]
  | 23 => [
      (1, 7), (2, 2), (3, 4), (4, 3), (5, 19), (6, 7), (7, 1), (8, 1),
      (9, 3), (10, 6), (11, 6), (12, 12), (13, 3), (14, 3), (15, 4), (16, 1),
      (17, 1), (18, 3), (19, 3), (20, 20), (21, 2), (22, 19), (23, 3), (24, 2),
      (25, 1), (26, 1), (27, 14), (28, 3), (29, 2), (30, 4), (31, 10), (32, 10),
      (33, 3), (34, 1), (35, 1), (36, 13), (37, 11), (38, 3), (39, 6), (40, 9),
      (41, 10), (42, 10), (43, 1), (44, 1), (45, 4), (46, 7), (47, 5), (48, 2),
      (49, 4), (50, 11), (51, 2), (52, 1), (53, 1), (54, 16), (55, 9), (56, 2),
      (57, 13), (58, 12), (59, 9), (60, 4), (61, 1), (62, 1), (63, 13), (64, 4),
      (65, 12), (66, 5), (67, 6), (68, 18), (69, 38), (70, 1), (71, 1), (72, 15),
      (73, 16), (74, 9), (75, 2), (76, 4), (77, 10), (78, 2), (79, 1), (80, 1)]
  | 24 => [
      (1, 3), (2, 6), (3, 2), (4, 11), (5, 3), (6, 2), (7, 1), (8, 1),
      (9, 13), (10, 3), (11, 2), (12, 12), (13, 5), (14, 9), (15, 3), (16, 1),
      (17, 1), (18, 15), (19, 12), (20, 3), (21, 12), (22, 4), (23, 37), (24, 14),
      (25, 1), (26, 1), (27, 5), (28, 12), (29, 9), (30, 2), (31, 6), (32, 10),
      (33, 2), (34, 1), (35, 1), (36, 13), (37, 4), (38, 2), (39, 5), (40, 7),
      (41, 4), (42, 10), (43, 1), (44, 1), (45, 6), (46, 15), (47, 11), (48, 7),
      (49, 12), (50, 8), (51, 19), (52, 1), (53, 1), (54, 16), (55, 8), (56, 4),
      (57, 2), (58, 5), (59, 6), (60, 2), (61, 1), (62, 1), (63, 13), (64, 8),
      (65, 2), (66, 20), (67, 3), (68, 4), (69, 8), (70, 1), (71, 1), (72, 3),
      (73, 6), (74, 8), (75, 5), (76, 3), (77, 3), (78, 10), (79, 1), (80, 1)]
  | 25 => [
      (1, 1), (2, 1), (3, 12), (4, 11), (5, 2), (6, 14), (7, 11), (8, 13),
      (9, 4), (10, 1), (11, 1), (12, 12), (13, 4), (14, 9), (15, 5), (16, 6),
      (17, 18), (18, 15), (19, 1), (20, 1), (21, 12), (22, 19), (23, 7), (24, 2),
      (25, 4), (26, 9), (27, 2), (28, 1), (29, 1), (30, 6), (31, 10), (32, 2),
      (33, 7), (34, 3), (35, 8), (36, 13), (37, 1), (38, 1), (39, 3), (40, 4),
      (41, 5), (42, 10), (43, 3), (44, 3), (45, 8), (46, 1), (47, 1), (48, 3),
      (49, 3), (50, 8), (51, 2), (52, 6), (53, 3), (54, 2), (55, 1), (56, 1),
      (57, 7), (58, 3), (59, 2), (60, 5), (61, 18), (62, 7), (63, 3), (64, 1),
      (65, 1), (66, 6), (67, 6), (68, 3), (69, 8), (70, 4), (71, 9), (72, 5),
      (73, 1), (74, 1), (75, 7), (76, 10), (77, 5), (78, 2), (79, 8), (80, 6)]
  | 26 => [
      (1, 11), (2, 13), (3, 3), (4, 11), (5, 4), (6, 14), (7, 11), (8, 1),
      (9, 1), (10, 5), (11, 6), (12, 12), (13, 2), (14, 9), (15, 7), (16, 2),
      (17, 1), (18, 1), (19, 6), (20, 4), (21, 2), (22, 5), (23, 7), (24, 4),
      (25, 6), (26, 1), (27, 1), (28, 7), (29, 9), (30, 8), (31, 10), (32, 10),
      (33, 6), (34, 6), (35, 1), (36, 1), (37, 11), (38, 19), (39, 4), (40, 2),
      (41, 5), (42, 10), (43, 2), (44, 1), (45, 1), (46, 15), (47, 6), (48, 2),
      (49, 8), (50, 3), (51, 4), (52, 7), (53, 1), (54, 1), (55, 3), (56, 9),
      (57, 7), (58, 5), (59, 3), (60, 3), (61, 6), (62, 1), (63, 1), (64, 3),
      (65, 3), (66, 4), (67, 2), (68, 18), (69, 3), (70, 2), (71, 1), (72, 1),
      (73, 16), (74, 3), (75, 2), (76, 6), (77, 10), (78, 10), (79, 3), (80, 1)]
  | 27 => [
      (1, 2), (2, 13), (3, 0), (4, 11), (5, 6), (6, 0), (7, 1), (8, 3),
      (9, 0), (10, 7), (11, 5), (12, 0), (13, 3), (14, 9), (15, 0), (16, 1),
      (17, 3), (18, 0), (19, 6), (20, 2), (21, 0), (22, 3), (23, 2), (24, 0),
      (25, 1), (26, 9), (27, 0), (28, 2), (29, 9), (30, 0), (31, 10), (32, 3),
      (33, 0), (34, 1), (35, 8), (36, 0), (37, 3), (38, 19), (39, 0), (40, 8),
      (41, 9), (42, 0), (43, 1), (44, 5), (45, 0), (46, 15), (47, 2), (48, 0),
      (49, 8), (50, 2), (51, 0), (52, 1), (53, 11), (54, 0), (55, 2), (56, 5),
      (57, 0), (58, 4), (59, 8), (60, 0), (61, 1), (62, 6), (63, 0), (64, 8),
      (65, 7), (66, 0), (67, 12), (68, 18), (69, 0), (70, 1), (71, 9), (72, 0),
      (73, 4), (74, 2), (75, 0), (76, 6), (77, 2), (78, 0), (79, 1), (80, 11)]
  | 28 => [
      (1, 2), (2, 5), (3, 3), (4, 2), (5, 1), (6, 1), (7, 11), (8, 3),
      (9, 2), (10, 4), (11, 5), (12, 12), (13, 3), (14, 1), (15, 1), (16, 5),
      (17, 18), (18, 3), (19, 6), (20, 6), (21, 12), (22, 19), (23, 1), (24, 1),
      (25, 4), (26, 9), (27, 14), (28, 2), (29, 4), (30, 5), (31, 2), (32, 1),
      (33, 1), (34, 6), (35, 8), (36, 2), (37, 11), (38, 19), (39, 8), (40, 4),
      (41, 1), (42, 1), (43, 10), (44, 4), (45, 8), (46, 15), (47, 5), (48, 6),
      (49, 8), (50, 1), (51, 1), (52, 7), (53, 11), (54, 8), (55, 2), (56, 4),
      (57, 7), (58, 2), (59, 1), (60, 1), (61, 5), (62, 6), (63, 2), (64, 8),
      (65, 3), (66, 20), (67, 12), (68, 1), (69, 1), (70, 3), (71, 4), (72, 15),
      (73, 5), (74, 3), (75, 3), (76, 6), (77, 1), (78, 1), (79, 3), (80, 3)]
  | 29 => [
      (1, 2), (2, 0), (3, 1), (4, 11), (5, 0), (6, 2), (7, 11), (8, 0),
      (9, 13), (10, 4), (11, 0), (12, 1), (13, 7), (14, 0), (15, 7), (16, 5),
      (17, 0), (18, 7), (19, 6), (20, 0), (21, 1), (22, 19), (23, 0), (24, 14),
      (25, 2), (26, 0), (27, 14), (28, 2), (29, 0), (30, 1), (31, 10), (32, 0),
      (33, 2), (34, 6), (35, 0), (36, 13), (37, 11), (38, 0), (39, 1), (40, 3),
      (41, 0), (42, 5), (43, 10), (44, 0), (45, 3), (46, 15), (47, 0), (48, 1),
      (49, 3), (50, 0), (51, 19), (52, 2), (53, 0), (54, 3), (55, 2), (56, 0),
      (57, 1), (58, 12), (59, 0), (60, 2), (61, 5), (62, 0), (63, 13), (64, 3),
      (65, 0), (66, 1), (67, 12), (68, 0), (69, 3), (70, 6), (71, 0), (72, 15),
      (73, 5), (74, 0), (75, 1), (76, 6), (77, 0), (78, 5), (79, 2), (80, 0)]
  | 30 => [
      (1, 0), (2, 1), (3, 12), (4, 0), (5, 6), (6, 6), (7, 0), (8, 13),
      (9, 13), (10, 0), (11, 1), (12, 12), (13, 0), (14, 4), (15, 2), (16, 0),
      (17, 18), (18, 2), (19, 0), (20, 1), (21, 12), (22, 0), (23, 2), (24, 14),
      (25, 0), (26, 4), (27, 14), (28, 0), (29, 1), (30, 3), (31, 0), (32, 10),
      (33, 5), (34, 0), (35, 3), (36, 13), (37, 0), (38, 1), (39, 3), (40, 0),
      (41, 4), (42, 2), (43, 0), (44, 3), (45, 2), (46, 0), (47, 1), (48, 6),
      (49, 0), (50, 2), (51, 19), (52, 0), (53, 11), (54, 3), (55, 0), (56, 1),
      (57, 7), (58, 0), (59, 3), (60, 4), (61, 0), (62, 6), (63, 13), (64, 0),
      (65, 1), (66, 20), (67, 0), (68, 18), (69, 2), (70, 0), (71, 4), (72, 2),
      (73, 0), (74, 1), (75, 4), (76, 0), (77, 2), (78, 5), (79, 0), (80, 11)]
  | 31 => [
      (1, 11), (2, 5), (3, 12), (4, 11), (5, 1), (6, 1), (7, 11), (8, 13),
      (9, 13), (10, 2), (11, 4), (12, 12), (13, 2), (14, 1), (15, 1), (16, 5),
      (17, 18), (18, 2), (19, 6), (20, 3), (21, 12), (22, 19), (23, 1), (24, 1),
      (25, 3), (26, 4), (27, 14), (28, 5), (29, 3), (30, 3), (31, 10), (32, 1),
      (33, 1), (34, 3), (35, 3), (36, 13), (37, 2), (38, 19), (39, 3), (40, 2),
      (41, 1), (42, 1), (43, 10), (44, 3), (45, 2), (46, 15), (47, 5), (48, 6),
      (49, 3), (50, 1), (51, 1), (52, 7), (53, 11), (54, 3), (55, 7), (56, 4),
      (57, 7), (58, 12), (59, 1), (60, 1), (61, 5), (62, 6), (63, 13), (64, 2),
      (65, 7), (66, 20), (67, 2), (68, 1), (69, 1), (70, 6), (71, 4), (72, 2),
      (73, 5), (74, 8), (75, 4), (76, 6), (77, 1), (78, 1), (79, 8), (80, 11)]
  | _ => []

/-- EXIT-INDEX TABLE of the chart (3,1): for every origin `1 ≤ m ≤ 80` the chart number of order 4 on the residue of
`c 4` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 15 < 20),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_one :
    ((op114_n06c_P 1).all (fun p => decide (p.2 < 41) && decide (p.2 < 4 * (1 + 4)) && op114_n05c_cellG 31125798525157995895 3 1 p.1 4 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 1) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,2): for every origin `1 ≤ m ≤ 80` the chart number of order 4 on the residue of
`c 5` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 19 < 24),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_two :
    ((op114_n06c_P 2).all (fun p => decide (p.2 < 41) && decide (p.2 < 4 * (2 + 4)) && op114_n05c_cellG 8615997271926099367 3 2 p.1 4 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 2) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,3): for every origin `1 ≤ m ≤ 80` the chart number of order 4 on the residue of
`c 6` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 21 < 28),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_three :
    ((op114_n06c_P 3).all (fun p => decide (p.2 < 41) && decide (p.2 < 4 * (3 + 4)) && op114_n05c_cellG 35551894263409770685 3 3 p.1 4 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 3) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,4): for every origin `1 ≤ m ≤ 80` the chart number of order 6 on the residue of
`c 7` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 40 < 48),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_four :
    ((op114_n06c_P 4).all (fun p => decide (p.2 < 41) && decide (p.2 < 6 * (4 + 4)) && op114_n05c_cellG 17276123020655450446 3 4 p.1 6 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 4) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,5): for every origin `1 ≤ m ≤ 80` the chart number of order 5 on the residue of
`c 8` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 39 < 45),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_five :
    ((op114_n06c_P 5).all (fun p => decide (p.2 < 41) && decide (p.2 < 5 * (5 + 4)) && op114_n05c_cellG 6942496640980281451 3 5 p.1 5 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 5) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,6): for every origin `1 ≤ m ≤ 80` the chart number of order 3 on the residue of
`c 9` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 22 < 30),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_six :
    ((op114_n06c_P 6).all (fun p => decide (p.2 < 41) && decide (p.2 < 3 * (6 + 4)) && op114_n05c_cellG 18322871965268916463 3 6 p.1 3 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 6) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,7): for every origin `1 ≤ m ≤ 80` the chart number of order 2 on the residue of
`c 10` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 19 < 22),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_seven :
    ((op114_n06c_P 7).all (fun p => decide (p.2 < 41) && decide (p.2 < 2 * (7 + 4)) && op114_n05c_cellG 10740728912049295117 3 7 p.1 2 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 7) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,8): for every origin `1 ≤ m ≤ 80` the chart number of order 3 on the residue of
`c 11` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 26 < 36),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_eight :
    ((op114_n06c_P 8).all (fun p => decide (p.2 < 41) && decide (p.2 < 3 * (8 + 4)) && op114_n05c_cellG 19872259231603680970 3 8 p.1 3 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 8) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,9): for every origin `1 ≤ m ≤ 80` the chart number of order 2 on the residue of
`c 12` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 24 < 26),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_nine :
    ((op114_n06c_P 9).all (fun p => decide (p.2 < 41) && decide (p.2 < 2 * (9 + 4)) && op114_n05c_cellG 26998887857782960501 3 9 p.1 2 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 9) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,10): for every origin `1 ≤ m ≤ 80` the chart number of order 2 on the residue of
`c 13` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 27 < 28),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_ten :
    ((op114_n06c_P 10).all (fun p => decide (p.2 < 41) && decide (p.2 < 2 * (10 + 4)) && op114_n05c_cellG 34123135821703912069 3 10 p.1 2 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 10) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,11): for every origin `1 ≤ m ≤ 80` the chart number of order 2 on the residue of
`c 14` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 24 < 30),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_eleven :
    ((op114_n06c_P 11).all (fun p => decide (p.2 < 41) && decide (p.2 < 2 * (11 + 4)) && op114_n05c_cellG 17702203566005253511 3 11 p.1 2 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 11) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,12): for every origin `1 ≤ m ≤ 80` the chart number of order 2 on the residue of
`c 15` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 22 < 32),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_twelve :
    ((op114_n06c_P 12).all (fun p => decide (p.2 < 41) && decide (p.2 < 2 * (12 + 4)) && op114_n05c_cellG 29499281620634308912 3 12 p.1 2 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 12) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,13): for every origin `1 ≤ m ≤ 80` the chart number of order 2 on the residue of
`c 16` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 21 < 34),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_thirteen :
    ((op114_n06c_P 13).all (fun p => decide (p.2 < 41) && decide (p.2 < 2 * (13 + 4)) && op114_n05c_cellG 30861447145314172342 3 13 p.1 2 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 13) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,14): for every origin `1 ≤ m ≤ 80` the chart number of order 2 on the residue of
`c 17` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 19 < 36),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_fourteen :
    ((op114_n06c_P 14).all (fun p => decide (p.2 < 41) && decide (p.2 < 2 * (14 + 4)) && op114_n05c_cellG 20470296983854328899 3 14 p.1 2 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 14) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,15): for every origin `1 ≤ m ≤ 80` the chart number of order 1 on the residue of
`c 18` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 18 < 19),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_fifteen :
    ((op114_n06c_P 15).all (fun p => decide (p.2 < 41) && decide (p.2 < 1 * (15 + 4)) && op114_n05c_cellG 4890011388663040585 3 15 p.1 1 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 15) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,16): for every origin `1 ≤ m ≤ 80` the chart number of order 1 on the residue of
`c 19` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 17 < 20),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_sixteen :
    ((op114_n06c_P 16).all (fun p => decide (p.2 < 41) && decide (p.2 < 1 * (16 + 4)) && op114_n05c_cellG 25541645851441780972 3 16 p.1 1 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 16) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,17): for every origin `1 ≤ m ≤ 80` the chart number of order 1 on the residue of
`c 20` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 20 < 21),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_seventeen :
    ((op114_n06c_P 17).all (fun p => decide (p.2 < 41) && decide (p.2 < 1 * (17 + 4)) && op114_n05c_cellG 1042039308706508437 3 17 p.1 1 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 17) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,18): for every origin `1 ≤ m ≤ 80` the chart number of order 2 on the residue of
`c 21` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 22 < 44),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_eighteen :
    ((op114_n06c_P 18).all (fun p => decide (p.2 < 41) && decide (p.2 < 2 * (18 + 4)) && op114_n05c_cellG 24804543352956121240 3 18 p.1 2 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 18) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,19): for every origin `1 ≤ m ≤ 80` the chart number of order 1 on the residue of
`c 22` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 21 < 23),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_nineteen :
    ((op114_n06c_P 19).all (fun p => decide (p.2 < 41) && decide (p.2 < 1 * (19 + 4)) && op114_n05c_cellG 23146062731363386843 3 19 p.1 1 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 19) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,20): for every origin `1 ≤ m ≤ 80` the chart number of order 1 on the residue of
`c 23` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 22 < 24),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_twenty :
    ((op114_n06c_P 20).all (fun p => decide (p.2 < 41) && decide (p.2 < 1 * (20 + 4)) && op114_n05c_cellG 18170620866585183652 3 20 p.1 1 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 20) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,21): for every origin `1 ≤ m ≤ 80` the chart number of order 1 on the residue of
`c 24` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 21 < 25),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_twentyone :
    ((op114_n06c_P 21).all (fun p => decide (p.2 < 41) && decide (p.2 < 1 * (21 + 4)) && op114_n05c_cellG 3244295272250574079 3 21 p.1 1 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 21) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,22): for every origin `1 ≤ m ≤ 80` the chart number of order 1 on the residue of
`c 25` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 21 < 26),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_twentytwo :
    ((op114_n06c_P 22).all (fun p => decide (p.2 < 41) && decide (p.2 < 1 * (22 + 4)) && op114_n05c_cellG 31411311243588318166 3 22 p.1 1 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 22) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,23): for every origin `1 ≤ m ≤ 80` the chart number of order 2 on the residue of
`c 26` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 38 < 54),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_twentythree :
    ((op114_n06c_P 23).all (fun p => decide (p.2 < 41) && decide (p.2 < 2 * (23 + 4)) && op114_n05c_cellG 6493370026089191218 3 23 p.1 2 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 23) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,24): for every origin `1 ≤ m ≤ 80` the chart number of order 2 on the residue of
`c 27` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 37 < 56),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_twentyfour :
    ((op114_n06c_P 24).all (fun p => decide (p.2 < 41) && decide (p.2 < 2 * (24 + 4)) && op114_n05c_cellG 4685539127933383180 3 24 p.1 2 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 24) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,25): for every origin `1 ≤ m ≤ 80` the chart number of order 1 on the residue of
`c 28` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 19 < 29),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_twentyfive :
    ((op114_n06c_P 25).all (fun p => decide (p.2 < 41) && decide (p.2 < 1 * (25 + 4)) && op114_n05c_cellG 35735042810636745469 3 25 p.1 1 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 25) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,26): for every origin `1 ≤ m ≤ 80` the chart number of order 1 on the residue of
`c 29` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 19 < 30),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_twentysix :
    ((op114_n06c_P 26).all (fun p => decide (p.2 < 41) && decide (p.2 < 1 * (26 + 4)) && op114_n05c_cellG 19464564727234473127 3 26 p.1 1 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 26) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,27): for every origin `1 ≤ m ≤ 80` the chart number of order 1 on the residue of
`c 30` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 19 < 31),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_twentyseven :
    ((op114_n06c_P 27).all (fun p => decide (p.2 < 41) && decide (p.2 < 1 * (27 + 4)) && op114_n05c_cellG 7126126854198442504 3 27 p.1 1 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 27) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,28): for every origin `1 ≤ m ≤ 80` the chart number of order 1 on the residue of
`c 31` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 20 < 32),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_twentyeight :
    ((op114_n06c_P 28).all (fun p => decide (p.2 < 41) && decide (p.2 < 1 * (28 + 4)) && op114_n05c_cellG 6583809612261137038 3 28 p.1 1 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 28) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,29): for every origin `1 ≤ m ≤ 80` the chart number of order 1 on the residue of
`c 32` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 19 < 33),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_twentynine :
    ((op114_n06c_P 29).all (fun p => decide (p.2 < 41) && decide (p.2 < 1 * (29 + 4)) && op114_n05c_cellG 4956857886449220640 3 29 p.1 1 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 29) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,30): for every origin `1 ≤ m ≤ 80` the chart number of order 1 on the residue of
`c 33` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 20 < 34),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_thirty :
    ((op114_n06c_P 30).all (fun p => decide (p.2 < 41) && decide (p.2 < 1 * (30 + 4)) && op114_n05c_cellG 76002709013471446 3 30 p.1 1 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 30) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EXIT-INDEX TABLE of the chart (3,31): for every origin `1 ≤ m ≤ 80` the chart number of order 1 on the residue of
`c 34` has a gate cell at the listed row (the first-exit index of the origin by calculation; maximal 20 < 35),
and the table lists every origin once.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_pairs_thirtyone :
    ((op114_n06c_P 31).all (fun p => decide (p.2 < 41) && decide (p.2 < 1 * (31 + 4)) && op114_n05c_cellG 21906433553877010267 3 31 p.1 1 p.2) = true ∧
      List.map Prod.fst (op114_n06c_P 31) = List.map (fun i => i + 1) (List.range 80)) := by
  decide

/-- EVERY NON-UNIFORM CUT OF WORLD THREE EXITS BELOW INDEX 40 FOR THE ORIGINS BELOW 27: for `1 ≤ k ≤ 31` and
`1 ≤ m < 27` the parent orbit of the chart `(3, k, m)` has its Happy Gate at an index `< 40` (the thirty-one scan
tables of §2 on the certified residues).  LABEL: NEW (the scan tables × `op114_n06c_aux_row_of_table`). -/
-- LABEL: NEW
theorem op114_n06c_row_cuts (k m : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 31) (hm1 : 1 ≤ m) (hm : m < 27) :
    ∃ j, j < 40 ∧ GSTOmegaGatePolynomial (gstOmega 3 k m j) = 0 := by
  have hd : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact op114_n06c_aux_row_of_table 31125798525157995895 1 8 op114_n06c_cres_one (by omega) op114_n06c_table_one m hm1 hm
  · exact op114_n06c_aux_row_of_table 8615997271926099367 2 7 op114_n06c_cres_two (by omega) op114_n06c_table_two m hm1 hm
  · exact op114_n06c_aux_row_of_table 35551894263409770685 3 6 op114_n06c_cres_three (by omega) op114_n06c_table_three m hm1 hm
  · exact op114_n06c_aux_row_of_table 17276123020655450446 4 5 op114_n06c_cres_four (by omega) op114_n06c_table_four m hm1 hm
  · exact op114_n06c_aux_row_of_table 6942496640980281451 5 5 op114_n06c_cres_five (by omega) op114_n06c_table_five m hm1 hm
  · exact op114_n06c_aux_row_of_table 18322871965268916463 6 4 op114_n06c_cres_six (by omega) op114_n06c_table_six m hm1 hm
  · exact op114_n06c_aux_row_of_table 10740728912049295117 7 4 op114_n06c_cres_seven (by omega) op114_n06c_table_seven m hm1 hm
  · exact op114_n06c_aux_row_of_table 19872259231603680970 8 4 op114_n06c_cres_eight (by omega) op114_n06c_table_eight m hm1 hm
  · exact op114_n06c_aux_row_of_table 26998887857782960501 9 4 op114_n06c_cres_nine (by omega) op114_n06c_table_nine m hm1 hm
  · exact op114_n06c_aux_row_of_table 34123135821703912069 10 3 op114_n06c_cres_ten (by omega) op114_n06c_table_ten m hm1 hm
  · exact op114_n06c_aux_row_of_table 17702203566005253511 11 3 op114_n06c_cres_eleven (by omega) op114_n06c_table_eleven m hm1 hm
  · exact op114_n06c_aux_row_of_table 29499281620634308912 12 3 op114_n06c_cres_twelve (by omega) op114_n06c_table_twelve m hm1 hm
  · exact op114_n06c_aux_row_of_table 30861447145314172342 13 3 op114_n06c_cres_thirteen (by omega) op114_n06c_table_thirteen m hm1 hm
  · exact op114_n06c_aux_row_of_table 20470296983854328899 14 3 op114_n06c_cres_fourteen (by omega) op114_n06c_table_fourteen m hm1 hm
  · exact op114_n06c_aux_row_of_table 4890011388663040585 15 3 op114_n06c_cres_fifteen (by omega) op114_n06c_table_fifteen m hm1 hm
  · exact op114_n06c_aux_row_of_table 25541645851441780972 16 2 op114_n06c_cres_sixteen (by omega) op114_n06c_table_sixteen m hm1 hm
  · exact op114_n06c_aux_row_of_table 1042039308706508437 17 2 op114_n06c_cres_seventeen (by omega) op114_n06c_table_seventeen m hm1 hm
  · exact op114_n06c_aux_row_of_table 24804543352956121240 18 2 op114_n06c_cres_eighteen (by omega) op114_n06c_table_eighteen m hm1 hm
  · exact op114_n06c_aux_row_of_table 23146062731363386843 19 2 op114_n06c_cres_nineteen (by omega) op114_n06c_table_nineteen m hm1 hm
  · exact op114_n06c_aux_row_of_table 18170620866585183652 20 2 op114_n06c_cres_twenty (by omega) op114_n06c_table_twenty m hm1 hm
  · exact op114_n06c_aux_row_of_table 3244295272250574079 21 2 op114_n06c_cres_twentyone (by omega) op114_n06c_table_twentyone m hm1 hm
  · exact op114_n06c_aux_row_of_table 31411311243588318166 22 2 op114_n06c_cres_twentytwo (by omega) op114_n06c_table_twentytwo m hm1 hm
  · exact op114_n06c_aux_row_of_table 6493370026089191218 23 2 op114_n06c_cres_twentythree (by omega) op114_n06c_table_twentythree m hm1 hm
  · exact op114_n06c_aux_row_of_table 4685539127933383180 24 2 op114_n06c_cres_twentyfour (by omega) op114_n06c_table_twentyfour m hm1 hm
  · exact op114_n06c_aux_row_of_table 35735042810636745469 25 2 op114_n06c_cres_twentyfive (by omega) op114_n06c_table_twentyfive m hm1 hm
  · exact op114_n06c_aux_row_of_table 19464564727234473127 26 2 op114_n06c_cres_twentysix (by omega) op114_n06c_table_twentysix m hm1 hm
  · exact op114_n06c_aux_row_of_table 7126126854198442504 27 2 op114_n06c_cres_twentyseven (by omega) op114_n06c_table_twentyseven m hm1 hm
  · exact op114_n06c_aux_row_of_table 6583809612261137038 28 2 op114_n06c_cres_twentyeight (by omega) op114_n06c_table_twentyeight m hm1 hm
  · exact op114_n06c_aux_row_of_table 4956857886449220640 29 2 op114_n06c_cres_twentynine (by omega) op114_n06c_table_twentynine m hm1 hm
  · exact op114_n06c_aux_row_of_table 76002709013471446 30 2 op114_n06c_cres_thirty (by omega) op114_n06c_table_thirty m hm1 hm
  · exact op114_n06c_aux_row_of_table 21906433553877010267 31 2 op114_n06c_cres_thirtyone (by omega) op114_n06c_table_thirtyone m hm1 hm

/-- EVERY NON-UNIFORM CUT OF WORLD THREE EXITS BELOW INDEX 41 FOR THE ORIGINS BELOW 81: for `1 ≤ k ≤ 31` and
`1 ≤ m < 81` the parent orbit of the chart `(3, k, m)` has its Happy Gate at an index `< 41` (the thirty-one
exit-index tables of §2 on the certified residues).  LABEL: NEW (the exit-index tables ×
`op114_n06c_aux_row_of_pairs`). -/
-- LABEL: NEW
theorem op114_n06c_row_cuts_81 (k m : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 31) (hm1 : 1 ≤ m) (hm : m < 81) :
    ∃ j, j < 41 ∧ GSTOmegaGatePolynomial (gstOmega 3 k m j) = 0 := by
  have hd : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact op114_n06c_aux_row_of_pairs 31125798525157995895 1 4 (op114_n06c_P 1) op114_n06c_cres_one (op114_n06c_pairs_one).1 (op114_n06c_pairs_one).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 8615997271926099367 2 4 (op114_n06c_P 2) op114_n06c_cres_two (op114_n06c_pairs_two).1 (op114_n06c_pairs_two).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 35551894263409770685 3 4 (op114_n06c_P 3) op114_n06c_cres_three (op114_n06c_pairs_three).1 (op114_n06c_pairs_three).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 17276123020655450446 4 6 (op114_n06c_P 4) op114_n06c_cres_four (op114_n06c_pairs_four).1 (op114_n06c_pairs_four).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 6942496640980281451 5 5 (op114_n06c_P 5) op114_n06c_cres_five (op114_n06c_pairs_five).1 (op114_n06c_pairs_five).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 18322871965268916463 6 3 (op114_n06c_P 6) op114_n06c_cres_six (op114_n06c_pairs_six).1 (op114_n06c_pairs_six).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 10740728912049295117 7 2 (op114_n06c_P 7) op114_n06c_cres_seven (op114_n06c_pairs_seven).1 (op114_n06c_pairs_seven).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 19872259231603680970 8 3 (op114_n06c_P 8) op114_n06c_cres_eight (op114_n06c_pairs_eight).1 (op114_n06c_pairs_eight).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 26998887857782960501 9 2 (op114_n06c_P 9) op114_n06c_cres_nine (op114_n06c_pairs_nine).1 (op114_n06c_pairs_nine).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 34123135821703912069 10 2 (op114_n06c_P 10) op114_n06c_cres_ten (op114_n06c_pairs_ten).1 (op114_n06c_pairs_ten).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 17702203566005253511 11 2 (op114_n06c_P 11) op114_n06c_cres_eleven (op114_n06c_pairs_eleven).1 (op114_n06c_pairs_eleven).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 29499281620634308912 12 2 (op114_n06c_P 12) op114_n06c_cres_twelve (op114_n06c_pairs_twelve).1 (op114_n06c_pairs_twelve).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 30861447145314172342 13 2 (op114_n06c_P 13) op114_n06c_cres_thirteen (op114_n06c_pairs_thirteen).1 (op114_n06c_pairs_thirteen).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 20470296983854328899 14 2 (op114_n06c_P 14) op114_n06c_cres_fourteen (op114_n06c_pairs_fourteen).1 (op114_n06c_pairs_fourteen).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 4890011388663040585 15 1 (op114_n06c_P 15) op114_n06c_cres_fifteen (op114_n06c_pairs_fifteen).1 (op114_n06c_pairs_fifteen).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 25541645851441780972 16 1 (op114_n06c_P 16) op114_n06c_cres_sixteen (op114_n06c_pairs_sixteen).1 (op114_n06c_pairs_sixteen).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 1042039308706508437 17 1 (op114_n06c_P 17) op114_n06c_cres_seventeen (op114_n06c_pairs_seventeen).1 (op114_n06c_pairs_seventeen).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 24804543352956121240 18 2 (op114_n06c_P 18) op114_n06c_cres_eighteen (op114_n06c_pairs_eighteen).1 (op114_n06c_pairs_eighteen).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 23146062731363386843 19 1 (op114_n06c_P 19) op114_n06c_cres_nineteen (op114_n06c_pairs_nineteen).1 (op114_n06c_pairs_nineteen).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 18170620866585183652 20 1 (op114_n06c_P 20) op114_n06c_cres_twenty (op114_n06c_pairs_twenty).1 (op114_n06c_pairs_twenty).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 3244295272250574079 21 1 (op114_n06c_P 21) op114_n06c_cres_twentyone (op114_n06c_pairs_twentyone).1 (op114_n06c_pairs_twentyone).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 31411311243588318166 22 1 (op114_n06c_P 22) op114_n06c_cres_twentytwo (op114_n06c_pairs_twentytwo).1 (op114_n06c_pairs_twentytwo).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 6493370026089191218 23 2 (op114_n06c_P 23) op114_n06c_cres_twentythree (op114_n06c_pairs_twentythree).1 (op114_n06c_pairs_twentythree).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 4685539127933383180 24 2 (op114_n06c_P 24) op114_n06c_cres_twentyfour (op114_n06c_pairs_twentyfour).1 (op114_n06c_pairs_twentyfour).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 35735042810636745469 25 1 (op114_n06c_P 25) op114_n06c_cres_twentyfive (op114_n06c_pairs_twentyfive).1 (op114_n06c_pairs_twentyfive).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 19464564727234473127 26 1 (op114_n06c_P 26) op114_n06c_cres_twentysix (op114_n06c_pairs_twentysix).1 (op114_n06c_pairs_twentysix).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 7126126854198442504 27 1 (op114_n06c_P 27) op114_n06c_cres_twentyseven (op114_n06c_pairs_twentyseven).1 (op114_n06c_pairs_twentyseven).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 6583809612261137038 28 1 (op114_n06c_P 28) op114_n06c_cres_twentyeight (op114_n06c_pairs_twentyeight).1 (op114_n06c_pairs_twentyeight).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 4956857886449220640 29 1 (op114_n06c_P 29) op114_n06c_cres_twentynine (op114_n06c_pairs_twentynine).1 (op114_n06c_pairs_twentynine).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 76002709013471446 30 1 (op114_n06c_P 30) op114_n06c_cres_thirty (op114_n06c_pairs_thirty).1 (op114_n06c_pairs_thirty).2 m hm1 hm
  · exact op114_n06c_aux_row_of_pairs 21906433553877010267 31 1 (op114_n06c_P 31) op114_n06c_cres_thirtyone (op114_n06c_pairs_thirtyone).1 (op114_n06c_pairs_thirtyone).2 m hm1 hm

/-! ## §3 The exit of world three -/

/-- THE EXIT BOUND OF WORLD THREE BELOW 27: for every cut `k ≥ 1` and every origin `1 ≤ m < 27` the parent orbit of
`(3, k, m)` has its Happy Gate at an index `< 40` (at an index `≤ 19` for `k ≥ 32`).  The cuts `k = 1..31` are
kernel-decided through N03C's chart numbers (§2, the scan tables), every cut `k ≥ 32` exits below the leaving scale 19
through N03D's twist (§1).  LABEL: NEW (`op114_n06c_row_cuts` × `op114_n06c_exit_bound_uniform_27`). -/
-- LABEL: NEW
theorem op114_n06c_exit_bound (k m : Nat) (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (hm : m < 27) :
    ∃ j, j < 40 ∧ GSTOmegaGatePolynomial (gstOmega 3 k m j) = 0 := by
  rcases Nat.lt_or_ge k 32 with hlt | hge
  · exact op114_n06c_row_cuts k m hk1 (by omega) hm1 hm
  · obtain ⟨j, hj, h0⟩ := op114_n06c_exit_bound_uniform_27 k m hge hm1 hm
    exact ⟨j, by omega, h0⟩

/-- THE EXIT BOUND OF WORLD THREE BELOW 81: for every cut `k ≥ 1` and every origin `1 ≤ m < 81` the parent orbit of
`(3, k, m)` has its Happy Gate at an index `< 41` (at an index `≤ 20` for `k ≥ 32`).  The cuts `k = 1..31` are
kernel-decided through the exit-index tables (§2), every cut `k ≥ 32` exits below the leaving scale 20 (§1).
LABEL: NEW (`op114_n06c_row_cuts_81` × `op114_n06c_exit_bound_uniform_81`). -/
-- LABEL: NEW
theorem op114_n06c_exit_bound_81 (k m : Nat) (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (hm : m < 81) :
    ∃ j, j < 41 ∧ GSTOmegaGatePolynomial (gstOmega 3 k m j) = 0 := by
  rcases Nat.lt_or_ge k 32 with hlt | hge
  · exact op114_n06c_row_cuts_81 k m hk1 (by omega) hm1 hm
  · obtain ⟨j, hj, h0⟩ := op114_n06c_exit_bound_uniform_81 k m hge hm1 hm
    exact ⟨j, by omega, h0⟩

/-- (d) THE EXIT OF WORLD THREE, ORIGINS BELOW 81: for every cut `k ≥ 1` and every origin `1 ≤ m < 81` the chart
`(3, k, m)` has no complete-bad orbit, and the parent world `Q 3 (1 + 3^k m)` has a Navigation witness.  LABEL: NEW
(`op114_n06c_exit_bound_81` × N05C `op114_n05c_aux_exit_of_zero`). -/
-- LABEL: NEW
theorem op114_n06c_world_three_exit_81 (k m : Nat) (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (hm : m < 81) :
    ¬ GSTOmegaInfiniteBadTrace 3 k m ∧ GSTNavigationWitness (gstNavigationConstant 3 (1 + 3 ^ k * m)) := by
  obtain ⟨j, -, h0⟩ := op114_n06c_exit_bound_81 k m hk1 hm1 hm
  exact op114_n05c_aux_exit_of_zero 3 k m (by decide) ⟨j, h0⟩

/-- (d) THE EXIT OF WORLD THREE: for every cut `k ≥ 1` and every origin `1 ≤ m < 27` the chart `(3, k, m)` has no
complete-bad orbit, and the parent world has a Navigation witness.  LABEL: NEW (`op114_n06c_world_three_exit_81`). -/
-- LABEL: NEW
theorem op114_n06c_world_three_exit : ∀ k, 1 ≤ k → ∀ m, 1 ≤ m → m < 27 →
    ¬ GSTOmegaInfiniteBadTrace 3 k m ∧ GSTNavigationWitness (gstNavigationConstant 3 (1 + 3 ^ k * m)) :=
  fun k hk m hm1 hm => op114_n06c_world_three_exit_81 k m hk hm1 (by omega : m < 81)

/-- The depth-3 survivor classes (modulo 27) of the thirty-one non-uniform cuts of world three (k = 1..31),
through N04C's seeded tree with the scale value `c 3` (kernel-decided in `op114_n06c_tree_table`; sizes 18, 14,
18, 12, …).  LABEL: NEW (definition; data). -/
-- LABEL: NEW (definition; data)
def op114_n06c_T : Nat → List Nat
  | 1 => [0, 1, 2, 5, 6, 7, 9, 10, 14, 15, 17, 18, 19, 20, 23, 24, 25, 26]
  | 2 => [0, 2, 3, 5, 8, 12, 15, 17, 18, 20, 21, 23, 24, 26]
  | 3 => [0, 4, 5, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 26]
  | 4 => [0, 3, 5, 6, 8, 9, 12, 14, 17, 21, 24, 26]
  | 5 => [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 25, 26]
  | 6 => [1, 4, 6, 7, 10, 12, 13, 15, 16, 19, 21, 24]
  | 7 => [2, 4, 7, 11, 14, 16, 17, 20, 22, 23, 25, 26]
  | 8 => [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 20, 21, 23, 24, 25, 26]
  | 9 => [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 19, 23, 26]
  | 10 => [2, 6, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26]
  | 11 => [2, 3, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25]
  | 12 => [2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 22, 26]
  | 13 => [0, 1, 3, 4, 6, 7, 9, 12, 16, 19, 21, 22, 24, 25]
  | 14 => [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 25, 26]
  | 15 => [1, 3, 4, 6, 7, 10, 12, 15, 19, 22, 24, 25]
  | 16 => [2, 4, 5, 8, 10, 11, 13, 14, 17, 19, 22, 26]
  | 17 => [1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 25, 26]
  | 18 => [1, 3, 4, 6, 7, 10, 12, 15, 19, 22, 24, 25]
  | 19 => [2, 4, 5, 8, 10, 11, 13, 14, 17, 19, 22, 26]
  | 20 => [0, 2, 3, 7, 8, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 25, 26]
  | 21 => [0, 1, 4, 6, 7, 9, 10, 13, 15, 18, 22, 25]
  | 22 => [0, 3, 5, 6, 9, 11, 12, 14, 15, 18, 20, 23]
  | 23 => [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 23]
  | 24 => [0, 1, 2, 4, 5, 9, 10, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24]
  | 25 => [3, 4, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 25, 26]
  | 26 => [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14, 15, 19, 20, 22, 23, 24, 25]
  | 27 => [2, 4, 5, 8, 10, 11, 13, 14, 17, 19, 22, 26]
  | 28 => [0, 2, 3, 7, 8, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 25, 26]
  | 29 => [0, 4, 7, 9, 10, 13, 15, 16, 18, 19, 22, 24]
  | 30 => [0, 3, 5, 6, 8, 9, 12, 14, 17, 21, 24, 26]
  | 31 => [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 16, 17, 19, 20, 21, 22, 25, 26]
  | _ => []

/-! ## §4 The world-three tables: the seeded trees of the thirty-one non-uniform cuts and the sizes by seed -/

/-- THE DEPTH-3 TABLE OF THE SEEDED TREES OF WORLD THREE: for `k = 1..31` the classes `r < 27` whose seeded odometer
`c 3 / 3^k + r · c 3` (seed `ε_k`) has no seeded gate at the rows `< 3` are the classes of `op114_n06c_T k` — sizes
18, 14, 18, 12, 18, 12, 12, 18, 14, 14, 18, 14, 14, 18, 12, 12, 18, 12, 12, 18, 12, 12, 18, 18, 18, 18, 12, 18, 12,
12, 18.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_tree_table :
    (List.range 31).all (fun k =>
      decide ((List.range 27).filter (fun r =>
        op114_n04c_freeB ((4 * (c 3 % 3 ^ (k + 1))) / 3 ^ (k + 1)) (c 3 / 3 ^ (k + 1)) (c 3) r 3) =
        op114_n06c_T (k + 1))) = true := by
  decide

/-- THE DEPTH-3 TREES OF THE NON-UNIFORM CUTS OF WORLD THREE: for `1 ≤ k ≤ 31` the orbit of `m` in the chart `(3, k)`
is bad at the indices `< 3` exactly when the class `m mod 27` lies in the list `op114_n06c_T k` (the seeded tree of
the seed `ε_k`, the seed tail `c 3 / 3^k` and the scale value `c 3`).  LABEL: NEW (N04C
`op114_n04c_badPrefix_iff_class`, `op114_n04c_freeB_scale` × the table). -/
-- LABEL: NEW
theorem op114_n06c_tree_three (k m : Nat) (hk1 : 1 ≤ k) (hk31 : k ≤ 31) :
    GSTOmegaBadPrefix 3 k m 3 ↔ m % 27 ∈ op114_n06c_T k := by
  have hbase := op114_n04c_badPrefix_iff_class 3 k m 3 (by decide) (by decide)
  have hstab : c (3 + k) % 3 ^ 3 = c 3 % 3 ^ 3 :=
    (op114_n03d_aux_c_stable 2 (3 + k) (by omega : 2 ≤ 3 + k)).trans (op114_n03d_aux_c_stable 2 3 (by decide)).symm
  have hscale := op114_n04c_freeB_scale ((4 * (c 3 % 3 ^ k)) / 3 ^ k) (c 3 / 3 ^ k) (c (3 + k)) (c 3) (m % 3 ^ 3) 3 hstab
  rw [hbase, hscale]
  have h27 : (3 : Nat) ^ 3 = 27 := by decide
  rw [h27]
  have hk' : k - 1 < 31 := by omega
  have hall := (List.all_eq_true).1 op114_n06c_tree_table (k - 1) (List.mem_range.2 hk')
  have hfil : (List.range 27).filter (fun r =>
      op114_n04c_freeB ((4 * (c 3 % 3 ^ (k - 1 + 1))) / 3 ^ (k - 1 + 1)) (c 3 / 3 ^ (k - 1 + 1)) (c 3) r 3) =
      op114_n06c_T (k - 1 + 1) := decide_eq_true_iff.1 hall
  rw [show k - 1 + 1 = k from by omega] at hfil
  exact op114_n04c_aux_mem_of_filter hfil (m % 27) (Nat.mod_lt _ (by decide))

/-- THE SIZES OF THE SEEDED TREES OF WORLD THREE DEPEND ON THE SEED ALONE: for `1 ≤ k ≤ 31` and `J ∈ {1, 2, 3}` the
seeded tree of the cut `k` (seed `ε_k`, seed tail `c 3 / 3^k`, scale value `c 3`) has `op114_n05c_size ε_k J` classes
at depth `J` — seed zero: 2, 5, 12; seed three: 2, 6, 14; seeds one and two: 3, 7, 18 (N05C's law at the scale value
`c 3`, with the seed read from the seed table).  LABEL: NEW (instance; bridge). -/
-- LABEL: NEW (instance)
theorem op114_n06c_sizes_by_seed (k J : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 31) (hJ1 : 1 ≤ J) (hJ3 : J ≤ 3) :
    op114_n04c_N ((4 * (c 3 % 3 ^ k)) / 3 ^ k) (c 3 / 3 ^ k) (c 3) J = op114_n05c_size (op114_n06c_seed k) J := by
  have h := op114_n05c_sizes_by_seed ((4 * (c 3 % 3 ^ k)) / 3 ^ k) (c 3 / 3 ^ k) (c 3) J
    (op114_n02c_aux_chart_seed 3 k) (op114_n03c_aux_c_mod_three 3 (by decide)) hJ1 hJ3
  rw [op114_n06c_seed_of_cut k hk1 hk] at h ⊢
  exact h

/-! ## §5 Axiom audit -/

/-- THE DEPTH-3 SIZES OF THE SEEDED TREES OF THE THIRTY-ONE NON-UNIFORM CUTS OF WORLD THREE on the trees
(ε_k, c 3 / 3^k, c 3), at depths 1, 2, 3 (the seed-zero cuts have 2, 5, 12 classes, the seed-three cuts
2, 6, 14, the seed-one and seed-two cuts 3, 7, 18).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n06c_sizes_table :
    ((List.range 31).map (fun k => op114_n04c_N ((4 * (c 3 % 3 ^ (k + 1))) / 3 ^ (k + 1)) (c 3 / 3 ^ (k + 1)) (c 3) 1) = [3, 2, 3, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 3, 3, 3, 3, 2, 3, 2, 2, 3]) ∧
      ((List.range 31).map (fun k => op114_n04c_N ((4 * (c 3 % 3 ^ (k + 1))) / 3 ^ (k + 1)) (c 3 / 3 ^ (k + 1)) (c 3) 2) = [7, 6, 7, 5, 7, 5, 5, 7, 6, 6, 7, 6, 6, 7, 5, 5, 7, 5, 5, 7, 5, 5, 7, 7, 7, 7, 5, 7, 5, 5, 7]) ∧
      ((List.range 31).map (fun k => op114_n04c_N ((4 * (c 3 % 3 ^ (k + 1))) / 3 ^ (k + 1)) (c 3 / 3 ^ (k + 1)) (c 3) 3) = [18, 14, 18, 12, 18, 12, 12, 18, 14, 14, 18, 14, 14, 18, 12, 12, 18, 12, 12, 18, 12, 12, 18, 18, 18, 18, 12, 18, 12, 12, 18]) := by
  decide
#print axioms op114_n06c_power
#print axioms op114_n06c_uniform_iff
#print axioms op114_n06c_seed_table
#print axioms op114_n06c_seed_of_cut
#print axioms op114_n06c_seed_uniform
#print axioms op114_n06c_twist
#print axioms op114_n06c_lres_nineteen
#print axioms op114_n06c_lres_twenty
#print axioms op114_n06c_leaveB_iff
#print axioms op114_n06c_leaveC_iff
#print axioms op114_n06c_leave_table
#print axioms op114_n06c_leave_table_81
#print axioms op114_n06c_leave
#print axioms op114_n06c_leave_81
#print axioms op114_n06c_exit_uniform
#print axioms op114_n06c_exit_bound_uniform_27
#print axioms op114_n06c_exit_bound_uniform_81
#print axioms op114_n06c_exitRow_iff
#print axioms op114_n06c_aux_gate_of_cell
#print axioms op114_n06c_aux_row_of_table
#print axioms op114_n06c_aux_row_of_pairs
#print axioms op114_n06c_cres_one
#print axioms op114_n06c_cres_two
#print axioms op114_n06c_cres_three
#print axioms op114_n06c_cres_four
#print axioms op114_n06c_cres_five
#print axioms op114_n06c_cres_six
#print axioms op114_n06c_cres_seven
#print axioms op114_n06c_cres_eight
#print axioms op114_n06c_cres_nine
#print axioms op114_n06c_cres_ten
#print axioms op114_n06c_cres_eleven
#print axioms op114_n06c_cres_twelve
#print axioms op114_n06c_cres_thirteen
#print axioms op114_n06c_cres_fourteen
#print axioms op114_n06c_cres_fifteen
#print axioms op114_n06c_cres_sixteen
#print axioms op114_n06c_cres_seventeen
#print axioms op114_n06c_cres_eighteen
#print axioms op114_n06c_cres_nineteen
#print axioms op114_n06c_cres_twenty
#print axioms op114_n06c_cres_twentyone
#print axioms op114_n06c_cres_twentytwo
#print axioms op114_n06c_cres_twentythree
#print axioms op114_n06c_cres_twentyfour
#print axioms op114_n06c_cres_twentyfive
#print axioms op114_n06c_cres_twentysix
#print axioms op114_n06c_cres_twentyseven
#print axioms op114_n06c_cres_twentyeight
#print axioms op114_n06c_cres_twentynine
#print axioms op114_n06c_cres_thirty
#print axioms op114_n06c_cres_thirtyone
#print axioms op114_n06c_table_one
#print axioms op114_n06c_table_two
#print axioms op114_n06c_table_three
#print axioms op114_n06c_table_four
#print axioms op114_n06c_table_five
#print axioms op114_n06c_table_six
#print axioms op114_n06c_table_seven
#print axioms op114_n06c_table_eight
#print axioms op114_n06c_table_nine
#print axioms op114_n06c_table_ten
#print axioms op114_n06c_table_eleven
#print axioms op114_n06c_table_twelve
#print axioms op114_n06c_table_thirteen
#print axioms op114_n06c_table_fourteen
#print axioms op114_n06c_table_fifteen
#print axioms op114_n06c_table_sixteen
#print axioms op114_n06c_table_seventeen
#print axioms op114_n06c_table_eighteen
#print axioms op114_n06c_table_nineteen
#print axioms op114_n06c_table_twenty
#print axioms op114_n06c_table_twentyone
#print axioms op114_n06c_table_twentytwo
#print axioms op114_n06c_table_twentythree
#print axioms op114_n06c_table_twentyfour
#print axioms op114_n06c_table_twentyfive
#print axioms op114_n06c_table_twentysix
#print axioms op114_n06c_table_twentyseven
#print axioms op114_n06c_table_twentyeight
#print axioms op114_n06c_table_twentynine
#print axioms op114_n06c_table_thirty
#print axioms op114_n06c_table_thirtyone
#print axioms op114_n06c_pairs_one
#print axioms op114_n06c_pairs_two
#print axioms op114_n06c_pairs_three
#print axioms op114_n06c_pairs_four
#print axioms op114_n06c_pairs_five
#print axioms op114_n06c_pairs_six
#print axioms op114_n06c_pairs_seven
#print axioms op114_n06c_pairs_eight
#print axioms op114_n06c_pairs_nine
#print axioms op114_n06c_pairs_ten
#print axioms op114_n06c_pairs_eleven
#print axioms op114_n06c_pairs_twelve
#print axioms op114_n06c_pairs_thirteen
#print axioms op114_n06c_pairs_fourteen
#print axioms op114_n06c_pairs_fifteen
#print axioms op114_n06c_pairs_sixteen
#print axioms op114_n06c_pairs_seventeen
#print axioms op114_n06c_pairs_eighteen
#print axioms op114_n06c_pairs_nineteen
#print axioms op114_n06c_pairs_twenty
#print axioms op114_n06c_pairs_twentyone
#print axioms op114_n06c_pairs_twentytwo
#print axioms op114_n06c_pairs_twentythree
#print axioms op114_n06c_pairs_twentyfour
#print axioms op114_n06c_pairs_twentyfive
#print axioms op114_n06c_pairs_twentysix
#print axioms op114_n06c_pairs_twentyseven
#print axioms op114_n06c_pairs_twentyeight
#print axioms op114_n06c_pairs_twentynine
#print axioms op114_n06c_pairs_thirty
#print axioms op114_n06c_pairs_thirtyone
#print axioms op114_n06c_row_cuts
#print axioms op114_n06c_row_cuts_81
#print axioms op114_n06c_exit_bound
#print axioms op114_n06c_exit_bound_81
#print axioms op114_n06c_world_three_exit_81
#print axioms op114_n06c_world_three_exit
#print axioms op114_n06c_tree_table
#print axioms op114_n06c_tree_three
#print axioms op114_n06c_sizes_by_seed
#print axioms op114_n06c_sizes_table
