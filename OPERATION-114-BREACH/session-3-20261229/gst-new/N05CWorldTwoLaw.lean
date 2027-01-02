/-
N05CWorldTwoLaw.lean — seat N05C (round 5), OPERATION 114.
THEME: WORLD TWO — every chart `(2, k)` of the second world with an origin `1 ≤ m < 81` has an exit (no complete-bad
orbit, a Navigation witness for the parent world), and the world-two tables (seeds and seed tails of the cuts, the
depth-3 seeded trees of the nine non-uniform cuts, the sizes by seed, the exit tables of the cuts `k = 1..18`, the
leaving table of the twisted classes `m · 4^9`).

Repository mathematics only.  Objects: the monolith `ErdosTernary2.lean` (`c` L255, `lte_identity` L371, `gstCarry`
L4766, `gstDigit` L4769, `gstNavigationConstant` L5102, `gstAffineMulCarry` L6777, `gst_omega_parent_projection`
L6925, `gst_omega_gate_polynomial_zero_iff` L6943, `gst_omega_gate_zero_closes_parent` L6973,
`GSTOmegaInfiniteBadTrace` L7035, `GSTOmegaBadPrefix` L7161), R6 (`op114_r6_residue_mod`), N02C
(`op114_n02c_aux_residue_cell`, `op114_n02c_aux_chart_seed`), N03B (`op114_n3b_aux_affine_residue`), N03C (`op114_n03c_term`, `op114_n03c_block`,
`op114_n03c_chartNumber`, `op114_n03c_cellB`, `op114_n03c_gate_iff_cellB`, `op114_n03c_aux_c_mod_three`), N03D
(`op114_n03d_gf`, `op114_n03d_odometer_free`, `op114_n03d_aux_gf_congr`, `op114_n03d_aux_c_stable`,
`op114_n03d_tree_twist`, `op114_n03d_exit_below_leaving`, `op114_n03d_exit_closes`), N04C (the seeded tree
`op114_n04c_freeB`, `op114_n04c_N`, `op114_n04c_N_unit`, `op114_n04c_badPrefix_iff_class`, `op114_n04c_freeB_scale`,
`op114_n04c_aux_mem_of_filter`, and the modular devices `op114_n04c_chooseF`, `op114_n04c_cmod`,
`op114_n04c_chooseF_eq`, `op114_n04c_cmod_eq`, `op114_n04c_aux_pow_mod`), A2 (`op114_a2_choose`, `op114_a2_sum`).
Mathlib is used inside proofs only (`omega`, `Nat.*` lemmas, `List.*` lemmas, `Finset`, `decide` on closed numerals).

WORLD TWO.  `c 2 = 9709`, so `4 · c 2 = 38836` lies between `3^9 = 19683` and `3^10 = 59049`: the cuts `k = 1..9`
are the non-uniform charts of world two (seeds `ε = 1, 3, 2, 3, 3, 1, 1, 1, 1`, seed tails `3236, 1078, 359, 119,
39, 13, 4, 1, 0`) and the uniform charts start at `k = 10` (§0).  The multiplier of the world is `4^(3^2) = 4^9 =
262144`.  By N03D's twist the orbit of a uniform chart `(2, k)` at the indices `≤ t ≤ k + 2` is the odometer tree
twisted by `262144`; the leaving table (§1) shows that every class `m · 262144`, `1 ≤ m < 81`, has left the odometer
tree by scale 21, so every chart with `k ≥ 19` exits at an index `≤ 21`.  The cuts `k = 1..18` are decided through
N03C's chart numbers of order `n` on the modular devices (§2): every origin `1 ≤ m ≤ 81` has a gate cell of the
chart number of order `n(k)` at a row `< 32`.

KERNEL DEVICES.  Every table is split so that the kernel's recursion depth stays small: the origins `1..81` in four
blocks of twenty, the rows `< 32` in two blocks of sixteen, the rows `≤ 21` of the leaving table in two blocks of
eleven.  The chart number of order `n` of the chart `(2, k)` reads the tower value `c (2 + k)` modulo `3^(j+1)` at
row `j`; instead of the recursion of N04C's `op114_n04c_cmod` (nineteen nested steps for `k = 18` inside every cell)
the device of §2 takes the residue `c (2 + k) mod 3^32` as an argument, and the eighteen residues are fed as numerals
certified by the kernel (`op114_n05c_cres_*`, §2; the numerals are computed by the calculation script).  Every
exponent the kernel evaluates is at most 41 (`3 ^ (2 · 19 + 1)` inside `op114_n04c_cmod 21 22`); the powers of
three of the devices are capped at `3^L` with `L ≤ 32`.

DUPLICATE CHECK (dupcheck.sh on the newest branch `e63abce8`, plus the digests; nearest statements, none restated):
  * `GSTOmegaInfiniteBadTrace 2`       → nothing on the branch.  Nearest: N04C `op114_n04c_world_one_exit` (world
                                         one, origins `< 27`), N03B `op114_n3b_uniform_two` (world two, the four
                                         classes 10, 15, 18, 23 mod 27, `k ≥ 8`), N02C `op114_n02c_not_bad_trace` /
                                         `_parent_witness` (the classes 5, 10 mod 27, weak charts), N03C
                                         `op114_n03c_not_bad_one_four` (the chart (1,4)).  §3 proves EVERY origin
                                         `1 ≤ m < 81` of EVERY chart `(2, k)`, `k ≥ 1`: new.
  * `GSTNavigationWitness (gstNavigationConstant 2` → nothing on the branch: new (§3).
  * `op114_n04c_exitRow|aux_exit_of_table` → N04C `op114_n04c_aux_exit_of_table` (world one; the order is the row
                                         range; the tower value by the nested recursion).  §2: the exit bridge for
                                         every world `s`, the row range 32 apart from the order, the explicit
                                         residue: a generalization, new.
  * `[Ll]eav`                          → N04C `op114_n04c_leave_table` / `_leave_thirteen` (classes `64 m`,
                                         `m < 27`, scale 13).  §1: the classes `262144 m`, `m < 81`, scale 21: new.
  * `tree_twist|odometer_free`         → N03D `op114_n03d_tree_twist` (general `s`).  `op114_n05c_twist` is the
                                         world-two instance with the numeral `262144` (a bridge, labelled instance).
  * `GSTOmegaBadPrefix 2 k m 3 ↔ m % 27 ∈` → N4 `op114_n4_first_block_2_1 .. _2_4`, `_2_10` (the cuts 1..4 and 10),
                                         N03B `op114_n3b_exit_classes_2_5 .. _2_8` (the exit classes of the cuts
                                         5..8), N03D `op114_n03d_survivors_three_two` (the uniform charts).  §4
                                         states the depth-3 survivor classes of ALL nine non-uniform cuts through
                                         N04C's seeded tree with the scale value `c 2`; the list of the weak chart
                                         `(2, 9)` is on no table of the branch: new.
  * `op114_n04c_N .* = 1[248]|sizes.*seed` → N04C `op114_n04c_sizes_three/_two/_one` (the three charts (1,1), (1,2),
                                         (1,3)).  §4: the sizes at depths 1, 2, 3 for EVERY seed `e ≤ 3`, every
                                         seed tail and every scale value `≡ 1 (mod 3)`: a generalization, new; and
                                         the world-two size table.
  * `4 \* c 2 < 3 ^ k ↔`              → nothing; N4 `op114_n4_uniform_first_block2` takes the inequality as a
                                         hypothesis.  `op114_n05c_uniform_iff` decides it: new.
  * `c 2 = 9709`                       → `probes_pg_c2` (PROBESPG, a probe file); used inline by `decide`, not
                                         restated as a theorem.
  * `262144|4 ^ (3 ^ 2)|op114_n05c`    → nothing on the branch (the prefix is free).
  Why every theorem below is new: the exit theorem of world two, its tables (seeds, residues, exit tables, leaving
  table), the exit bridge on explicit residues for every world, the sizes of the seeded trees by seed, and the
  depth-3 trees of the nine non-uniform cuts of world two exist in no file of the branch; the two instances of N03D
  (the twist at `s = 2`) are labelled as bridges.

CALCULATION (`scripts/swarm/calc/N05CWorldTwoLaw.py`, `python3 -I`, ALL CHECKS PASSED on 2027-01-02):
  * chart data: `c 2 = 9709`, `c 3 = 222399981598543`, `4 · c 2 = 38836`, `3^9 = 19683 < 4 c 2 < 59049 = 3^10`,
    `4^9 = 262144 = 1 + 27 · 9709` (fact 8), `4^9 ≡ 1 (mod 27)`, `4^9 ≡ 28 (mod 81)`, `4^9 ≡ 433 (mod 729)`;
    seeds `ε_k` for `k = 0..10`: `0, 1, 3, 2, 3, 3, 1, 1, 1, 1, 0`; seed tails `c 2 / 3^k`: `9709, 3236, 1078, 359,
    119, 39, 13, 4, 1, 0, 0`.  Fact 2 (parent display) 96 instances, fact 9 (parent rows `k + j` = seeded cells of
    `X` with the seed `ε`) 1260 cells, fact 16 (uniform charts, `X = m V`) 1566 instances.
  * FIRST EXIT INDEX of the origin `m < 81` in the chart `(2, k)`, `k = 1..19`, rows `< 60` (m = 1..26):
      k= 1: 8 6 1 1 5 6 3 6 3 9 4 1 1 19 3 9 2 9 17 2 1 1 10 3 2 12
      k= 2: 0 5 2 0 2 8 0 2 6 0 7 3 0 4 17 0 6 7 0 3 5 0 7 4 0 7
      k= 3: 1 7 5 2 16 6 4 3 1 1 8 6 12 4 7 3 7 1 1 14 5 6 2 4 3 2
      k= 4: 4 5 0 5 6 0 4 3 0 9 2 0 11 2 0 2 13 0 2 6 0 6 3 0 4 15
      k= 5: 9 0 4 15 0 3 6 0 27 4 0 19 6 0 5 2 0 10 2 0 2 5 0 2 17 0
      k= 6: 3 2 26 18 4 9 1 1 3 5 24 5 6 13 4 1 1 3 8 21 2 4 7 2 1 1
      k= 7: 25 8 2 4 3 2 1 1 14 5 2 5 3 12 4 1 1 10 8 3 4 3 7 9 1 1
      k= 8: 1 1 13 4 3 9 3 8 21 1 1 5 3 10 2 10 5 2 1 1 4 3 2 9 16 8
      k= 9: 12 8 20 4 1 1 3 8 20 2 4 5 2 1 1 10 5 2 8 9 4 3 1 1 13 8
      k=10: 19 0 19 4 0 1 3 0 17 2 0 5 2 0 1 10 0 2 8 0 4 3 0 1 15 0
      k=11: 18 0 16 4 0 1 3 0 20 2 0 5 2 0 1 10 0 2 8 0 4 3 0 1 20 0
      k=12: 15 0 19 4 0 1 3 0 29 2 0 5 2 0 1 10 0 2 8 0 4 3 0 1 14 0
      k=13: 18 0 28 4 0 1 3 0 25 2 0 5 2 0 1 10 0 2 8 0 4 3 0 1 14 0
      k=14: 27 0 24 4 0 1 3 0 20 2 0 5 2 0 1 10 0 2 8 0 4 3 0 1 14 0
      k=15..18: the same as k=14 with m=1: 23, 18, 18, 18;  k=19 as k=18.
    Maximal first-exit index over `1 ≤ m < 81`: k = 1..18: 19, 21, 21, 23, 27, 26, 27, 22, 20, 21, 30, 29, 28,
    30, 23, 21, 21, 21 (maximum 30 at k = 11, 14: m = 27, 52); for `k ≥ 19` the exit index is at most 21.  Every
    origin `1 ≤ m < 81` of every chart `(2, k)`, `k = 1..19`, leaves the bad set below index 60.  The origin 0
    exits at index 3, 2, 1, 0 in the charts `k = 1..4` (seed tails `3236, 1078, 359, 119`) and in no chart `k ≥ 5`.
  * THE TWIST: leaving scales `t(m · 4^9)`, `m = 1..26`: 18, 0, 19, 4, 0, 1, 3, 0, 20, 2, 0, 5, 2, 0, 1, 10, 0, 2, 8,
    0, 4, 3, 0, 1, 14, 0 (maximum 20 at m = 9; `m = 27`: 21; maximum over `m < 81`: 21 at m = 27); the row shift
    `t(3 r) = t(r) + 1` (18, 19, 20, 21 for `m = 1, 3, 9, 27`).  On the uniform charts `10 ≤ k ≤ 13` the survivor
    at depth `J ≤ s + k + 1` is the twisted class `m · 4^9` gate-free at scale `J − 1` (1566 instances); the exit
    index is at most the leaving scale whenever `t ≤ s + k` (755 instances).  The twist alone closes the origins
    `< 27` from `k = 18` and the origins `< 81` from `k = 19` on; the cuts `k = 1..18` are decided by tables.
  * EXIT TABLES through N03C's chart numbers: the order `n(k)` with entry row `n (k + 3) ≥ 32` and every origin
    `1 ≤ m ≤ 81` exiting below row 32: k = 1..18: n = 8, 7, 6, 5, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2.  The
    device on the literal residues `c (2 + k) mod 3^32` agrees with N03C's chart number at all 46656 cells
    (`k ≤ 18`, `m ≤ 81`, rows `< 32`).  Residues `c (2 + k) mod 3^32`, k = 1..18: 222399981598543, 618413013622618,
    1306413953890558, 1701940287201100, 415799989736803, 1083013541285065, 208337901912655, 623897464024681,
    470726356538086, 383706211637131, 1622064186111895, 301701903616438, 1053234301852033, 1248920175612328,
    1835977796893213, 1744130471884027, 1468588496856469, 641962571773795; `c 21 mod 3^22 = 10695705685` (the
    leaving table): all equal to N04C's modular recursion at every precision `L ≤ 32`.
  * SEEDED TREES of the cuts `(2, k)`, sizes at depths 1..6: seeds 1, 2 (k = 1, 3, 6, 7, 8, 9): 3, 7, 18, 44, 110,
    272; seed 3 (k = 2, 4, 5): 2, 6, 14, 36, 88, 220; seed 0 (k ≥ 10): 2, 5, 12, 30, 74, 184.  Depth-3 survivor
    classes (mod 27), k = 1..9: see `op114_n05c_T` (the lists of k = 1..4 are N4's `op114_n4_S1 2 k`, the lists of
    k = 5..8 are the complements of N03B's exit classes; k = 9 is new: 18 classes); the uniform charts have N03D's
    twelve classes.  The orbit survivor at depth `J ≤ 3` is the seeded survivor of `(ε, z, c 2)` (364 instances)
    and at depth `J ≤ s + k + 1` the seeded survivor of the order-one unit (1386 instances).  Canonical sizes
    `(e, 0, 1)` at depths 1, 2, 3: seed 0: 2, 5, 12; seed 3: 2, 6, 14; seeds 1, 2: 3, 7, 18.

THE TARGET IS NOT PROVED HERE.  Residual termination (`GSTResidualOmegaTermination` L7058) and the target remain
unproved inputs; the gate socket of N03D / N03A stays an unproved input.  What remains unproved by this file:
(i) the exit of the charts `(2, k)` for the origins `m ≥ 81` and of EVERY chart of the worlds `s ≥ 3`; (ii) the
indices beyond the rows `< 32` of the tables and beyond the leaving scale 21 for the general chart; (iii) a closed
formula for the sizes of the seeded trees beyond depth 3 (the sequences 3, 7, 18, … and 2, 6, 14, … are decided
to depth 3 only); (iv) why the seeds one and two give the same sizes.
-/
-- LABELS: every theorem is preceded by a `-- LABEL: NEW` line; the auxiliary lemmas carry `aux` in their name.
-- No sorry / admit / axiom / native_decide / set_option.  `decide` only on closed numerals; every table is a
-- `List.all` over closed lists in blocks of at most twenty (never a `∀ k < N` with N > 501).
import ErdosTernary2
import N03CBlockLaw
import N03DOrbitTreeLaw
import N04CSeededTreeLaw

/-! ## §0 World two: the tower value, the multiplier, the seeds and the uniform cut -/

/-- THE MULTIPLIER OF WORLD TWO: `4 ^ (3 ^ 2) = 4 ^ 9 = 262144` (the power identity `lte_identity` at `s = 2`:
`262144 = 1 + 27 · c 2` with `c 2 = 9709`).  LABEL: NEW (`lte_identity` × kernel numeral). -/
-- LABEL: NEW
theorem op114_n05c_power : (4 : Nat) ^ (3 ^ 2) = 262144 := by
  rw [lte_identity 2 (by decide)]
  decide

/-- THE UNIFORM CUTS OF WORLD TWO are exactly the cuts `k ≥ 10`: `4 · c 2 = 38836` lies between `3^9` and `3^10`.
LABEL: NEW (kernel numerals × `Nat.pow_le_pow_of_le`). -/
-- LABEL: NEW
theorem op114_n05c_uniform_iff (k : Nat) : 4 * c 2 < 3 ^ k ↔ 10 ≤ k := by
  have hc2 : c 2 = 9709 := by decide
  have h9 : (3 : Nat) ^ 9 = 19683 := by decide
  have h10 : (3 : Nat) ^ 10 = 59049 := by decide
  constructor
  · intro h
    by_contra hk
    have hle : 3 ^ k ≤ 3 ^ 9 := Nat.pow_le_pow_of_le (by decide : 1 < 3) (by omega : k ≤ 9)
    rw [h9] at hle
    omega
  · intro h
    have hle : 3 ^ 10 ≤ 3 ^ k := Nat.pow_le_pow_of_le (by decide : 1 < 3) (by omega : 10 ≤ k)
    rw [h10] at hle
    omega

/-- THE SEEDS AND SEED TAILS OF THE CUTS OF WORLD TWO, `k = 0..10`: seeds `0, 1, 3, 2, 3, 3, 1, 1, 1, 1, 0`, seed
tails `9709, 3236, 1078, 359, 119, 39, 13, 4, 1, 0, 0`.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_seed_table :
    ((List.range 11).map (fun k => (4 * (c 2 % 3 ^ k)) / 3 ^ k) = [0, 1, 3, 2, 3, 3, 1, 1, 1, 1, 0]) ∧
      ((List.range 11).map (fun k => c 2 / 3 ^ k) = [9709, 3236, 1078, 359, 119, 39, 13, 4, 1, 0, 0]) := by
  decide

/-! ## §1 The twist of world two and the leaving table of the classes `m · 262144` -/

/-- THE TWIST OF WORLD TWO (instance of N03D's `op114_n03d_tree_twist` at `s = 2`): on a uniform chart `(2, k)`,
for `t ≤ k + 2` the orbit is bad at the indices `≤ t` exactly when the twisted class `m · 4^9 = m · 262144` is
gate-free on the odometer tree at scale `t`.  LABEL: NEW (instance; bridge). -/
-- LABEL: NEW (instance)
theorem op114_n05c_twist (k m t : Nat) (hk : 4 * c 2 < 3 ^ k) (ht : t ≤ k + 2) :
    GSTOmegaBadPrefix 2 k m (t + 1) ↔ op114_n03d_odometer_free (m * 262144) t := by
  calc GSTOmegaBadPrefix 2 k m (t + 1) ↔ op114_n03d_odometer_free (m * 4 ^ (3 ^ 2)) t :=
        op114_n03d_tree_twist 2 k m t (by decide) hk (by omega : t ≤ 2 + k)
    _ ↔ op114_n03d_odometer_free (m * 262144) t := by rw [op114_n05c_power]

/-- The residue of the tower at scale 21: `c 21 mod 3^22` by N04C's modular recursion (the leaving table reads the
odometer `r · c 21` through this residue).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_twentyone : op114_n04c_cmod 21 22 = 10695705685 := by
  decide

/-- The gate flag of the twisted class `m · 262144` on the odometer at scale 21 (residue `10695705685` of `c 21`).
LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n05c_tgate (m j : Nat) : Bool :=
  decide (gstDigit (m * 262144 * 10695705685) j = 2 ∧
    (gstCarry (m * 262144 * 10695705685) j = 0 ∨ gstCarry (m * 262144 * 10695705685) j = 3))

/-- The leaving flag of the twisted class at scale 21: a gate at a row `≤ 21`, in two blocks of eleven rows.
LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n05c_leaveB (m : Nat) : Bool :=
  ((List.range 11).any (fun j => op114_n05c_tgate m j) ||
    (List.range 11).any (fun j => op114_n05c_tgate m (j + 11)))

/-- The leaving flag decides the exit of the twisted class from the odometer tree at scale 21.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n05c_leaveB_iff (m : Nat) :
    op114_n05c_leaveB m = true ↔ ∃ j, j < 22 ∧ op114_n05c_tgate m j = true := by
  unfold op114_n05c_leaveB
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro (⟨j, hj, ht⟩ | ⟨j, hj, ht⟩)
    · have hj' : j < 11 := List.mem_range.1 hj
      exact ⟨j, by omega, ht⟩
    · have hj' : j < 11 := List.mem_range.1 hj
      exact ⟨j + 11, by omega, ht⟩
  · rintro ⟨j, hj, ht⟩
    rcases Nat.lt_or_ge j 11 with hlt | hge
    · exact Or.inl ⟨j, List.mem_range.2 (by omega), ht⟩
    · refine Or.inr ⟨j - 11, List.mem_range.2 (by omega), ?_⟩
      have hje : j - 11 + 11 = j := Nat.sub_add_cancel hge
      rw [hje]
      exact ht

/-- THE LEAVING TABLE OF WORLD TWO: every twisted class `m · 262144`, `1 ≤ m ≤ 80`, has a gate on the odometer at
scale 21 at a row `≤ 21` (read through the residue `c 21 mod 3^22`); the origins `1..80` in four blocks of twenty.
LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_leave_table :
    (List.range 20).all (fun i =>
      (op114_n05c_leaveB (i + 1) && op114_n05c_leaveB (i + 21) && op114_n05c_leaveB (i + 41) &&
        op114_n05c_leaveB (i + 61))) = true := by
  decide

/-- Every twisted class `m · 262144`, `1 ≤ m < 81`, has left the odometer tree by scale 21 (its odometer with `c 21`
has a gate at a row `≤ 21`).  LABEL: NEW (`op114_n05c_leave_table` × `op114_n04c_cmod_eq` × N03D
`op114_n03d_aux_gf_congr`). -/
-- LABEL: NEW
theorem op114_n05c_leave (m : Nat) (hm1 : 1 ≤ m) (hm : m < 81) :
    ¬ op114_n03d_odometer_free (m * 262144) 21 := by
  obtain ⟨q, i, hi, hq, hqi⟩ : ∃ q i, i < 20 ∧ q ≤ 3 ∧ m - 1 = 20 * q + i :=
    ⟨(m - 1) / 20, (m - 1) % 20, Nat.mod_lt _ (by decide : 0 < 20), by omega, by omega⟩
  have hall' := (List.all_eq_true).1 op114_n05c_leave_table i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true] at hall'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hall'
  have hB : op114_n05c_leaveB m = true := by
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
  obtain ⟨j, hj, ht⟩ := (op114_n05c_leaveB_iff m).1 hB
  unfold op114_n05c_tgate at ht
  have hgate : gstDigit (m * 262144 * 10695705685) j = 2 ∧
      (gstCarry (m * 262144 * 10695705685) j = 0 ∨ gstCarry (m * 262144 * 10695705685) j = 3) :=
    decide_eq_true_iff.1 ht
  intro hfree
  unfold op114_n03d_odometer_free at hfree
  have hres : op114_n04c_cmod 21 22 % 3 ^ 22 = c 21 % 3 ^ 22 := by
    rw [op114_n04c_cmod_eq]
    exact Nat.mod_mod _ _
  have hcongr : (m * 262144 * c 21) % 3 ^ 22 = (m * 262144 * 10695705685) % 3 ^ 22 := by
    have h1 : (m * 262144 * c 21) % 3 ^ 22 = (m * 262144 * op114_n04c_cmod 21 22) % 3 ^ 22 :=
      (Nat.ModEq.mul (Nat.ModEq.refl (m * 262144)) hres).symm
    rw [op114_n05c_cres_twentyone] at h1
    exact h1
  exact (op114_n03d_aux_gf_congr _ _ _ hcongr).1 hfree j hj hgate

/-- EVERY UNIFORM CHART `(2, k)` WITH `k ≥ 19` EXITS: the first block of the child reaches the leaving scale 21 of
every twisted class `m · 262144`, `1 ≤ m < 81` (N03D's twist at `s = 2`).  LABEL: NEW (N03D
`op114_n03d_exit_closes` × `op114_n05c_leave`). -/
-- LABEL: NEW
theorem op114_n05c_exit_nineteen (k m : Nat) (hk : 19 ≤ k) (hm1 : 1 ≤ m) (hm : m < 81) :
    ¬ GSTOmegaInfiniteBadTrace 2 k m ∧ GSTNavigationWitness (gstNavigationConstant 2 (1 + 3 ^ k * m)) := by
  have hu : 4 * c 2 < 3 ^ k := (op114_n05c_uniform_iff k).2 (by omega)
  apply op114_n03d_exit_closes 2 k m 21 (by decide) hu (by omega : 21 ≤ 2 + k)
  rw [op114_n05c_power]
  exact op114_n05c_leave m hm1 hm

/-! ## §2 The exit tables through N03C's chart numbers on explicit tower residues -/

/-- The modular term of order `i` of the world `t` on an explicit tower residue `ct` (read modulo `3^L`; the power
of three is capped at `3^L`, so every exponent the kernel evaluates is at most `L`).  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n05c_termG (ct t m i L : Nat) : Nat :=
  op114_n04c_chooseF m i * 3 ^ (if (t + 1) * i - t - 1 ≤ L then (t + 1) * i - t - 1 else L) * (ct % 3 ^ L) ^ i

/-- The modular block of order `n` on the explicit residue.  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n05c_blockG (ct t m n L : Nat) : Nat := op114_a2_sum (fun i => op114_n05c_termG ct t m i L) n

/-- The modular chart number of order `n` of the chart `(s, k, m)` on the explicit residue `ct` of `c (s + k)`.
LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n05c_chartNumberG (ct s k m n L : Nat) : Nat :=
  c s / 3 ^ k + (1 + 3 ^ (s + 1) * c s) * op114_n05c_blockG ct (s + k) m n L

/-- The term on the explicit residue is N03C's term modulo `3^L` when `ct ≡ c t (mod 3^L)`.  LABEL: NEW (N04C
`op114_n04c_chooseF_eq`, `op114_n04c_aux_pow_mod`). -/
-- LABEL: NEW
theorem op114_n05c_termG_congr (ct t m i L : Nat) (h : ct % 3 ^ L = c t % 3 ^ L) :
    op114_n05c_termG ct t m i L % 3 ^ L = op114_n03c_term t m i % 3 ^ L := by
  unfold op114_n05c_termG op114_n03c_term
  have hc : op114_n04c_chooseF m i % 3 ^ L = op114_a2_choose m i % 3 ^ L := by
    rw [op114_n04c_chooseF_eq]
  have h3 : 3 ^ (if (t + 1) * i - t - 1 ≤ L then (t + 1) * i - t - 1 else L) % 3 ^ L =
      3 ^ ((t + 1) * i - t - 1) % 3 ^ L := by
    by_cases hl : (t + 1) * i - t - 1 ≤ L
    · rw [if_pos hl]
    · rw [if_neg hl, Nat.mod_self,
        Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 (by omega : L ≤ (t + 1) * i - t - 1))]
  have hm : ct % 3 ^ L % 3 ^ L = c t % 3 ^ L := by
    rw [Nat.mod_mod]
    exact h
  exact Nat.ModEq.mul (Nat.ModEq.mul hc h3) (op114_n04c_aux_pow_mod _ _ L i hm)

/-- The block on the explicit residue is N03C's block modulo `3^L`.  LABEL: NEW (induction on the order). -/
-- LABEL: NEW
theorem op114_n05c_blockG_congr (ct t m L : Nat) (h : ct % 3 ^ L = c t % 3 ^ L) : ∀ n : Nat,
    op114_n05c_blockG ct t m n L % 3 ^ L = op114_n03c_block t m n % 3 ^ L
  | 0 => rfl
  | n + 1 => by
      show (op114_n05c_blockG ct t m n L + op114_n05c_termG ct t m (n + 1) L) % 3 ^ L =
        (op114_n03c_block t m n + op114_n03c_term t m (n + 1)) % 3 ^ L
      exact Nat.ModEq.add (op114_n05c_blockG_congr ct t m L h n) (op114_n05c_termG_congr ct t m (n + 1) L h)

/-- THE CHART NUMBER ON THE EXPLICIT RESIDUE IS N03C'S CHART NUMBER MODULO `3^L`.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n05c_chartNumberG_congr (ct s k m n L : Nat) (h : ct % 3 ^ L = c (s + k) % 3 ^ L) :
    op114_n05c_chartNumberG ct s k m n L % 3 ^ L = op114_n03c_chartNumber s k m n % 3 ^ L := by
  show (c s / 3 ^ k + (1 + 3 ^ (s + 1) * c s) * op114_n05c_blockG ct (s + k) m n L) % 3 ^ L =
    (c s / 3 ^ k + (1 + 3 ^ (s + 1) * c s) * op114_n03c_block (s + k) m n) % 3 ^ L
  exact Nat.ModEq.add (Nat.ModEq.refl _)
    (Nat.ModEq.mul (Nat.ModEq.refl _) (op114_n05c_blockG_congr ct (s + k) m L h n))

/-- The cell flag of the chart number on the explicit residue is the cell flag of N03C's chart number.  LABEL: NEW
(N02C `op114_n02c_aux_residue_cell` × N03B `op114_n3b_aux_affine_residue`). -/
-- LABEL: NEW
theorem op114_n05c_cellB_chartNumberG (ct D s k m n j : Nat)
    (h : ct % 3 ^ (j + 1) = c (s + k) % 3 ^ (j + 1)) :
    op114_n03c_cellB D (op114_n05c_chartNumberG ct s k m n (j + 1)) j =
      op114_n03c_cellB D (op114_n03c_chartNumber s k m n) j := by
  unfold op114_n03c_cellB
  apply decide_eq_decide.2
  obtain ⟨hl, hd, _⟩ := op114_n02c_aux_residue_cell _ _ j (op114_n05c_chartNumberG_congr ct s k m n (j + 1) h)
  rw [hd, op114_n3b_aux_affine_residue _ _ _ j hl]

/-- The cell flag of the modular chart number (explicit residue) at row `j`.  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n05c_cellG (ct s k m n j : Nat) : Bool :=
  op114_n03c_cellB ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n05c_chartNumberG ct s k m n (j + 1)) j

/-- The exit flag at the rows `< 32` of the modular chart number of order `n` (two blocks of sixteen rows).
LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n05c_exitRow (ct s k m n : Nat) : Bool :=
  ((List.range 16).any (fun j => op114_n05c_cellG ct s k m n j) ||
    (List.range 16).any (fun j => op114_n05c_cellG ct s k m n (j + 16)))

/-- The exit flag decides the presence of a gate cell at a row `< 32`.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n05c_exitRow_iff (ct s k m n : Nat) :
    op114_n05c_exitRow ct s k m n = true ↔ ∃ j, j < 32 ∧ op114_n05c_cellG ct s k m n j = true := by
  unfold op114_n05c_exitRow
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro (⟨j, hj, hc⟩ | ⟨j, hj, hc⟩)
    · have hj' : j < 16 := List.mem_range.1 hj
      exact ⟨j, by omega, hc⟩
    · have hj' : j < 16 := List.mem_range.1 hj
      exact ⟨j + 16, by omega, hc⟩
  · rintro ⟨j, hj, hc⟩
    rcases Nat.lt_or_ge j 16 with hlt | hge
    · exact Or.inl ⟨j, List.mem_range.2 (by omega), hc⟩
    · refine Or.inr ⟨j - 16, List.mem_range.2 (by omega), ?_⟩
      have hje : j - 16 + 16 = j := Nat.sub_add_cancel hge
      rw [hje]
      exact hc

/-- The exit from a gate cell of the modular chart number on the residue of `c (s + k)` at a row `< 32` of any
world `s`: a gate cell at a row below the entry row `n (s + k + 1)` of the order closes the chart.  LABEL: NEW
(auxiliary; N03C `op114_n03c_gate_iff_cellB` × `op114_n05c_cellB_chartNumberG` × L6973). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05c_aux_exit_of_row (s k m n j : Nat) (hs : 1 ≤ s) (hj : j < 32)
    (hn : 32 ≤ n * (s + k + 1)) (h : op114_n05c_cellG (op114_n04c_cmod (s + k) 32) s k m n j = true) :
    ¬ GSTOmegaInfiniteBadTrace s k m ∧ GSTNavigationWitness (gstNavigationConstant s (1 + 3 ^ k * m)) := by
  have hres : op114_n04c_cmod (s + k) 32 % 3 ^ (j + 1) = c (s + k) % 3 ^ (j + 1) := by
    rw [op114_n04c_cmod_eq]
    exact (op114_r6_residue_mod (c (s + k)) 32 (j + 1) (by omega : j + 1 ≤ 32)).symm
  have hcell : op114_n03c_cellB ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j = true := by
    rw [← op114_n05c_cellB_chartNumberG _ _ s k m n j hres]
    exact h
  have h0 : GSTOmegaGatePolynomial (gstOmega s k m j) = 0 :=
    (op114_n03c_gate_iff_cellB s k m n j hs (by omega : j < n * (s + k + 1))).2 hcell
  exact ⟨fun hbad => hbad j h0, gst_omega_gate_zero_closes_parent s k m hs ⟨j, h0⟩⟩

/-- A gate index closes the chart: no complete-bad orbit and a Navigation witness for the parent world.  LABEL: NEW
(auxiliary; L6973). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05c_aux_exit_of_zero (s k m : Nat) (hs : 1 ≤ s)
    (h : ∃ j, GSTOmegaGatePolynomial (gstOmega s k m j) = 0) :
    ¬ GSTOmegaInfiniteBadTrace s k m ∧ GSTNavigationWitness (gstNavigationConstant s (1 + 3 ^ k * m)) := by
  obtain ⟨j, h0⟩ := h
  exact ⟨fun hbad => hbad j h0, gst_omega_gate_zero_closes_parent s k m hs ⟨j, h0⟩⟩

/-- A decided exit table of the chart `(2, k)` over the origins `1..81` (four blocks of twenty) through the modular
chart number of order `n` on the residue `ct = c (2 + k) mod 3^32`: every origin `1 ≤ m < 81` has its gate at an
index `< 32`.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05c_aux_row_of_table (ct k n : Nat) (hct : op114_n04c_cmod (2 + k) 32 = ct)
    (hn : 32 ≤ n * (2 + k + 1))
    (hall : (List.range 20).all (fun i =>
      (op114_n05c_exitRow ct 2 k (i + 1) n && op114_n05c_exitRow ct 2 k (i + 21) n &&
        op114_n05c_exitRow ct 2 k (i + 41) n && op114_n05c_exitRow ct 2 k (i + 61) n)) = true)
    (m : Nat) (hm1 : 1 ≤ m) (hm : m < 81) :
    ∃ j, j < 32 ∧ GSTOmegaGatePolynomial (gstOmega 2 k m j) = 0 := by
  obtain ⟨q, i, hi, hq, hqi⟩ : ∃ q i, i < 20 ∧ q ≤ 3 ∧ m - 1 = 20 * q + i :=
    ⟨(m - 1) / 20, (m - 1) % 20, Nat.mod_lt _ (by decide : 0 < 20), by omega, by omega⟩
  have hall' := (List.all_eq_true).1 hall i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true] at hall'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hall'
  have hrow : op114_n05c_exitRow ct 2 k m n = true := by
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
  obtain ⟨j, hj, hc⟩ := (op114_n05c_exitRow_iff ct 2 k m n).1 hrow
  have hres : op114_n04c_cmod (2 + k) 32 % 3 ^ (j + 1) = c (2 + k) % 3 ^ (j + 1) := by
    rw [op114_n04c_cmod_eq]
    exact (op114_r6_residue_mod (c (2 + k)) 32 (j + 1) (by omega : j + 1 ≤ 32)).symm
  have hcell : op114_n03c_cellB ((4 * (c 2 % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber 2 k m n) j = true := by
    rw [← op114_n05c_cellB_chartNumberG _ _ 2 k m n j hres, hct]
    exact hc
  exact ⟨j, hj, (op114_n03c_gate_iff_cellB 2 k m n j (by decide) (by omega : j < n * (2 + k + 1))).2 hcell⟩

/-- The residues `c (2 + k) mod 3^32` of the worlds of the cuts `k = 1..18` by N04C's modular recursion (kernel-
decided; the numerals of the exit tables).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_one : op114_n04c_cmod (2 + 1) 32 = 222399981598543 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_two : op114_n04c_cmod (2 + 2) 32 = 618413013622618 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_three : op114_n04c_cmod (2 + 3) 32 = 1306413953890558 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_four : op114_n04c_cmod (2 + 4) 32 = 1701940287201100 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_five : op114_n04c_cmod (2 + 5) 32 = 415799989736803 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_six : op114_n04c_cmod (2 + 6) 32 = 1083013541285065 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_seven : op114_n04c_cmod (2 + 7) 32 = 208337901912655 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_eight : op114_n04c_cmod (2 + 8) 32 = 623897464024681 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_nine : op114_n04c_cmod (2 + 9) 32 = 470726356538086 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_ten : op114_n04c_cmod (2 + 10) 32 = 383706211637131 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_eleven : op114_n04c_cmod (2 + 11) 32 = 1622064186111895 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_twelve : op114_n04c_cmod (2 + 12) 32 = 301701903616438 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_thirteen : op114_n04c_cmod (2 + 13) 32 = 1053234301852033 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_fourteen : op114_n04c_cmod (2 + 14) 32 = 1248920175612328 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_fifteen : op114_n04c_cmod (2 + 15) 32 = 1835977796893213 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_sixteen : op114_n04c_cmod (2 + 16) 32 = 1744130471884027 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_seventeen : op114_n04c_cmod (2 + 17) 32 = 1468588496856469 := by decide

-- LABEL: NEW (kernel-decided)
theorem op114_n05c_cres_eighteen : op114_n04c_cmod (2 + 18) 32 = 641962571773795 := by decide

/-- EXIT TABLE of the chart (2,1) (seed 1, seed tail 3236): chart number of order 8, rows `< 32`, origins `1..81`.
LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_one :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 222399981598543 2 1 (i + 1) 8 && op114_n05c_exitRow 222399981598543 2 1 (i + 21) 8 &&
        op114_n05c_exitRow 222399981598543 2 1 (i + 41) 8 && op114_n05c_exitRow 222399981598543 2 1 (i + 61) 8)) = true := by
  decide

/-- EXIT TABLE of the chart (2,2) (seed 3): order 7.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_two :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 618413013622618 2 2 (i + 1) 7 && op114_n05c_exitRow 618413013622618 2 2 (i + 21) 7 &&
        op114_n05c_exitRow 618413013622618 2 2 (i + 41) 7 && op114_n05c_exitRow 618413013622618 2 2 (i + 61) 7)) = true := by
  decide

/-- EXIT TABLE of the chart (2,3) (seed 2): order 6.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_three :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 1306413953890558 2 3 (i + 1) 6 && op114_n05c_exitRow 1306413953890558 2 3 (i + 21) 6 &&
        op114_n05c_exitRow 1306413953890558 2 3 (i + 41) 6 && op114_n05c_exitRow 1306413953890558 2 3 (i + 61) 6)) = true := by
  decide

/-- EXIT TABLE of the chart (2,4) (seed 3): order 5.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_four :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 1701940287201100 2 4 (i + 1) 5 && op114_n05c_exitRow 1701940287201100 2 4 (i + 21) 5 &&
        op114_n05c_exitRow 1701940287201100 2 4 (i + 41) 5 && op114_n05c_exitRow 1701940287201100 2 4 (i + 61) 5)) = true := by
  decide

/-- EXIT TABLE of the chart (2,5) (seed 3): order 4.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_five :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 415799989736803 2 5 (i + 1) 4 && op114_n05c_exitRow 415799989736803 2 5 (i + 21) 4 &&
        op114_n05c_exitRow 415799989736803 2 5 (i + 41) 4 && op114_n05c_exitRow 415799989736803 2 5 (i + 61) 4)) = true := by
  decide

/-- EXIT TABLE of the chart (2,6) (seed 1): order 4.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_six :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 1083013541285065 2 6 (i + 1) 4 && op114_n05c_exitRow 1083013541285065 2 6 (i + 21) 4 &&
        op114_n05c_exitRow 1083013541285065 2 6 (i + 41) 4 && op114_n05c_exitRow 1083013541285065 2 6 (i + 61) 4)) = true := by
  decide

/-- EXIT TABLE of the chart (2,7) (seed 1): order 4.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_seven :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 208337901912655 2 7 (i + 1) 4 && op114_n05c_exitRow 208337901912655 2 7 (i + 21) 4 &&
        op114_n05c_exitRow 208337901912655 2 7 (i + 41) 4 && op114_n05c_exitRow 208337901912655 2 7 (i + 61) 4)) = true := by
  decide

/-- EXIT TABLE of the chart (2,8) (seed 1, the last non-weak chart): order 3.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_eight :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 623897464024681 2 8 (i + 1) 3 && op114_n05c_exitRow 623897464024681 2 8 (i + 21) 3 &&
        op114_n05c_exitRow 623897464024681 2 8 (i + 41) 3 && op114_n05c_exitRow 623897464024681 2 8 (i + 61) 3)) = true := by
  decide

/-- EXIT TABLE of the chart (2,9) (weak, seed 1, not uniform): order 3.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_nine :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 470726356538086 2 9 (i + 1) 3 && op114_n05c_exitRow 470726356538086 2 9 (i + 21) 3 &&
        op114_n05c_exitRow 470726356538086 2 9 (i + 41) 3 && op114_n05c_exitRow 470726356538086 2 9 (i + 61) 3)) = true := by
  decide

/-- EXIT TABLE of the chart (2,10) (the first uniform chart): order 3.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_ten :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 383706211637131 2 10 (i + 1) 3 && op114_n05c_exitRow 383706211637131 2 10 (i + 21) 3 &&
        op114_n05c_exitRow 383706211637131 2 10 (i + 41) 3 && op114_n05c_exitRow 383706211637131 2 10 (i + 61) 3)) = true := by
  decide

/-- EXIT TABLE of the chart (2,11): order 3.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_eleven :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 1622064186111895 2 11 (i + 1) 3 && op114_n05c_exitRow 1622064186111895 2 11 (i + 21) 3 &&
        op114_n05c_exitRow 1622064186111895 2 11 (i + 41) 3 && op114_n05c_exitRow 1622064186111895 2 11 (i + 61) 3)) = true := by
  decide

/-- EXIT TABLE of the chart (2,12): order 3.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_twelve :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 301701903616438 2 12 (i + 1) 3 && op114_n05c_exitRow 301701903616438 2 12 (i + 21) 3 &&
        op114_n05c_exitRow 301701903616438 2 12 (i + 41) 3 && op114_n05c_exitRow 301701903616438 2 12 (i + 61) 3)) = true := by
  decide

/-- EXIT TABLE of the chart (2,13): order 2.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_thirteen :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 1053234301852033 2 13 (i + 1) 2 && op114_n05c_exitRow 1053234301852033 2 13 (i + 21) 2 &&
        op114_n05c_exitRow 1053234301852033 2 13 (i + 41) 2 && op114_n05c_exitRow 1053234301852033 2 13 (i + 61) 2)) = true := by
  decide

/-- EXIT TABLE of the chart (2,14): order 2.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_fourteen :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 1248920175612328 2 14 (i + 1) 2 && op114_n05c_exitRow 1248920175612328 2 14 (i + 21) 2 &&
        op114_n05c_exitRow 1248920175612328 2 14 (i + 41) 2 && op114_n05c_exitRow 1248920175612328 2 14 (i + 61) 2)) = true := by
  decide

/-- EXIT TABLE of the chart (2,15): order 2.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_fifteen :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 1835977796893213 2 15 (i + 1) 2 && op114_n05c_exitRow 1835977796893213 2 15 (i + 21) 2 &&
        op114_n05c_exitRow 1835977796893213 2 15 (i + 41) 2 && op114_n05c_exitRow 1835977796893213 2 15 (i + 61) 2)) = true := by
  decide

/-- EXIT TABLE of the chart (2,16): order 2.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_sixteen :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 1744130471884027 2 16 (i + 1) 2 && op114_n05c_exitRow 1744130471884027 2 16 (i + 21) 2 &&
        op114_n05c_exitRow 1744130471884027 2 16 (i + 41) 2 && op114_n05c_exitRow 1744130471884027 2 16 (i + 61) 2)) = true := by
  decide

/-- EXIT TABLE of the chart (2,17): order 2.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_seventeen :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 1468588496856469 2 17 (i + 1) 2 && op114_n05c_exitRow 1468588496856469 2 17 (i + 21) 2 &&
        op114_n05c_exitRow 1468588496856469 2 17 (i + 41) 2 && op114_n05c_exitRow 1468588496856469 2 17 (i + 61) 2)) = true := by
  decide

/-- EXIT TABLE of the chart (2,18): order 2.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_table_two_eighteen :
    (List.range 20).all (fun i =>
      (op114_n05c_exitRow 641962571773795 2 18 (i + 1) 2 && op114_n05c_exitRow 641962571773795 2 18 (i + 21) 2 &&
        op114_n05c_exitRow 641962571773795 2 18 (i + 41) 2 && op114_n05c_exitRow 641962571773795 2 18 (i + 61) 2)) = true := by
  decide

/-! ## §3 The exit of world two -/

/-- EVERY CUT `k ≤ 18` OF WORLD TWO EXITS BELOW INDEX 32: for `1 ≤ k ≤ 18` and `1 ≤ m < 81` the parent orbit of the
chart `(2, k, m)` has its Happy Gate at an index `< 32` (the eighteen exit tables of §2 on the certified residues).
LABEL: NEW (the exit tables × `op114_n05c_aux_row_of_table`). -/
-- LABEL: NEW
theorem op114_n05c_row_cuts (k m : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 18) (hm1 : 1 ≤ m) (hm : m < 81) :
    ∃ j, j < 32 ∧ GSTOmegaGatePolynomial (gstOmega 2 k m j) = 0 := by
  have hd : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨
      k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact op114_n05c_aux_row_of_table 222399981598543 1 8 op114_n05c_cres_one (by omega) op114_n05c_table_two_one m hm1 hm
  · exact op114_n05c_aux_row_of_table 618413013622618 2 7 op114_n05c_cres_two (by omega) op114_n05c_table_two_two m hm1 hm
  · exact op114_n05c_aux_row_of_table 1306413953890558 3 6 op114_n05c_cres_three (by omega) op114_n05c_table_two_three m hm1 hm
  · exact op114_n05c_aux_row_of_table 1701940287201100 4 5 op114_n05c_cres_four (by omega) op114_n05c_table_two_four m hm1 hm
  · exact op114_n05c_aux_row_of_table 415799989736803 5 4 op114_n05c_cres_five (by omega) op114_n05c_table_two_five m hm1 hm
  · exact op114_n05c_aux_row_of_table 1083013541285065 6 4 op114_n05c_cres_six (by omega) op114_n05c_table_two_six m hm1 hm
  · exact op114_n05c_aux_row_of_table 208337901912655 7 4 op114_n05c_cres_seven (by omega) op114_n05c_table_two_seven m hm1 hm
  · exact op114_n05c_aux_row_of_table 623897464024681 8 3 op114_n05c_cres_eight (by omega) op114_n05c_table_two_eight m hm1 hm
  · exact op114_n05c_aux_row_of_table 470726356538086 9 3 op114_n05c_cres_nine (by omega) op114_n05c_table_two_nine m hm1 hm
  · exact op114_n05c_aux_row_of_table 383706211637131 10 3 op114_n05c_cres_ten (by omega) op114_n05c_table_two_ten m hm1 hm
  · exact op114_n05c_aux_row_of_table 1622064186111895 11 3 op114_n05c_cres_eleven (by omega) op114_n05c_table_two_eleven m hm1 hm
  · exact op114_n05c_aux_row_of_table 301701903616438 12 3 op114_n05c_cres_twelve (by omega) op114_n05c_table_two_twelve m hm1 hm
  · exact op114_n05c_aux_row_of_table 1053234301852033 13 2 op114_n05c_cres_thirteen (by omega) op114_n05c_table_two_thirteen m hm1 hm
  · exact op114_n05c_aux_row_of_table 1248920175612328 14 2 op114_n05c_cres_fourteen (by omega) op114_n05c_table_two_fourteen m hm1 hm
  · exact op114_n05c_aux_row_of_table 1835977796893213 15 2 op114_n05c_cres_fifteen (by omega) op114_n05c_table_two_fifteen m hm1 hm
  · exact op114_n05c_aux_row_of_table 1744130471884027 16 2 op114_n05c_cres_sixteen (by omega) op114_n05c_table_two_sixteen m hm1 hm
  · exact op114_n05c_aux_row_of_table 1468588496856469 17 2 op114_n05c_cres_seventeen (by omega) op114_n05c_table_two_seventeen m hm1 hm
  · exact op114_n05c_aux_row_of_table 641962571773795 18 2 op114_n05c_cres_eighteen (by omega) op114_n05c_table_two_eighteen m hm1 hm

/-- EVERY ORIGIN BELOW 81 OF EVERY CHART OF WORLD TWO LEAVES THE BAD SET BY INDEX 32: for every cut `k ≥ 1` and
every origin `1 ≤ m < 81` the parent orbit of `(2, k, m)` has its Happy Gate at an index `< 32` (at an index `≤ 21`
for `k ≥ 19`).  LABEL: NEW (`op114_n05c_row_cuts` × N03D `op114_n03d_exit_below_leaving` × `op114_n05c_leave`). -/
-- LABEL: NEW
theorem op114_n05c_exit_bound (k m : Nat) (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hm : m < 81) :
    ∃ j, j < 32 ∧ GSTOmegaGatePolynomial (gstOmega 2 k m j) = 0 := by
  rcases Nat.lt_or_ge k 19 with hlt | hge
  · exact op114_n05c_row_cuts k m hk (by omega) hm1 hm
  · have hu : 4 * c 2 < 3 ^ k := (op114_n05c_uniform_iff k).2 (by omega)
    have hleave : ¬ op114_n03d_odometer_free (m * 4 ^ (3 ^ 2)) 21 := by
      rw [op114_n05c_power]
      exact op114_n05c_leave m hm1 hm
    obtain ⟨j, hj, h0⟩ := op114_n03d_exit_below_leaving 2 k m 21 (by decide) hu (by omega : 21 ≤ 2 + k) hleave
    exact ⟨j, by omega, h0⟩

/-- (d) THE EXIT OF WORLD TWO, ORIGINS BELOW 81: for every cut `k ≥ 1` and every origin `1 ≤ m < 81` the chart
`(2, k, m)` has no complete-bad orbit, and the parent world `Q 2 (1 + 3^k m)` has a Navigation witness.  The cuts
`k = 1..18` are kernel-decided through N03C's chart numbers (§2), every cut `k ≥ 19` exits below the leaving scale
21 through N03D's twist (§1).  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n05c_world_two_exit_81 (k m : Nat) (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hm : m < 81) :
    ¬ GSTOmegaInfiniteBadTrace 2 k m ∧ GSTNavigationWitness (gstNavigationConstant 2 (1 + 3 ^ k * m)) := by
  obtain ⟨j, -, h0⟩ := op114_n05c_exit_bound k m hk hm1 hm
  exact op114_n05c_aux_exit_of_zero 2 k m (by decide) ⟨j, h0⟩

/-- (d) THE EXIT OF WORLD TWO: for every cut `k ≥ 1` and every origin `1 ≤ m < 27` the chart `(2, k, m)` has no
complete-bad orbit, and the parent world has a Navigation witness.  LABEL: NEW (`op114_n05c_world_two_exit_81`). -/
-- LABEL: NEW
theorem op114_n05c_world_two_exit : ∀ k, 1 ≤ k → ∀ m, 1 ≤ m → m < 27 →
    ¬ GSTOmegaInfiniteBadTrace 2 k m ∧ GSTNavigationWitness (gstNavigationConstant 2 (1 + 3 ^ k * m)) :=
  fun k hk m hm1 hm => op114_n05c_world_two_exit_81 k m hk hm1 (by omega : m < 81)

/-- For every cut `k ≥ 19` and every origin `1 ≤ m < 81` the gate index is at most the leaving scale 21 of the
twisted class.  LABEL: NEW (`op114_n05c_exit_bound` restricted). -/
-- LABEL: NEW
theorem op114_n05c_exit_bound_nineteen (k m : Nat) (hk : 19 ≤ k) (hm1 : 1 ≤ m) (hm : m < 81) :
    ∃ j, j ≤ 21 ∧ GSTOmegaGatePolynomial (gstOmega 2 k m j) = 0 := by
  have hu : 4 * c 2 < 3 ^ k := (op114_n05c_uniform_iff k).2 (by omega)
  have hleave : ¬ op114_n03d_odometer_free (m * 4 ^ (3 ^ 2)) 21 := by
    rw [op114_n05c_power]
    exact op114_n05c_leave m hm1 hm
  obtain ⟨j, hj, h0⟩ := op114_n03d_exit_below_leaving 2 k m 21 (by decide) hu (by omega : 21 ≤ 2 + k) hleave
  exact ⟨j, by omega, h0⟩

/-! ## §4 The world-two tables: the seeded trees of the nine non-uniform cuts and the sizes by seed -/

/-- The depth-3 survivor classes (modulo 27) of the nine non-uniform cuts of world two (k = 1..9), through N04C's
seeded tree with the scale value `c 2` (kernel-decided below).  The lists of `k = 1..4` are N4's `op114_n4_S1 2 k`,
the lists of `k = 5..8` are the complements of N03B's exit classes, the list of the weak chart `(2, 9)` is new.
LABEL: NEW (definition; data). -/
-- LABEL: NEW (definition; data)
def op114_n05c_T : Nat → List Nat
  | 1 => [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 23, 24, 26]
  | 2 => [2, 6, 9, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 26]
  | 3 => [2, 3, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25]
  | 4 => [1, 2, 4, 5, 7, 8, 10, 13, 17, 20, 22, 23, 25, 26]
  | 5 => [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 18, 22, 25]
  | 6 => [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 23]
  | 7 => [0, 1, 2, 4, 5, 9, 10, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24]
  | 8 => [0, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 16, 17, 21, 22, 24, 25, 26]
  | 9 => [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 16, 17, 19, 20, 21, 22, 25, 26]
  | _ => []

/-- THE DEPTH-3 TABLE OF THE SEEDED TREES OF WORLD TWO: for `k = 1..9` the classes `r < 27` whose seeded odometer
`c 2 / 3^k + r · c 2` (seed `ε_k`) has no seeded gate at the rows `< 3` are the classes of `op114_n05c_T k` — sizes
18, 14, 18, 14, 14, 18, 18, 18, 18.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_tree_table :
    (List.range 9).all (fun k =>
      decide ((List.range 27).filter (fun r =>
        op114_n04c_freeB ((4 * (c 2 % 3 ^ (k + 1))) / 3 ^ (k + 1)) (c 2 / 3 ^ (k + 1)) (c 2) r 3) =
        op114_n05c_T (k + 1))) = true := by
  decide

/-- THE DEPTH-3 TREES OF THE NON-UNIFORM CUTS OF WORLD TWO: for `1 ≤ k ≤ 9` the orbit of `m` in the chart `(2, k)`
is bad at the indices `< 3` exactly when the class `m mod 27` lies in the list `op114_n05c_T k` (the seeded tree
of the seed `ε_k`, the seed tail `c 2 / 3^k` and the scale value `c 2`).  LABEL: NEW (N04C
`op114_n04c_badPrefix_iff_class`, `op114_n04c_freeB_scale` × the table). -/
-- LABEL: NEW
theorem op114_n05c_tree_three (k m : Nat) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    GSTOmegaBadPrefix 2 k m 3 ↔ m % 27 ∈ op114_n05c_T k := by
  have hbase := op114_n04c_badPrefix_iff_class 2 k m 3 (by decide) (by decide)
  have hstab : c (2 + k) % 3 ^ 3 = c 2 % 3 ^ 3 := op114_n03d_aux_c_stable 2 (2 + k) (by omega : 2 ≤ 2 + k)
  have hscale := op114_n04c_freeB_scale ((4 * (c 2 % 3 ^ k)) / 3 ^ k) (c 2 / 3 ^ k) (c (2 + k)) (c 2) (m % 3 ^ 3) 3 hstab
  rw [hbase, hscale]
  have h27 : (3 : Nat) ^ 3 = 27 := by decide
  rw [h27]
  have hk' : k - 1 < 9 := by omega
  have hall := (List.all_eq_true).1 op114_n05c_tree_table (k - 1) (List.mem_range.2 hk')
  have hfil : (List.range 27).filter (fun r =>
      op114_n04c_freeB ((4 * (c 2 % 3 ^ (k - 1 + 1))) / 3 ^ (k - 1 + 1)) (c 2 / 3 ^ (k - 1 + 1)) (c 2) r 3) =
      op114_n05c_T (k - 1 + 1) := decide_eq_true_iff.1 hall
  rw [show k - 1 + 1 = k from by omega] at hfil
  exact op114_n04c_aux_mem_of_filter hfil (m % 27) (Nat.mod_lt _ (by decide))

/-- The size of the seeded tree of seed `e` at depth `J ∈ {1, 2, 3}` for a seed `e ≤ 3`: seed zero gives 2, 5, 12;
seed three gives 2, 6, 14; the seeds one and two give 3, 7, 18.  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n05c_size : Nat → Nat → Nat
  | 0, 1 => 2 | 0, 2 => 5 | 0, 3 => 12
  | 3, 1 => 2 | 3, 2 => 6 | 3, 3 => 14
  | _, 1 => 3 | _, 2 => 7 | _, 3 => 18
  | _, _ => 0

/-- THE SIZES OF THE SEEDED TREES AT DEPTHS 1, 2, 3 DEPEND ON THE SEED ALONE.  For every seed `e ≤ 3`, every seed
tail `z` and every scale value `v ≡ 1 (mod 3)` the seeded tree of `(e, z, v)` (N04C's `op114_n04c_N`) has
`op114_n05c_size e J` classes at depth `J ∈ {1, 2, 3}`.  LABEL: NEW (N04C `op114_n04c_N_unit` × kernel numerals). -/
-- LABEL: NEW
theorem op114_n05c_sizes_by_seed (e z v J : Nat) (he : e ≤ 3) (hv : v % 3 = 1) (hJ1 : 1 ≤ J) (hJ3 : J ≤ 3) :
    op114_n04c_N e z v J = op114_n05c_size e J := by
  rw [op114_n04c_N_unit e z v J hv]
  have he' : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  have hJ' : J = 1 ∨ J = 2 ∨ J = 3 := by omega
  rcases he' with rfl | rfl | rfl | rfl <;> rcases hJ' with rfl | rfl | rfl <;> decide

/-- THE DEPTH-3 SIZES OF THE NINE NON-UNIFORM CUTS OF WORLD TWO on the seeded trees `(ε_k, c 2 / 3^k, c 2)`,
`k = 1..9`: 18, 14, 18, 14, 14, 18, 18, 18, 18 (the seed-3 cuts `k = 2, 4, 5` have fourteen classes, the seed-1 and
seed-2 cuts eighteen).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n05c_sizes_two :
    (List.range 9).map (fun k =>
      op114_n04c_N ((4 * (c 2 % 3 ^ (k + 1))) / 3 ^ (k + 1)) (c 2 / 3 ^ (k + 1)) (c 2) 3) =
    [18, 14, 18, 14, 14, 18, 18, 18, 18] := by
  decide

/-- THE DEPTH-3 SIZE OF EVERY UNIFORM CUT OF WORLD TWO: for `k ≥ 10` the seed and the seed tail vanish and the
seeded tree of the chart `(2, k)` is the plain tree with twelve classes modulo 27 (N03D's twelve classes).
LABEL: NEW (`op114_n05c_sizes_by_seed` × `op114_n05c_uniform_iff`). -/
-- LABEL: NEW
theorem op114_n05c_sizes_uniform (k : Nat) (hk : 10 ≤ k) :
    op114_n04c_N ((4 * (c 2 % 3 ^ k)) / 3 ^ k) (c 2 / 3 ^ k) (c 2) 3 = 12 := by
  have hu : 4 * c 2 < 3 ^ k := (op114_n05c_uniform_iff k).2 hk
  have hcs : c 2 < 3 ^ k := by omega
  have hseed : (4 * (c 2 % 3 ^ k)) / 3 ^ k = 0 := by
    rw [Nat.mod_eq_of_lt hcs]
    exact Nat.div_eq_of_lt hu
  rw [op114_n05c_sizes_by_seed ((4 * (c 2 % 3 ^ k)) / 3 ^ k) (c 2 / 3 ^ k) (c 2) 3
      (op114_n02c_aux_chart_seed 2 k) (op114_n03c_aux_c_mod_three 2 (by decide)) (by decide) (by decide), hseed]
  rfl

/-! ## §5 Axiom audit -/

#print axioms op114_n05c_power
#print axioms op114_n05c_uniform_iff
#print axioms op114_n05c_seed_table
#print axioms op114_n05c_twist
#print axioms op114_n05c_cres_twentyone
#print axioms op114_n05c_leaveB_iff
#print axioms op114_n05c_leave_table
#print axioms op114_n05c_leave
#print axioms op114_n05c_exit_nineteen
#print axioms op114_n05c_termG_congr
#print axioms op114_n05c_blockG_congr
#print axioms op114_n05c_chartNumberG_congr
#print axioms op114_n05c_cellB_chartNumberG
#print axioms op114_n05c_exitRow_iff
#print axioms op114_n05c_aux_exit_of_row
#print axioms op114_n05c_aux_exit_of_zero
#print axioms op114_n05c_aux_row_of_table
#print axioms op114_n05c_cres_one
#print axioms op114_n05c_cres_two
#print axioms op114_n05c_cres_three
#print axioms op114_n05c_cres_four
#print axioms op114_n05c_cres_five
#print axioms op114_n05c_cres_six
#print axioms op114_n05c_cres_seven
#print axioms op114_n05c_cres_eight
#print axioms op114_n05c_cres_nine
#print axioms op114_n05c_cres_ten
#print axioms op114_n05c_cres_eleven
#print axioms op114_n05c_cres_twelve
#print axioms op114_n05c_cres_thirteen
#print axioms op114_n05c_cres_fourteen
#print axioms op114_n05c_cres_fifteen
#print axioms op114_n05c_cres_sixteen
#print axioms op114_n05c_cres_seventeen
#print axioms op114_n05c_cres_eighteen
#print axioms op114_n05c_table_two_one
#print axioms op114_n05c_table_two_two
#print axioms op114_n05c_table_two_three
#print axioms op114_n05c_table_two_four
#print axioms op114_n05c_table_two_five
#print axioms op114_n05c_table_two_six
#print axioms op114_n05c_table_two_seven
#print axioms op114_n05c_table_two_eight
#print axioms op114_n05c_table_two_nine
#print axioms op114_n05c_table_two_ten
#print axioms op114_n05c_table_two_eleven
#print axioms op114_n05c_table_two_twelve
#print axioms op114_n05c_table_two_thirteen
#print axioms op114_n05c_table_two_fourteen
#print axioms op114_n05c_table_two_fifteen
#print axioms op114_n05c_table_two_sixteen
#print axioms op114_n05c_table_two_seventeen
#print axioms op114_n05c_table_two_eighteen
#print axioms op114_n05c_row_cuts
#print axioms op114_n05c_exit_bound
#print axioms op114_n05c_world_two_exit_81
#print axioms op114_n05c_world_two_exit
#print axioms op114_n05c_exit_bound_nineteen
#print axioms op114_n05c_tree_table
#print axioms op114_n05c_tree_three
#print axioms op114_n05c_sizes_by_seed
#print axioms op114_n05c_sizes_two
#print axioms op114_n05c_sizes_uniform
