/-
N04CSeededTreeLaw.lean — seat N04C (round 4), OPERATION 114.
THEME: THE ORBIT TREES OF THE NON-UNIFORM CHARTS — seeded gate-free trees, their lift law and counts, and the exit
of the small worlds' charts.

Repository mathematics only.  Objects: the monolith `ErdosTernary2.lean` (`c` L255, `gstCarry` L4766, `gstDigit` L4769,
`gstNavigationConstant` L5102, `gstAffineMulCarry` L6777, `gstOmega` L6870, `gst_omega_parent_projection` L6925,
`gst_omega_gate_polynomial_zero_iff` L6943, `gst_omega_gate_zero_closes_parent` L6973, `GSTOmegaInfiniteBadTrace`
L7035, `GSTOmegaBadPrefix` L7161), R6 (`op114_r6_badPrefix_iff`, `op114_r6_residue_mod`), N02C
(`op114_n02c_aux_residue_cell`), N03B (`op114_n3b_exit_iff`, `op114_n3b_aux_affine_residue`,
`op114_n3b_aux_mul_mod`), N03C (`op114_n03c_chartNumber`, `op114_n03c_block`, `op114_n03c_term`, `op114_n03c_cellB`,
`op114_n03c_gate_iff_cellB`, `op114_n03c_not_bad_one_four`, `op114_n03c_aux_c_mod_three`), N03D (`op114_n03d_gf`,
`op114_n03d_odometer_free`, `op114_n03d_aux_gf_congr`, `op114_n03d_exit_closes`), A2 / B4 (`op114_a2_choose`,
`op114_a2_sum`, `op114_a2_sum_succ`, `op114_a2_choose_step`, `op114_a2_choose_zero_of_lt`, `op114_b4_choose_one`,
`op114_b4_sum_one`).  Mathlib is used inside proofs only (`omega`, `ring`, `linear_combination`, `simp`, `decide` on
closed numerals; the powers of three of the modular devices are capped at `3 ^ L` with `L ≤ 37`, so every exponent
the kernel evaluates is at most 37; `Finset`, `Nat.ModEq`).

VOCABULARY.  A chart `(s, k, m)` has the seed `ε = (4 * (c s % 3^k)) / 3^k` (at most three, N02C), the seed tail
`z = c s / 3^k` and the scale value `v = c (s+k)` (the child's tower value).  THE SEEDED ODOMETER of the class `m`
is `W = z + m * v` (N03B); its seeded cell at row `j` is (`gstDigit W j`, `gstAffineMulCarry 4 ε W j`).  A SEEDED
GATE is a seeded cell with digit two and seeded carry zero or three; a class is a SEEDED SURVIVOR at depth `J` when
its seeded odometer has no seeded gate at the rows `< J` (`op114_n04c_freeB`).  By N03B the orbit survivors of ANY
chart `(s, k)` at depth `J ≤ s+1` are exactly the seeded survivors of `(ε, z, c (s+k))` (§2); by N03C's exit law of
order one the same holds at depth `J ≤ s+k+1` for the scale value `V = (1 + 3^(s+1) c s) * c (s+k)` (§2).  In a
uniform chart (`ε = 0`, `z = 0`) the seeded tree is the plain tree of N03D / N03A.

DUPLICATE CHECK (dupcheck.sh on the newest branch `f175c150`; nearest statements, none restated):
  * `seeded|Seeded`          → monolith `GSTSeededAffineBadTrace` L7271 (the seeded orbit of a number), N02C
                               `op114_n02c_seeded_gate_*` (a seeded gate at one index), N03B `op114_n3b_gateB`
                               (first-block flag of a chart, rows `≤ s`), N03C `op114_n03c_cellB` (one cell of one
                               chart number).  No theorem of the branch states the SEEDED TREE of `(ε, z, v)` at a
                               depth `J` as an object with a lift law and counts: new.
  * `lift`                  → N03A `op114_n03a_lift_iff` / `_fiber_card` / `_two_lifts` (the PLAIN odometer tree:
                               carry `gstCarry`, odometer `r * c s`), MX4 / MY11 / PD / PC (lifts of other trees).
                               The seeded lift law has the seeded carry `gstAffineMulCarry 4 ε` as the common carry
                               and a free scale value `v ≡ 1 (mod 3)`: a different object; N03A is the case `ε = 0`.
  * `gateFree|GateFree|gf`   → N03A `op114_n03a_gateFree` (plain tree at scale s), N03D `op114_n03d_gf` /
                               `op114_n03d_orbit_tree` (the orbit tree of the UNIFORM charts, `m V` gate-free):
                               N03D's header names the non-uniform charts as remaining.  §2 and §6 are that case.
  * `GSTOmegaBadPrefix.*↔`  → N4 `op114_n4_first_block_*` (first block of fixed charts), N03A
                               `op114_n03a_uniform_bad_prefix_iff` (uniform charts, depth `s+1`), N03D
                               `op114_n03d_orbit_tree` / `_tree_twist` (uniform charts).  §2 states the bad prefix
                               at depth `J` for EVERY chart through the seeded odometer: new.
  * `GSTOmegaInfiniteBadTrace 1 k` → N8 `op114_n8_s1_origin_one_not_bad` (origin one only, world 1), N03B
                               `op114_n3b_uniform_one` (class 5 mod 9 only), N03C `op114_n03c_not_bad_one_four`
                               (the chart (1,4), origins `< 81`), MX2 `mx2_one_omega_bad` (origin 0).  §7 proves
                               EVERY origin `1 ≤ m < 27` of EVERY chart `(1, k)`, `k ≥ 1`: new.
  * `cmod|chooseF|chartNumberF|op114_n04c` → nothing on the branch (the prefix is free).  `op114_n04c_cmod`,
                               `op114_n04c_chooseF`, `op114_n04c_chartNumberF` and `op114_n04c_exitRow` are
                               computational devices of this file, proved equal to `c t % 3^L`, to A2's coefficient
                               and to N03C's chart number modulo `3^L` (§7).
  Why every theorem below is new: the seeded tree of `(ε, z, v)` and its survivor predicate, its lift law, its
  prefix / count laws, the theorem that its size depends on the seed only, the tables of the non-uniform charts
  (1,1), (1,2), (1,3) at depths 1..3, the exit tables of the charts (1,1), (1,2), (1,3), (1,5)..(1,11) and the
  leaving table of the classes `64 m` exist in no file of the branch; the final theorem (world 1) combines them with
  N03C's chart (1,4) and N03D's reduction.

CALCULATION (`scripts/swarm/calc/N04CSeededTreeLaw.py`, `python3 -I`, ALL CHECKS PASSED on 2027-01-02):
  * chart facts re-verified: fact 1 (`c t = Q t 1 mod 3^L`, `t ≤ 7`, `L ≤ 12`), fact 2 (parent display, 288
    instances), fact 8 (`4^(3^s) = 1 + 3^(s+1) c s`, `s ≤ 5`), fact 9 (parent rows `k + j` = seeded cells of the
    seeded parent with the seed `ε`, 3402 cells), fact 11 (seed-shift law, 12012 instances), fact 16 (uniform
    charts, 4120 instances), N03B's residue law (3564 instances).
  * orbit-tree sizes at depths 1..6, every chart `s ≤ 2`, `k ≤ 9`:
      (1,1) (1,3) (2,1) (2,3) (2,6) (2,7) (2,8) (2,9) [ε = 1 or 2]: 3, 7, 18, 44, 110, 272;
      (1,2) (2,2) (2,4) (2,5) [ε = 3]: 2, 6, 14, 36, 88, 220;
      (1,4)..(1,9) [ε = 0, uniform]: 2, 5, 12, 30, 74, 184.
    CORRECTION of the seat order's line "(2,4) (ε = 0, seed tail 119)": the chart (2,4) has seed `ε = 3`
    (`c 2 = 9709 = 81 · 119 + 70`, `4 · 70 = 280 = 3 · 81 + 37`); its tree is the ε = 3 tree.
  * (a) orbit survivor at depth `J ≤ s+1` = seeded survivor of `(ε, z, c (s+k))`, also with the scale value
    `c s` (810 instances); (a') through the order-one unit `V = c (s+k) (1 + 3^(s+1) c s)` at depth `J ≤ s+k+1`
    (3024 instances).
  * SHIFT LAW `tree(z, ε, v) + z v⁻¹ = tree(0, ε, v)` (10644 instances, `J ≤ 6`); hence the tree at depth `J`
    depends on `(ε, (z + m v) mod 3^J)` only, and its SIZE on the seed alone: every `v ≡ 1 (mod 3)` gives
    `3, 7, 18, 44` (ε = 1, 2), `2, 6, 14, 36` (ε = 3), `2, 5, 12, 30` (ε = 0) at depths 1..4 (all units mod 3^J),
    and `3, 7, 18, 44, 110, 272` / `2, 6, 14, 36, 88, 220` / `2, 5, 12, 30, 74, 184` at depths 1..6 for
    `v = c t` and `v = 64 c t`, `t ≤ 7`.  ε = 1 and ε = 2 have the same sizes (not the same classes).
  * LIFT LAW: 7862 seeded survivor classes (`J ≤ 6`, every seed, `v ≡ 1 (mod 3)`): the three lifts share the rows
    `< J`, row `J` has digit `(head + t) % 3` and the common seeded carry; 4056 classes have two survivor lifts,
    3806 have three, none has fewer than two.
  * WORLD 1: first exit index of the origin `m < 27` in the chart `(1, k)` (m = 1..26):
      k=1: 7 2 3 17 2 1 1 8 4 10 17 3 7 3 1 1 7 25 2 26 6 4 7 1 1 9
      k=2: 2 0 3 2 0 24 5 0 4 20 0 3 9 0 2 18 0 2 10 0 6 6 0 7 4 0
      k=3: 2 23 3 2 1 1 5 6 4 15 4 3 30 1 1 9 3 2 4 8 7 8 1 1 6 3
      k=4: 2 0 3 2 0 1 6 0 4 5 0 3 17 0 1 5 0 2 4 0 19 14 0 1 15 0
      k=5: 2 0 3 2 0 1 18 0 4 5 0 3 9 0 1 5 0 2 4 0 8 17 0 1 7 0
      k=6: 2 0 3 2 0 1 7 0 4 5 0 3 18 0 1 5 0 2 4 0 8 11 0 1 36 0
      k=7: 2 0 3 2 0 1 7 0 4 5 0 3 13 0 1 5 0 2 4 0 8 8 0 1 20 0
      k=8: 2 0 3 2 0 1 7 0 4 5 0 3 12 0 1 5 0 2 4 0 8 8 0 1 9 0
      k=9 as k=8 with m=13: 16;  k=10 as k=8 with m=13: 12;  k=11 as k=8 with m=13: 15;  k=12: m=13: 13.
    Maximal first-exit index over `m < 27`, `k = 1..12`: 26, 24, 30, 19, 18, 36, 20, 12, 16, 12, 15, 13.
    On the uniform charts the survivor at depth `J ≤ k+2` is the plain class `64 m` gate-free at scale `J-1`
    (1701 instances); the leaving scales of the classes `64 m`, `m = 1..26`: 2, 0, 3, 2, 0, 1, 7, 0, 4, 5, 0, 3, 13,
    0, 1, 5, 0, 2, 4, 0, 8, 8, 0, 1, 9, 0, maximum 13 at `m = 13`; so every chart `(1, k)` with `k ≥ 12` exits at an
    index `≤ 13` (N03D's twist), and the charts `(1, k)` with `k = 5..11` are decided below.
  * depth-3 trees (classes mod 27): (1,1) [0, 1, 3, 4, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 23, 26];
    (1,2) [0, 3, 6, 7, 9, 10, 12, 13, 16, 19, 21, 22, 24, 25]; (1,3) [0, 2, 3, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19,
    20, 21, 22, 25, 26]; the uniform charts (N03D): 12 classes.

THE TARGET IS NOT PROVED HERE.  Residual termination (`GSTResidualOmegaTermination` L7058) and the target remain
unproved inputs; the gate socket of N03D / N03A stays an unproved input.  What remains unproved by this file:
(i) the exit of the charts `(1, k)` for the origins `m ≥ 27` and of EVERY chart of the worlds `s ≥ 2` (the
non-uniform charts `(2, k)`, `k ≤ 9`, have their seeded trees decided below depth 4 only; their exit tables and the
leaving table of the classes `4^9 m` for `m < 81` are not decided here); (ii) the indices beyond the depth of the
decided tables for the general chart; (iii) a closed formula for the sizes of the seeded trees at every depth (the
count law `N (J+1) = 2 A J + 3 B J` is proved; the sequences 3, 7, 18, … and 2, 6, 14, … are decided to depth 3
only); (iv) why the seeds one and two give the same sizes.
-/
-- LABELS: every theorem is preceded by a `-- LABEL: NEW` line; the auxiliary lemmas carry `aux` in their name.
-- No sorry / admit / axiom / native_decide / set_option.  `decide` only on closed numerals.
import ErdosTernary2
import N03CBlockLaw
import N03DOrbitTreeLaw

/-! ## §0 The seeded tree: objects and decidability bridges -/

/-- The seeded gate flag of the seeded odometer `z + m * v` with the seed `e` at row `j`: N03C's cell flag of the
number `z + m * v`.  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n04c_sgateB (e z v m j : Nat) : Bool :=
  op114_n03c_cellB e (z + m * v) j

/-- THE SEEDED SURVIVOR FLAG at depth `J`: no seeded gate at the rows `< J`.  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n04c_freeB (e z v m J : Nat) : Bool :=
  (List.range J).all (fun j => op114_n04c_sgateB e z v m j = false)

/-- The seeded gate flag decides the seeded gate cell.  LABEL: NEW (`op114_n03c_cellB`). -/
-- LABEL: NEW
theorem op114_n04c_sgateB_iff (e z v m j : Nat) :
    op114_n04c_sgateB e z v m j = true ↔
      (gstDigit (z + m * v) j = 2 ∧
        (gstAffineMulCarry 4 e (z + m * v) j = 0 ∨ gstAffineMulCarry 4 e (z + m * v) j = 3)) := by
  unfold op114_n04c_sgateB op114_n03c_cellB
  exact decide_eq_true_iff

/-- The seeded survivor flag decides the absence of seeded gates below the depth.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_freeB_iff (e z v m J : Nat) :
    op114_n04c_freeB e z v m J = true ↔
      ∀ j, j < J → ¬ (gstDigit (z + m * v) j = 2 ∧
        (gstAffineMulCarry 4 e (z + m * v) j = 0 ∨ gstAffineMulCarry 4 e (z + m * v) j = 3)) := by
  unfold op114_n04c_freeB
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    have hb : op114_n04c_sgateB e z v m j = false := of_decide_eq_true (h j (List.mem_range.2 hj))
    intro hcell
    have ht : op114_n04c_sgateB e z v m j = true := (op114_n04c_sgateB_iff e z v m j).2 hcell
    rw [ht] at hb
    exact Bool.noConfusion hb
  · intro h j hj
    have hb : op114_n04c_sgateB e z v m j = false :=
      Bool.eq_false_iff.2 (fun ht => h j (List.mem_range.1 hj) ((op114_n04c_sgateB_iff e z v m j).1 ht))
    exact decide_eq_true hb

/-- Two Booleans with the same truth are equal.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n04c_aux_bool_eq (a b : Bool) (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- THE CELL LAW OF THE SEEDED ODOMETER: the seeded cell at row `j` reads the residue of `z + m * v` through
row `j` only.  LABEL: NEW (N02C `op114_n02c_aux_residue_cell` × N03B `op114_n3b_aux_affine_residue`). -/
-- LABEL: NEW
theorem op114_n04c_aux_cell_congr (e z v m z' v' m' j : Nat)
    (h : (z + m * v) % 3 ^ (j + 1) = (z' + m' * v') % 3 ^ (j + 1)) :
    (gstDigit (z + m * v) j = 2 ∧
        (gstAffineMulCarry 4 e (z + m * v) j = 0 ∨ gstAffineMulCarry 4 e (z + m * v) j = 3)) ↔
      (gstDigit (z' + m' * v') j = 2 ∧
        (gstAffineMulCarry 4 e (z' + m' * v') j = 0 ∨ gstAffineMulCarry 4 e (z' + m' * v') j = 3)) := by
  obtain ⟨hl, hd, _⟩ := op114_n02c_aux_residue_cell _ _ j h
  rw [hd, op114_n3b_aux_affine_residue _ _ _ j hl]

/-- The seeded gate flag reads the residue through row `j` only.  LABEL: NEW (`op114_n04c_aux_cell_congr`). -/
-- LABEL: NEW
theorem op114_n04c_sgateB_congr (e z v m z' v' m' j : Nat)
    (h : (z + m * v) % 3 ^ (j + 1) = (z' + m' * v') % 3 ^ (j + 1)) :
    op114_n04c_sgateB e z v m j = op114_n04c_sgateB e z' v' m' j := by
  unfold op114_n04c_sgateB op114_n03c_cellB
  apply decide_eq_decide.2
  exact op114_n04c_aux_cell_congr e z v m z' v' m' j h

/-- The class representative carries the product below the class modulus.  LABEL: NEW (auxiliary; N03B
`op114_n3b_aux_mul_mod`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n04c_aux_residue_mod (z v m J j : Nat) (hj : j < J) :
    (z + (m % 3 ^ J) * v) % 3 ^ (j + 1) = (z + m * v) % 3 ^ (j + 1) := by
  rw [Nat.add_mod z ((m % 3 ^ J) * v) (3 ^ (j + 1)), Nat.add_mod z (m * v) (3 ^ (j + 1)),
    op114_n3b_aux_mul_mod m v J (j + 1) (by omega : j + 1 ≤ J)]

/-- A CLASS DEPENDS ON ITS RESIDUE ONLY: seeded survival at depth `J` is a property of the class `m mod 3^J`.
LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_freeB_mod (e z v m J : Nat) :
    op114_n04c_freeB e z v (m % 3 ^ J) J = op114_n04c_freeB e z v m J := by
  apply op114_n04c_aux_bool_eq
  rw [op114_n04c_freeB_iff, op114_n04c_freeB_iff]
  constructor
  · intro h j hj hcell
    exact h j hj ((op114_n04c_aux_cell_congr e z v (m % 3 ^ J) z v m j
      (op114_n04c_aux_residue_mod z v m J j hj)).2 hcell)
  · intro h j hj hcell
    exact h j hj ((op114_n04c_aux_cell_congr e z v m z v (m % 3 ^ J) j
      (op114_n04c_aux_residue_mod z v m J j hj).symm).2 hcell)

/-- THE RESIDUE FORM OF THE SEEDED TREE (what the tree depends on): seeded survival at depth `J` depends on the
seed and on the residue `(z + m v) mod 3^J` only.  LABEL: NEW (`op114_n04c_aux_cell_congr`). -/
-- LABEL: NEW
theorem op114_n04c_freeB_value (e z v m J : Nat) :
    op114_n04c_freeB e z v m J = op114_n04c_freeB e 0 1 ((z + m * v) % 3 ^ J) J := by
  apply op114_n04c_aux_bool_eq
  rw [op114_n04c_freeB_iff, op114_n04c_freeB_iff]
  have hres : ∀ j : Nat, j < J →
      (z + m * v) % 3 ^ (j + 1) = (0 + ((z + m * v) % 3 ^ J) * 1) % 3 ^ (j + 1) := by
    intro j hj
    rw [Nat.zero_add, Nat.mul_one]
    exact op114_r6_residue_mod (z + m * v) J (j + 1) (by omega : j + 1 ≤ J)
  constructor
  · intro h j hj hcell
    exact h j hj ((op114_n04c_aux_cell_congr e z v m 0 1 ((z + m * v) % 3 ^ J) j (hres j hj)).2 hcell)
  · intro h j hj hcell
    exact h j hj ((op114_n04c_aux_cell_congr e z v m 0 1 ((z + m * v) % 3 ^ J) j (hres j hj)).1 hcell)

/-- THE SCALE VALUE IS READ MODULO `3^J`: two scale values congruent modulo `3^J` give the same seeded tree at
depth `J`.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_freeB_scale (e z v v' m J : Nat) (h : v % 3 ^ J = v' % 3 ^ J) :
    op114_n04c_freeB e z v m J = op114_n04c_freeB e z v' m J := by
  apply op114_n04c_aux_bool_eq
  rw [op114_n04c_freeB_iff, op114_n04c_freeB_iff]
  have hres : ∀ j : Nat, j < J →
      (z + m * v) % 3 ^ (j + 1) = (z + m * v') % 3 ^ (j + 1) := by
    intro j hj
    have hv : v % 3 ^ (j + 1) = v' % 3 ^ (j + 1) := by
      rw [op114_r6_residue_mod v J (j + 1) (by omega : j + 1 ≤ J), h,
        ← op114_r6_residue_mod v' J (j + 1) (by omega : j + 1 ≤ J)]
    rw [Nat.add_mod z (m * v) (3 ^ (j + 1)), Nat.add_mod z (m * v') (3 ^ (j + 1)),
      Nat.mul_mod m v (3 ^ (j + 1)), Nat.mul_mod m v' (3 ^ (j + 1)), hv]
  constructor
  · intro hf j hj hcell
    exact hf j hj ((op114_n04c_aux_cell_congr e z v m z v' m j (hres j hj)).2 hcell)
  · intro hf j hj hcell
    exact hf j hj ((op114_n04c_aux_cell_congr e z v m z v' m j (hres j hj)).1 hcell)

/-- Survival at a depth implies survival at every smaller depth.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n04c_freeB_mono (e z v m J : Nat) (h : op114_n04c_freeB e z v m (J + 1) = true) :
    op114_n04c_freeB e z v m J = true := by
  rw [op114_n04c_freeB_iff] at h ⊢
  intro j hj
  exact h j (by omega : j < J + 1)

/-- THE SEED-ZERO TREE IS THE PLAIN TREE OF N03D: with seed zero and seed tail zero the seeded survivor flag at
depth `J` is N03D's gate-freeness of `m * v` below row `J` (the uniform charts).  LABEL: NEW (bridge). -/
-- LABEL: NEW
theorem op114_n04c_freeB_zero (v m J : Nat) :
    op114_n04c_freeB 0 0 v m J = true ↔ op114_n03d_gf (m * v) J := by
  have hc : ∀ j : Nat, gstAffineMulCarry 4 0 (m * v) j = gstCarry (m * v) j := by
    intro j
    show (0 + 4 * ((m * v) % 3 ^ j)) / 3 ^ j = (4 * ((m * v) % 3 ^ j)) / 3 ^ j
    rw [Nat.zero_add]
  rw [op114_n04c_freeB_iff]
  unfold op114_n03d_gf
  constructor
  · intro h j hj hgate
    apply h j hj
    rw [Nat.zero_add, hc]
    exact hgate
  · intro h j hj hcell
    rw [Nat.zero_add, hc] at hcell
    exact h j hj hcell

/-! ## §1 (a) The survivor predicate of every chart through the seeded odometer -/

/-- (a) THE SEEDED SURVIVOR PREDICATE AT DEPTH `J ≤ s+1`.  In EVERY chart `(s, k, m)` — weak or non-weak — the
orbit is bad at the indices `< J` exactly when the class is a seeded survivor of the seed `ε`, the seed tail
`z = c s / 3^k` and the scale value `c (s+k)` at depth `J`.  LABEL: NEW (R6 `op114_r6_badPrefix_iff` × N03B
`op114_n3b_exit_iff`). -/
-- LABEL: NEW
theorem op114_n04c_badPrefix_iff (s k m J : Nat) (hs : 1 ≤ s) (hJ : J ≤ s + 1) :
    GSTOmegaBadPrefix s k m J ↔
      op114_n04c_freeB ((4 * (c s % 3 ^ k)) / 3 ^ k) (c s / 3 ^ k) (c (s + k)) m J = true := by
  rw [op114_r6_badPrefix_iff, op114_n04c_freeB_iff]
  constructor
  · intro h j hj hcell
    exact h j hj ((op114_n3b_exit_iff s k m j hs (by omega : j ≤ s)).2 hcell)
  · intro h j hj hzero
    exact h j hj ((op114_n3b_exit_iff s k m j hs (by omega : j ≤ s)).1 hzero)

/-- (a) ON THE CLASS: the same predicate read on the class `m mod 3^J`.  LABEL: NEW (`op114_n04c_freeB_mod`). -/
-- LABEL: NEW
theorem op114_n04c_badPrefix_iff_class (s k m J : Nat) (hs : 1 ≤ s) (hJ : J ≤ s + 1) :
    GSTOmegaBadPrefix s k m J ↔
      op114_n04c_freeB ((4 * (c s % 3 ^ k)) / 3 ^ k) (c s / 3 ^ k) (c (s + k)) (m % 3 ^ J) J = true := by
  rw [op114_n04c_badPrefix_iff s k m J hs hJ, op114_n04c_freeB_mod]

/-- The block of order one of N03C is the linear odometer.  LABEL: NEW (auxiliary; B4 `op114_b4_sum_one`,
`op114_b4_choose_one`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n04c_aux_block_one (t m : Nat) : op114_n03c_block t m 1 = m * c t := by
  unfold op114_n03c_block op114_n03c_term
  rw [op114_b4_sum_one]
  show op114_a2_choose m 1 * 3 ^ ((t + 1) * 1 - t - 1) * c t ^ 1 = m * c t
  rw [op114_b4_choose_one]
  have e : (t + 1) * 1 - t - 1 = 0 := by
    rw [Nat.mul_one]
    omega
  rw [e, Nat.pow_zero, Nat.pow_one, Nat.mul_one]

/-- (a') The chart number of order one of N03C is the seeded odometer of the scale value
`V = (1 + 3^(s+1) c s) * c (s+k)`.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n04c_aux_chartNumber_one (s k m : Nat) :
    op114_n03c_chartNumber s k m 1 = c s / 3 ^ k + m * ((1 + 3 ^ (s + 1) * c s) * c (s + k)) := by
  unfold op114_n03c_chartNumber
  rw [op114_n04c_aux_block_one]
  ring

/-- (a') THE GATE CRITERION OF THE ORDER-ONE UNIT.  In every chart and for `j < s+k+1` the orbit has its Happy
Gate at index `j` exactly when the seeded odometer of the scale value `V` has a seeded gate at row `j`.
LABEL: NEW (N03C `op114_n03c_gate_iff_cellB` at order one). -/
-- LABEL: NEW
theorem op114_n04c_gate_iff_unit (s k m j : Nat) (hs : 1 ≤ s) (hj : j < s + k + 1) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔
      op114_n04c_sgateB ((4 * (c s % 3 ^ k)) / 3 ^ k) (c s / 3 ^ k)
        ((1 + 3 ^ (s + 1) * c s) * c (s + k)) m j = true := by
  rw [op114_n03c_gate_iff_cellB s k m 1 j hs (by omega : j < 1 * (s + k + 1))]
  unfold op114_n04c_sgateB
  rw [op114_n04c_aux_chartNumber_one]

/-- (a') THE SEEDED SURVIVOR PREDICATE AT DEPTH `J ≤ s+k+1` through the order-one unit.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_badPrefix_iff_unit (s k m J : Nat) (hs : 1 ≤ s) (hJ : J ≤ s + k + 1) :
    GSTOmegaBadPrefix s k m J ↔
      op114_n04c_freeB ((4 * (c s % 3 ^ k)) / 3 ^ k) (c s / 3 ^ k)
        ((1 + 3 ^ (s + 1) * c s) * c (s + k)) m J = true := by
  rw [op114_r6_badPrefix_iff, op114_n04c_freeB_iff]
  constructor
  · intro h j hj hcell
    exact h j hj ((op114_n04c_gate_iff_unit s k m j hs (by omega : j < s + k + 1)).2
      ((op114_n04c_sgateB_iff _ _ _ _ _).2 hcell))
  · intro h j hj hzero
    exact h j hj ((op114_n04c_sgateB_iff _ _ _ _ _).1
      ((op114_n04c_gate_iff_unit s k m j hs (by omega : j < s + k + 1)).1 hzero))

/-- (a') ON THE CLASS, through the order-one unit.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_badPrefix_iff_unit_class (s k m J : Nat) (hs : 1 ≤ s) (hJ : J ≤ s + k + 1) :
    GSTOmegaBadPrefix s k m J ↔
      op114_n04c_freeB ((4 * (c s % 3 ^ k)) / 3 ^ k) (c s / 3 ^ k)
        ((1 + 3 ^ (s + 1) * c s) * c (s + k)) (m % 3 ^ J) J = true := by
  rw [op114_n04c_badPrefix_iff_unit s k m J hs hJ, op114_n04c_freeB_mod]

/-! ## §2 (b) The lift law of the seeded tree -/

/-- The lifts `m + t * 3^J` of a class share its residue below row `J`.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n04c_lift_residue (z v m t J j : Nat) (hj : j < J) :
    (z + (m + t * 3 ^ J) * v) % 3 ^ (j + 1) = (z + m * v) % 3 ^ (j + 1) := by
  have hpow : 3 ^ J = 3 ^ (j + 1) * 3 ^ (J - (j + 1)) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hexp : (m + t * 3 ^ J) * v = m * v + (t * v * 3 ^ (J - (j + 1))) * 3 ^ (j + 1) := by
    rw [Nat.add_mul, hpow]
    ring
  rw [hexp, ← Nat.add_assoc, Nat.add_mul_mod_self_right]

/-- ROWS BELOW `J` OF A LIFT are the rows of the class: digit and seeded carry.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_lift_rows (e z v m t J j : Nat) (hj : j < J) :
    gstDigit (z + (m + t * 3 ^ J) * v) j = gstDigit (z + m * v) j ∧
      gstAffineMulCarry 4 e (z + (m + t * 3 ^ J) * v) j = gstAffineMulCarry 4 e (z + m * v) j := by
  obtain ⟨hl, hd, _⟩ := op114_n02c_aux_residue_cell _ _ j (op114_n04c_lift_residue z v m t J j hj)
  exact ⟨hd, op114_n3b_aux_affine_residue _ _ _ j hl⟩

/-- ROW `J` OF A LIFT: the digit is the odometer `(head + t) % 3` of the lift index (`head` = row `J` of the
class), for every scale value `v ≡ 1 (mod 3)`.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_lift_digit (z v m t J : Nat) (hv : v % 3 = 1) :
    gstDigit (z + (m + t * 3 ^ J) * v) J = (gstDigit (z + m * v) J + t) % 3 := by
  have hexp : (m + t * 3 ^ J) * v = m * v + 3 ^ J * (t * v) := by
    rw [Nat.add_mul]
    ring
  have hdiv : (z + (m + t * 3 ^ J) * v) / 3 ^ J = (z + m * v) / 3 ^ J + t * v := by
    rw [hexp, ← Nat.add_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3))]
  unfold gstDigit
  rw [hdiv, Nat.add_mod ((z + m * v) / 3 ^ J) (t * v) 3, Nat.mul_mod t v 3, hv, Nat.mul_one,
    Nat.mod_mod, Nat.add_mod ((z + m * v) / 3 ^ J % 3) t 3, Nat.mod_mod]

/-- THE COMMON SEEDED CARRY: every lift has the seeded carry of the class at row `J`.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_lift_carry (e z v m t J : Nat) :
    gstAffineMulCarry 4 e (z + (m + t * 3 ^ J) * v) J = gstAffineMulCarry 4 e (z + m * v) J := by
  apply op114_n3b_aux_affine_residue _ _ _ J
  have hexp : (m + t * 3 ^ J) * v = m * v + (t * v) * 3 ^ J := by
    rw [Nat.add_mul]
    ring
  rw [hexp, ← Nat.add_assoc, Nat.add_mul_mod_self_right]

/-- (b) THE LIFT LAW OF THE SEEDED TREE.  Let the class `m` be a seeded survivor at depth `J` (seed `e`, seed
tail `z`, scale value `v ≡ 1 (mod 3)`).  The lift `m + t * 3^J` is a seeded survivor at depth `J+1` exactly when
its row `J` is not a seeded gate: the digit `(head + t) % 3` is not two, or the common seeded carry is neither
zero nor three.  Exactly one lift has digit two at row `J`; it is lost exactly when the common carry is 0 or 3.
LABEL: NEW (the seeded form of N03A's `op114_n03a_lift_iff`). -/
-- LABEL: NEW
theorem op114_n04c_lift_iff (e z v m t J : Nat) (hv : v % 3 = 1)
    (hfree : op114_n04c_freeB e z v m J = true) :
    op114_n04c_freeB e z v (m + t * 3 ^ J) (J + 1) = true ↔
      ¬ ((gstDigit (z + m * v) J + t) % 3 = 2 ∧
        (gstAffineMulCarry 4 e (z + m * v) J = 0 ∨ gstAffineMulCarry 4 e (z + m * v) J = 3)) := by
  rw [op114_n04c_freeB_iff]
  constructor
  · intro h hcell
    obtain ⟨hd, hc⟩ := hcell
    have hrow := h J (Nat.lt_succ_self J)
    apply hrow
    refine ⟨?_, ?_⟩
    · rw [op114_n04c_lift_digit z v m t J hv]
      exact hd
    · rw [op114_n04c_lift_carry e z v m t J]
      exact hc
  · intro h j hj hcell
    rcases Nat.lt_or_ge j J with hlt | hge
    · apply (op114_n04c_freeB_iff e z v m J).1 hfree j hlt
      obtain ⟨hd, hc⟩ := hcell
      obtain ⟨hd', hc'⟩ := op114_n04c_lift_rows e z v m t J j hlt
      exact ⟨by rw [← hd']; exact hd, by rw [← hc']; exact hc⟩
    · have hje : j = J := by omega
      rw [hje] at hcell
      obtain ⟨hd, hc⟩ := hcell
      apply h
      refine ⟨?_, ?_⟩
      · rw [← op114_n04c_lift_digit z v m t J hv]
        exact hd
      · rw [← op114_n04c_lift_carry e z v m t J]
        exact hc

/-- (b) THE LIFTS OF A SEEDED SURVIVOR: TWO OR THREE.  The number of seeded survivor lifts `m + t * 3^J`,
`t ∈ {0, 1, 2}`, of a seeded survivor at depth `J` is two when the common seeded carry at row `J` is zero or
three and three otherwise.  LABEL: NEW (`op114_n04c_lift_iff` + kernel numerals). -/
-- LABEL: NEW
theorem op114_n04c_fiber_card (e z v m J : Nat) (hv : v % 3 = 1)
    (hfree : op114_n04c_freeB e z v m J = true) :
    ((Finset.range 3).filter (fun t => op114_n04c_freeB e z v (m + t * 3 ^ J) (J + 1) = true)).card =
      if gstAffineMulCarry 4 e (z + m * v) J = 0 ∨ gstAffineMulCarry 4 e (z + m * v) J = 3 then 2 else 3 := by
  have hset : (Finset.range 3).filter (fun t => op114_n04c_freeB e z v (m + t * 3 ^ J) (J + 1) = true) =
      (Finset.range 3).filter (fun t => ¬ ((gstDigit (z + m * v) J + t) % 3 = 2 ∧
        (gstAffineMulCarry 4 e (z + m * v) J = 0 ∨ gstAffineMulCarry 4 e (z + m * v) J = 3))) := by
    apply Finset.filter_congr
    intro t _
    exact op114_n04c_lift_iff e z v m t J hv hfree
  rw [hset]
  obtain ⟨d, hd⟩ : ∃ d, gstDigit (z + m * v) J = d := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, gstAffineMulCarry 4 e (z + m * v) J = C := ⟨_, rfl⟩
  have hd3 : d < 3 := by
    rw [← hd]
    exact gstDigit_lt_three _ _
  rw [hd, hC]
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  by_cases hC0 : C = 0 ∨ C = 3
  · rcases hC0 with h | h <;> subst h <;> rcases hd' with h | h | h <;> subst h <;> decide
  · have hne : (Finset.range 3).filter (fun t => ¬ ((d + t) % 3 = 2 ∧ (C = 0 ∨ C = 3))) =
        Finset.range 3 := by
      apply Finset.filter_eq_self.2
      intro t _
      intro hcon
      exact hC0 hcon.2
    rw [hne, Finset.card_range, if_neg hC0]

/-- (b) THE SEEDED TREE NEVER DIES: a seeded survivor has at least two seeded survivor lifts.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_two_lifts (e z v m J : Nat) (hv : v % 3 = 1)
    (hfree : op114_n04c_freeB e z v m J = true) :
    2 ≤ ((Finset.range 3).filter (fun t => op114_n04c_freeB e z v (m + t * 3 ^ J) (J + 1) = true)).card := by
  rw [op114_n04c_fiber_card e z v m J hv hfree]
  split
  · decide
  · decide

/-- (b) THE SEEDED TREE NEVER DIES (witness form): every seeded survivor has a seeded survivor lift.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_lift_exists (e z v m J : Nat) (hv : v % 3 = 1)
    (hfree : op114_n04c_freeB e z v m J = true) :
    ∃ t : Nat, t < 3 ∧ op114_n04c_freeB e z v (m + t * 3 ^ J) (J + 1) = true := by
  have h := op114_n04c_two_lifts e z v m J hv hfree
  have hpos : 0 < ((Finset.range 3).filter
      (fun t => op114_n04c_freeB e z v (m + t * 3 ^ J) (J + 1) = true)).card := by omega
  obtain ⟨t, ht⟩ := Finset.card_pos.1 hpos
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
  exact ⟨t, Finset.mem_range.1 ht1, ht2⟩

/-- The common seeded carry of the lifts of the class `m` at row `J`.  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n04c_lcarry (e z v m J : Nat) : Nat := gstAffineMulCarry 4 e (z + m * v) J

/-! ## §3 The prefix law and the counts of the seeded tree -/

/-- The seeded survivor classes at depth `J` of `(e, z, v)`: the classes `m < 3^J` that are seeded survivors.
LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n04c_classes (e z v J : Nat) : Finset Nat :=
  (Finset.range (3 ^ J)).filter (fun m => op114_n04c_freeB e z v m J = true)

/-- The number of seeded survivor classes at depth `J`.  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n04c_N (e z v J : Nat) : Nat := (op114_n04c_classes e z v J).card

/-- The seeded survivor classes at depth `J` whose common seeded carry at row `J` is zero or three (they lose
one lift).  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n04c_A (e z v J : Nat) : Nat :=
  ((op114_n04c_classes e z v J).filter
    (fun m => op114_n04c_lcarry e z v m J = 0 ∨ op114_n04c_lcarry e z v m J = 3)).card

/-- The other seeded survivor classes at depth `J` (they keep all three lifts).  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n04c_B (e z v J : Nat) : Nat :=
  ((op114_n04c_classes e z v J).filter
    (fun m => ¬ (op114_n04c_lcarry e z v m J = 0 ∨ op114_n04c_lcarry e z v m J = 3))).card

/-- Membership in the seeded classes of a depth.  LABEL: NEW (`Finset.mem_filter`). -/
-- LABEL: NEW
theorem op114_n04c_mem_classes (e z v m J : Nat) :
    m ∈ op114_n04c_classes e z v J ↔ m < 3 ^ J ∧ op114_n04c_freeB e z v m J = true := by
  constructor
  · intro h
    have h' := Finset.mem_filter.1 h
    exact ⟨Finset.mem_range.1 h'.1, h'.2⟩
  · intro h
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h.1, h.2⟩

/-- THE PREFIX LAW.  A seeded survivor at depth `J+1` reduces modulo `3^J` to a seeded survivor at depth `J`.
LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_prefix (e z v m J : Nat) (h : op114_n04c_freeB e z v m (J + 1) = true) :
    op114_n04c_freeB e z v (m % 3 ^ J) J = true := by
  rw [op114_n04c_freeB_mod]
  exact op114_n04c_freeB_mono e z v m J h

/-- `A` as a sum of indicators over the classes.  LABEL: NEW (`Finset.card_filter`). -/
-- LABEL: NEW
theorem op114_n04c_A_eq_sum (e z v J : Nat) :
    op114_n04c_A e z v J = ∑ r ∈ op114_n04c_classes e z v J,
      if op114_n04c_lcarry e z v r J = 0 ∨ op114_n04c_lcarry e z v r J = 3 then 1 else 0 := by
  unfold op114_n04c_A
  exact Finset.card_filter
    (fun r => op114_n04c_lcarry e z v r J = 0 ∨ op114_n04c_lcarry e z v r J = 3) (op114_n04c_classes e z v J)

/-- `B` as a sum of indicators over the classes.  LABEL: NEW (`Finset.card_filter`). -/
-- LABEL: NEW
theorem op114_n04c_B_eq_sum (e z v J : Nat) :
    op114_n04c_B e z v J = ∑ r ∈ op114_n04c_classes e z v J,
      if op114_n04c_lcarry e z v r J = 0 ∨ op114_n04c_lcarry e z v r J = 3 then 0 else 1 := by
  unfold op114_n04c_B
  rw [Finset.card_filter (fun r => ¬ (op114_n04c_lcarry e z v r J = 0 ∨ op114_n04c_lcarry e z v r J = 3))]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  by_cases h : op114_n04c_lcarry e z v r J = 0 ∨ op114_n04c_lcarry e z v r J = 3 <;> simp [h]

/-- THE PARTITION of the seeded classes by the common carry at the next row.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_partition (e z v J : Nat) :
    op114_n04c_A e z v J + op114_n04c_B e z v J = op114_n04c_N e z v J := by
  rw [op114_n04c_A_eq_sum, op114_n04c_B_eq_sum]
  unfold op114_n04c_N
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  by_cases h : op114_n04c_lcarry e z v r J = 0 ∨ op114_n04c_lcarry e z v r J = 3 <;> simp [h]

/-- (c) THE COUNT LAW OF THE SEEDED TREE.  For every scale value `v ≡ 1 (mod 3)`: the seeded survivor classes
at depth `J+1` are exactly the seeded survivor lifts of the seeded survivor classes at depth `J`, so
`N (J+1) = 2 * A J + 3 * B J`.  LABEL: NEW (`op114_n04c_prefix` × `op114_n04c_fiber_card`). -/
-- LABEL: NEW
theorem op114_n04c_count (e z v J : Nat) (hv : v % 3 = 1) :
    op114_n04c_N e z v (J + 1) = 2 * op114_n04c_A e z v J + 3 * op114_n04c_B e z v J := by
  have hmaps : ∀ x ∈ op114_n04c_classes e z v (J + 1), x % 3 ^ J ∈ op114_n04c_classes e z v J := by
    intro x hx
    have hx' := (op114_n04c_mem_classes e z v x (J + 1)).1 hx
    exact (op114_n04c_mem_classes e z v (x % 3 ^ J) J).2
      ⟨Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3)), op114_n04c_prefix e z v x J hx'.2⟩
  have hpow : 3 ^ (J + 1) = 3 * 3 ^ J := by
    rw [Nat.mul_comm]
    exact Nat.pow_succ 3 J
  have hfiber : ∀ b ∈ op114_n04c_classes e z v J,
      (Finset.filter (fun x => x % 3 ^ J = b) (op114_n04c_classes e z v (J + 1))).card =
        ((Finset.range 3).filter
          (fun t => op114_n04c_freeB e z v (b + t * 3 ^ J) (J + 1) = true)).card := by
    intro b hb
    have hb' : b < 3 ^ J := ((op114_n04c_mem_classes e z v b J).1 hb).1
    have hP : 0 < 3 ^ J := Nat.pow_pos (by decide)
    symm
    apply Finset.card_bij (fun t _ => b + t * 3 ^ J)
    · intro t ht
      have ht' := Finset.mem_filter.1 ht
      have ht3 : t < 3 := Finset.mem_range.1 ht'.1
      refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · refine (op114_n04c_mem_classes e z v _ (J + 1)).2 ⟨?_, ?_⟩
        · rw [hpow]
          have hmul : t * 3 ^ J ≤ 2 * 3 ^ J := Nat.mul_le_mul_right _ (by omega : t ≤ 2)
          omega
        · exact ht'.2
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb']
    · intro t₁ ht₁ t₂ ht₂ heq
      have h3 : t₁ * 3 ^ J = t₂ * 3 ^ J := Nat.add_left_cancel heq
      have h2 : 3 ^ J * t₁ = 3 ^ J * t₂ := by
        calc 3 ^ J * t₁ = t₁ * 3 ^ J := Nat.mul_comm _ _
          _ = t₂ * 3 ^ J := h3
          _ = 3 ^ J * t₂ := Nat.mul_comm _ _
      exact Nat.eq_of_mul_eq_mul_left hP h2
    · intro x hx
      have hx' := Finset.mem_filter.1 hx
      have hxm := (op114_n04c_mem_classes e z v x (J + 1)).1 hx'.1
      rw [hpow] at hxm
      have hm := Nat.div_add_mod x (3 ^ J)
      rw [Nat.mul_comm] at hm
      have hxdecomp : b + x / 3 ^ J * 3 ^ J = x := by omega
      refine ⟨x / 3 ^ J,
        Finset.mem_filter.2 ⟨Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hP).2 hxm.1), ?_⟩, hxdecomp⟩
      show op114_n04c_freeB e z v (b + x / 3 ^ J * 3 ^ J) (J + 1) = true
      rw [hxdecomp]
      exact hxm.2
  unfold op114_n04c_N
  rw [op114_n04c_A_eq_sum, op114_n04c_B_eq_sum, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl hfiber]
  unfold op114_n04c_lcarry
  rw [Finset.sum_congr rfl
    (fun b hb => op114_n04c_fiber_card e z v b J hv ((op114_n04c_mem_classes e z v b J).1 hb).2)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases h : gstAffineMulCarry 4 e (z + b * v) J = 0 ∨ gstAffineMulCarry 4 e (z + b * v) J = 3 <;> simp [h]

/-- THE COUNT BOUNDS: the number of seeded survivor classes at least doubles and at most triples at each depth.
LABEL: NEW (`op114_n04c_count` × `op114_n04c_partition`). -/
-- LABEL: NEW
theorem op114_n04c_count_bounds (e z v J : Nat) (hv : v % 3 = 1) :
    2 * op114_n04c_N e z v J ≤ op114_n04c_N e z v (J + 1) ∧
      op114_n04c_N e z v (J + 1) ≤ 3 * op114_n04c_N e z v J := by
  rw [op114_n04c_count e z v J hv]
  have hpart := op114_n04c_partition e z v J
  unfold op114_n04c_N at hpart ⊢
  omega

/-- THE OTHER FORM OF THE COUNT LAW: `N (J+1) = 3 * N J - A J` (exactly the `A` classes lose one lift).
LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_count_lost (e z v J : Nat) (hv : v % 3 = 1) :
    op114_n04c_N e z v (J + 1) = 3 * op114_n04c_N e z v J - op114_n04c_A e z v J := by
  rw [op114_n04c_count e z v J hv]
  have hpart := op114_n04c_partition e z v J
  omega

/-! ## §4 The size of the seeded tree depends on the seed only -/

/-- An additive shift of a residue cancels (auxiliary; the shift by `z % n` is inverted by the shift by
`n - z % n`, for `n > 0`).  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n04c_aux_add_cancel (z x y n : Nat) (hn : 0 < n) (h : (z + x) % n = (z + y) % n) :
    x % n = y % n := by
  have hp : z % n ≤ n := Nat.le_of_lt (Nat.mod_lt z hn)
  have key : ∀ u : Nat, (u % n + (n - z % n)) % n = (u + (n - z % n)) % n := by
    intro u
    rw [Nat.add_mod (u % n) (n - z % n) n, Nat.mod_mod u n, Nat.add_mod u (n - z % n) n]
  have hz : (z % n + x % n + (n - z % n)) % n = x % n := by
    have e : z % n + x % n + (n - z % n) = x % n + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_mod]
  have hy : (z % n + y % n + (n - z % n)) % n = y % n := by
    have e : z % n + y % n + (n - z % n) = y % n + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_mod]
  rw [Nat.add_mod z x n, Nat.add_mod z y n] at h
  have h2 : ((z % n + x % n) % n + (n - z % n)) % n = ((z % n + y % n) % n + (n - z % n)) % n := by
    rw [h]
  rw [key (z % n + x % n), key (z % n + y % n), hz, hy] at h2
  exact h2

/-- THE SIZE DEPENDS ON THE SEED ONLY.  For every seed `e`, every seed tail `z` and every scale value `v ≡ 1
(mod 3)` the seeded tree of `(e, z, v)` at depth `J` has as many classes as the seeded tree of `(e, 0, 1)`:
the classes are the pullback of the tree of `(e, 0, 1)` under the bijection `m ↦ (z + m v) mod 3^J` of the
classes modulo `3^J`.  LABEL: NEW (`op114_n04c_freeB_value` × `Nat.ModEq.cancel_left_of_coprime` ×
`Finset.card_image_of_injOn`). -/
-- LABEL: NEW
theorem op114_n04c_N_unit (e z v J : Nat) (hv : v % 3 = 1) :
    op114_n04c_N e z v J = op114_n04c_N e 0 1 J := by
  have hpos : 0 < 3 ^ J := Nat.pow_pos (by decide : 0 < 3)
  have hc : Nat.Coprime 3 v := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hv, Nat.gcd_one_left]
  have hcop : Nat.Coprime (3 ^ J) v := by
    have h := hc.pow J 1
    rw [Nat.pow_one] at h
    exact h
  have hres : ∀ m : Nat, (op114_n04c_freeB e z v m J = true) ↔
      (op114_n04c_freeB e 0 1 ((z + m * v) % 3 ^ J) J = true) := by
    intro m
    rw [← op114_n04c_freeB_value e z v m J]
  have hcancel : ∀ x y : Nat, x < 3 ^ J → y < 3 ^ J →
      (z + x * v) % 3 ^ J = (z + y * v) % 3 ^ J → x = y := by
    intro x y hx hy hxy
    have hmul : x * v % 3 ^ J = y * v % 3 ^ J :=
      op114_n04c_aux_add_cancel z (x * v) (y * v) (3 ^ J) hpos hxy
    have hmul' : v * x % 3 ^ J = v * y % 3 ^ J := by
      rw [Nat.mul_comm v x, Nat.mul_comm v y]
      exact hmul
    have hc' : x % 3 ^ J = y % 3 ^ J := Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one hmul'
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hc'
    exact hc'
  have hinj : Set.InjOn (fun m => (z + m * v) % 3 ^ J) (Finset.range (3 ^ J)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    exact hcancel x y hx hy hxy
  have himg : ((Finset.range (3 ^ J)).image (fun m => (z + m * v) % 3 ^ J)) = Finset.range (3 ^ J) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨m, _, rfl⟩ := hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ hpos)
    · exact le_of_eq (Finset.card_image_of_injOn hinj).symm
  have hOD : (((Finset.range (3 ^ J)).filter (fun m => op114_n04c_freeB e z v m J = true)).image
        (fun m => (z + m * v) % 3 ^ J)) =
      (Finset.range (3 ^ J)).filter (fun r => op114_n04c_freeB e 0 1 r J = true) := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx ⊢
      obtain ⟨m, hm, rfl⟩ := hx
      exact ⟨Nat.mod_lt _ hpos, (hres m).1 hm.2⟩
    · intro hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      have hx' : x ∈ (Finset.range (3 ^ J)).image (fun m => (z + m * v) % 3 ^ J) := by
        rw [himg]
        exact Finset.mem_range.mpr hx.1
      simp only [Finset.mem_image] at hx'
      obtain ⟨m, hm, hfm⟩ := hx'
      have hm' : m < 3 ^ J := Finset.mem_range.mp hm
      have hmemm : op114_n04c_freeB e z v m J = true := by
        apply (hres m).2
        rw [hfm]
        exact hx.2
      simp only [Finset.mem_image]
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmemm⟩, hfm⟩
  unfold op114_n04c_N op114_n04c_classes
  rw [← hOD, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
  exact hcancel x y hx.1 hy.1 hxy

/-! ## §5 (c) The three trees at depths 1, 2, 3: the charts (1,1), (1,2), (1,3) -/

/-- The depth-1 tree of the chart (1,1) (seed 1, seed tail 2): three classes.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_one_one :
    (List.range 3).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 1)) / 3 ^ 1) (c 1 / 3 ^ 1)
      ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 1)) r 1) = [0, 1, 2] := by
  decide

/-- The depth-2 tree of the chart (1,1): seven classes.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_one_two :
    (List.range 9).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 1)) / 3 ^ 1) (c 1 / 3 ^ 1)
      ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 1)) r 2) = [0, 1, 2, 3, 4, 5, 8] := by
  decide

/-- The depth-3 tree of the chart (1,1): eighteen classes.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_one_three :
    (List.range 27).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 1)) / 3 ^ 1) (c 1 / 3 ^ 1)
      ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 1)) r 3) =
    [0, 1, 3, 4, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 23, 26] := by
  decide

/-- The depth-1 tree of the chart (1,2) (seed 3, seed tail 0): two classes.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_two_one :
    (List.range 3).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 2)) / 3 ^ 2) (c 1 / 3 ^ 2)
      ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 2)) r 1) = [0, 1] := by
  decide

/-- The depth-2 tree of the chart (1,2): six classes.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_two_two :
    (List.range 9).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 2)) / 3 ^ 2) (c 1 / 3 ^ 2)
      ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 2)) r 2) = [0, 1, 3, 4, 6, 7] := by
  decide

/-- The depth-3 tree of the chart (1,2): fourteen classes.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_two_three :
    (List.range 27).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 2)) / 3 ^ 2) (c 1 / 3 ^ 2)
      ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 2)) r 3) =
    [0, 3, 6, 7, 9, 10, 12, 13, 16, 19, 21, 22, 24, 25] := by
  decide

/-- The depth-1 tree of the chart (1,3) (seed 1, seed tail 0): three classes.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_three_one :
    (List.range 3).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 3)) / 3 ^ 3) (c 1 / 3 ^ 3)
      ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 3)) r 1) = [0, 1, 2] := by
  decide

/-- The depth-2 tree of the chart (1,3): seven classes.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_three_two :
    (List.range 9).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 3)) / 3 ^ 3) (c 1 / 3 ^ 3)
      ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 3)) r 2) = [0, 1, 2, 3, 4, 7, 8] := by
  decide

/-- The depth-3 tree of the chart (1,3): eighteen classes.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_three_three :
    (List.range 27).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 3)) / 3 ^ 3) (c 1 / 3 ^ 3)
      ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 3)) r 3) =
    [0, 2, 3, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 22, 25, 26] := by
  decide

/-- Auxiliary bridge from a filter table to the membership of the class.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n04c_aux_mem_of_filter {p : Nat → Bool} {l : List Nat} {N : Nat}
    (h : (List.range N).filter p = l) (r : Nat) (hr : r < N) : p r = true ↔ r ∈ l := by
  constructor
  · intro hp
    rw [← h]
    exact List.mem_filter.2 ⟨List.mem_range.2 hr, hp⟩
  · intro hm
    rw [← h] at hm
    exact (List.mem_filter.1 hm).2

/-- THE ORBIT TREE OF THE CHART (1,1) AT DEPTHS 1, 2, 3: the classes `m mod 3`, `m mod 9`, `m mod 27` whose orbit
is bad below the depth are the listed classes — sizes 3, 7, 18 (the uniform charts have 2, 5, 12).
LABEL: NEW (kernel-decided tables through (a')). -/
-- LABEL: NEW
theorem op114_n04c_tree_one_one (m : Nat) :
    (GSTOmegaBadPrefix 1 1 m 1 ↔ m % 3 ∈ [0, 1, 2]) ∧
      (GSTOmegaBadPrefix 1 1 m 2 ↔ m % 9 ∈ [0, 1, 2, 3, 4, 5, 8]) ∧
      (GSTOmegaBadPrefix 1 1 m 3 ↔ m % 27 ∈ [0, 1, 3, 4, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 23, 26]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [op114_n04c_badPrefix_iff_unit_class 1 1 m 1 (by decide) (by decide)]
    exact op114_n04c_aux_mem_of_filter op114_n04c_table_one_one_one (m % 3 ^ 1) (Nat.mod_lt _ (by decide))
  · rw [op114_n04c_badPrefix_iff_unit_class 1 1 m 2 (by decide) (by decide)]
    have h9 : (3 : Nat) ^ 2 = 9 := by decide
    rw [h9]
    exact op114_n04c_aux_mem_of_filter op114_n04c_table_one_one_two (m % 9) (Nat.mod_lt _ (by decide))
  · rw [op114_n04c_badPrefix_iff_unit_class 1 1 m 3 (by decide) (by decide)]
    have h27 : (3 : Nat) ^ 3 = 27 := by decide
    rw [h27]
    exact op114_n04c_aux_mem_of_filter op114_n04c_table_one_one_three (m % 27) (Nat.mod_lt _ (by decide))

/-- THE ORBIT TREE OF THE CHART (1,2) AT DEPTHS 1, 2, 3: sizes 2, 6, 14.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n04c_tree_one_two (m : Nat) :
    (GSTOmegaBadPrefix 1 2 m 1 ↔ m % 3 ∈ [0, 1]) ∧
      (GSTOmegaBadPrefix 1 2 m 2 ↔ m % 9 ∈ [0, 1, 3, 4, 6, 7]) ∧
      (GSTOmegaBadPrefix 1 2 m 3 ↔ m % 27 ∈ [0, 3, 6, 7, 9, 10, 12, 13, 16, 19, 21, 22, 24, 25]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [op114_n04c_badPrefix_iff_unit_class 1 2 m 1 (by decide) (by decide)]
    exact op114_n04c_aux_mem_of_filter op114_n04c_table_one_two_one (m % 3 ^ 1) (Nat.mod_lt _ (by decide))
  · rw [op114_n04c_badPrefix_iff_unit_class 1 2 m 2 (by decide) (by decide)]
    have h9 : (3 : Nat) ^ 2 = 9 := by decide
    rw [h9]
    exact op114_n04c_aux_mem_of_filter op114_n04c_table_one_two_two (m % 9) (Nat.mod_lt _ (by decide))
  · rw [op114_n04c_badPrefix_iff_unit_class 1 2 m 3 (by decide) (by decide)]
    have h27 : (3 : Nat) ^ 3 = 27 := by decide
    rw [h27]
    exact op114_n04c_aux_mem_of_filter op114_n04c_table_one_two_three (m % 27) (Nat.mod_lt _ (by decide))

/-- THE ORBIT TREE OF THE CHART (1,3) AT DEPTHS 1, 2, 3: sizes 3, 7, 18.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n04c_tree_one_three (m : Nat) :
    (GSTOmegaBadPrefix 1 3 m 1 ↔ m % 3 ∈ [0, 1, 2]) ∧
      (GSTOmegaBadPrefix 1 3 m 2 ↔ m % 9 ∈ [0, 1, 2, 3, 4, 7, 8]) ∧
      (GSTOmegaBadPrefix 1 3 m 3 ↔ m % 27 ∈ [0, 2, 3, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 22, 25, 26]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [op114_n04c_badPrefix_iff_unit_class 1 3 m 1 (by decide) (by decide)]
    exact op114_n04c_aux_mem_of_filter op114_n04c_table_one_three_one (m % 3 ^ 1) (Nat.mod_lt _ (by decide))
  · rw [op114_n04c_badPrefix_iff_unit_class 1 3 m 2 (by decide) (by decide)]
    have h9 : (3 : Nat) ^ 2 = 9 := by decide
    rw [h9]
    exact op114_n04c_aux_mem_of_filter op114_n04c_table_one_three_two (m % 9) (Nat.mod_lt _ (by decide))
  · rw [op114_n04c_badPrefix_iff_unit_class 1 3 m 3 (by decide) (by decide)]
    have h27 : (3 : Nat) ^ 3 = 27 := by decide
    rw [h27]
    exact op114_n04c_aux_mem_of_filter op114_n04c_table_one_three_three (m % 27) (Nat.mod_lt _ (by decide))

/-- THE SIZES OF THE THREE DEPTH-3 TREES on the seeded tree (kernel-decided): 18, 14, 18 classes modulo 27.
LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_sizes_three :
    ((Finset.range 27).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 1)) / 3 ^ 1) (c 1 / 3 ^ 1)
        ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 1)) r 3 = true)).card = 18 ∧
      ((Finset.range 27).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 2)) / 3 ^ 2) (c 1 / 3 ^ 2)
        ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 2)) r 3 = true)).card = 14 ∧
      ((Finset.range 27).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 3)) / 3 ^ 3) (c 1 / 3 ^ 3)
        ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 3)) r 3 = true)).card = 18 := by
  decide

/-- THE SIZES OF THE THREE DEPTH-2 TREES on the seeded tree (kernel-decided): 7, 6, 7 classes modulo 9.
LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_sizes_two :
    ((Finset.range 9).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 1)) / 3 ^ 1) (c 1 / 3 ^ 1)
        ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 1)) r 2 = true)).card = 7 ∧
      ((Finset.range 9).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 2)) / 3 ^ 2) (c 1 / 3 ^ 2)
        ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 2)) r 2 = true)).card = 6 ∧
      ((Finset.range 9).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 3)) / 3 ^ 3) (c 1 / 3 ^ 3)
        ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 3)) r 2 = true)).card = 7 := by
  decide

/-- THE SIZES OF THE THREE DEPTH-1 TREES on the seeded tree (kernel-decided): 3, 2, 3 classes modulo 3.
LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_sizes_one :
    ((Finset.range 3).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 1)) / 3 ^ 1) (c 1 / 3 ^ 1)
        ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 1)) r 1 = true)).card = 3 ∧
      ((Finset.range 3).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 2)) / 3 ^ 2) (c 1 / 3 ^ 2)
        ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 2)) r 1 = true)).card = 2 ∧
      ((Finset.range 3).filter (fun r => op114_n04c_freeB ((4 * (c 1 % 3 ^ 3)) / 3 ^ 3) (c 1 / 3 ^ 3)
        ((1 + 3 ^ (1 + 1) * c 1) * c (1 + 3)) r 1 = true)).card = 3 := by
  decide

/-! ## §6 (d) The exit of the small worlds' charts: every chart `(1, k)`, every origin `1 ≤ m < 27` -/

/-- The tower value modulo `3^L` by the modular recursion (a computational device; equal to `c t % 3^L` by the
next theorem).  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n04c_cmod : Nat → Nat → Nat
  | 0, L => 7 % 3 ^ L
  | 1, L => 7 % 3 ^ L
  | t + 2, L =>
      (op114_n04c_cmod (t + 1) L + 3 ^ (t + 2) * (op114_n04c_cmod (t + 1) L) ^ 2 +
        3 ^ (2 * (t + 1) + 1) * (op114_n04c_cmod (t + 1) L) ^ 3) % 3 ^ L

/-- A congruence is preserved by powers (auxiliary; `Nat.mul_mod`, induction on the exponent).
LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n04c_aux_pow_mod (a b L : Nat) : ∀ i : Nat, a % 3 ^ L = b % 3 ^ L → a ^ i % 3 ^ L = b ^ i % 3 ^ L
  | 0, _ => rfl
  | i + 1, h => by
      rw [Nat.pow_succ a i, Nat.pow_succ b i, Nat.mul_mod (a ^ i) a (3 ^ L), Nat.mul_mod (b ^ i) b (3 ^ L),
        op114_n04c_aux_pow_mod a b L i h, h]

/-- The modular recursion IS the tower value modulo `3^L`.  LABEL: NEW (`c` L255 × `Nat.ModEq`). -/
-- LABEL: NEW
theorem op114_n04c_cmod_eq : ∀ t L : Nat, op114_n04c_cmod t L = c t % 3 ^ L
  | 0, L => rfl
  | 1, L => rfl
  | t + 2, L => by
      have hn : op114_n04c_cmod (t + 1) L % 3 ^ L = c (t + 1) % 3 ^ L := by
        rw [op114_n04c_cmod_eq (t + 1) L]
        exact Nat.mod_mod _ _
      show (op114_n04c_cmod (t + 1) L + 3 ^ (t + 2) * (op114_n04c_cmod (t + 1) L) ^ 2 +
          3 ^ (2 * (t + 1) + 1) * (op114_n04c_cmod (t + 1) L) ^ 3) % 3 ^ L =
        (c (t + 1) + 3 ^ (t + 2) * (c (t + 1)) ^ 2 + 3 ^ (2 * (t + 1) + 1) * (c (t + 1)) ^ 3) % 3 ^ L
      exact Nat.ModEq.add (Nat.ModEq.add hn
          (Nat.ModEq.mul (Nat.ModEq.refl _) (op114_n04c_aux_pow_mod _ _ L 2 hn)))
        (Nat.ModEq.mul (Nat.ModEq.refl _) (op114_n04c_aux_pow_mod _ _ L 3 hn))

/-- The coefficient by the multiplicative recursion (a computational device; equal to A2's coefficient by
`op114_n04c_chooseF_eq`).  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n04c_chooseF : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => op114_n04c_chooseF n k * (n + 1) / (k + 1)

/-- ABSORPTION for A2's coefficient: `(k+1) * C (n, k+1) = C (n, k) * (n - k)`.  LABEL: NEW (induction on `n`;
A2's recursion `op114_a2_choose_step`, B4 `op114_b4_choose_one`, A2 `op114_a2_choose_zero_of_lt`). -/
-- LABEL: NEW
theorem op114_n04c_choose_absorb (n : Nat) : ∀ k : Nat,
    (k + 1) * op114_a2_choose n (k + 1) = op114_a2_choose n k * (n - k) := by
  induction n with
  | zero =>
      intro k
      cases k with
      | zero => decide
      | succ k =>
          have h1 : op114_a2_choose 0 (k + 1 + 1) = 0 := op114_a2_choose_zero_of_lt 0 (k + 1 + 1) (by omega)
          have h2 : op114_a2_choose 0 (k + 1) = 0 := op114_a2_choose_zero_of_lt 0 (k + 1) (by omega)
          rw [h1, h2]
          omega
  | succ n ih =>
      intro k
      rw [op114_a2_choose_step n k]
      cases k with
      | zero =>
          have h0 : op114_a2_choose n 0 = 1 := by
            cases n <;> rfl
          have h1 : op114_a2_choose (n + 1) 0 = 1 := rfl
          show (0 + 1) * (op114_a2_choose n 0 + op114_a2_choose n (0 + 1)) =
            op114_a2_choose (n + 1) 0 * (n + 1 - 0)
          rw [op114_b4_choose_one n, h0, h1]
          omega
      | succ k =>
          rw [op114_a2_choose_step n k]
          rcases Nat.lt_or_ge k n with hkn | hkn
          · obtain ⟨d, hd⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
            subst hd
            have ih1 := ih k
            have ih2 := ih (k + 1)
            have e1 : k + 1 + d - k = d + 1 := by omega
            have e2 : k + 1 + d - (k + 1) = d := by omega
            have e3 : k + 1 + d + 1 - (k + 1) = d + 1 := by omega
            rw [e1] at ih1
            rw [e2] at ih2
            rw [e3]
            linear_combination ih2 + ih1
          · have hz1 : op114_a2_choose n (k + 1) = 0 := op114_a2_choose_zero_of_lt n (k + 1) (by omega)
            have hz2 : op114_a2_choose n (k + 2) = 0 := op114_a2_choose_zero_of_lt n (k + 2) (by omega)
            have hs : n + 1 - (k + 1) = 0 := by omega
            rw [hz1, hz2, hs]
            simp

/-- The multiplicative recursion IS A2's coefficient.  LABEL: NEW (`op114_n04c_choose_absorb` ×
`Nat.div_eq_of_eq_mul_left`). -/
-- LABEL: NEW
theorem op114_n04c_chooseF_eq : ∀ n k : Nat, op114_n04c_chooseF n k = op114_a2_choose n k
  | n, 0 => by cases n <;> rfl
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
      show op114_n04c_chooseF n k * (n + 1) / (k + 1) = op114_a2_choose (n + 1) (k + 1)
      rw [op114_a2_choose_step n k]
      have hab := op114_n04c_choose_absorb n k
      have hkey : (k + 1) * (op114_a2_choose n k + op114_a2_choose n (k + 1)) = op114_a2_choose n k * (n + 1) := by
        rcases Nat.lt_trichotomy k n with hkn | hkn | hkn
        · have e : k + 1 + (n - k) = n + 1 := by omega
          calc (k + 1) * (op114_a2_choose n k + op114_a2_choose n (k + 1))
              = (k + 1) * op114_a2_choose n k + (k + 1) * op114_a2_choose n (k + 1) := Nat.mul_add _ _ _
            _ = (k + 1) * op114_a2_choose n k + op114_a2_choose n k * (n - k) := by rw [hab]
            _ = op114_a2_choose n k * ((k + 1) + (n - k)) := by ring
            _ = op114_a2_choose n k * (n + 1) := by rw [e]
        · rw [hkn, op114_a2_choose_zero_of_lt n (n + 1) (by omega)]
          ring
        · rw [op114_a2_choose_zero_of_lt n k (by omega), op114_a2_choose_zero_of_lt n (k + 1) (by omega)]
          ring
      rw [op114_n04c_chooseF_eq n k]
      refine Nat.div_eq_of_eq_mul_left (by omega : 0 < k + 1) ?_
      calc op114_a2_choose n k * (n + 1)
          = (k + 1) * (op114_a2_choose n k + op114_a2_choose n (k + 1)) := hkey.symm
        _ = (op114_a2_choose n k + op114_a2_choose n (k + 1)) * (k + 1) := Nat.mul_comm _ _

/-- The term of order `i` of the modular block (a computational device).  The power of three is capped at
`3^L` (it is a multiple of `3^L` beyond), so every exponent the kernel evaluates is at most `L`.
LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n04c_termF (t m i L : Nat) : Nat :=
  op114_n04c_chooseF m i * 3 ^ (if (t + 1) * i - t - 1 ≤ L then (t + 1) * i - t - 1 else L) *
    (op114_n04c_cmod t L) ^ i

/-- The modular block of order `n` (a computational device).  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n04c_blockF (t m n L : Nat) : Nat := op114_a2_sum (fun i => op114_n04c_termF t m i L) n

/-- The modular chart number (a computational device; congruent to N03C's chart number modulo `3^L`).  LABEL: NEW
(definition). -/
-- LABEL: NEW (definition)
def op114_n04c_chartNumberF (s k m n L : Nat) : Nat :=
  c s / 3 ^ k + (1 + 3 ^ (s + 1) * c s) * op114_n04c_blockF (s + k) m n L

/-- The modular term is N03C's term modulo `3^L`.  LABEL: NEW (`op114_n04c_chooseF_eq`, `op114_n04c_cmod_eq`). -/
-- LABEL: NEW
theorem op114_n04c_termF_congr (t m i L : Nat) :
    op114_n04c_termF t m i L % 3 ^ L = op114_n03c_term t m i % 3 ^ L := by
  unfold op114_n04c_termF op114_n03c_term
  have hc : op114_n04c_chooseF m i % 3 ^ L = op114_a2_choose m i % 3 ^ L := by
    rw [op114_n04c_chooseF_eq]
  have h3 : 3 ^ (if (t + 1) * i - t - 1 ≤ L then (t + 1) * i - t - 1 else L) % 3 ^ L =
      3 ^ ((t + 1) * i - t - 1) % 3 ^ L := by
    by_cases h : (t + 1) * i - t - 1 ≤ L
    · rw [if_pos h]
    · rw [if_neg h, Nat.mod_self,
        Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 (by omega : L ≤ (t + 1) * i - t - 1))]
  have hm : op114_n04c_cmod t L % 3 ^ L = c t % 3 ^ L := by
    rw [op114_n04c_cmod_eq]
    exact Nat.mod_mod _ _
  exact Nat.ModEq.mul (Nat.ModEq.mul hc h3) (op114_n04c_aux_pow_mod _ _ L i hm)

/-- The modular block is N03C's block modulo `3^L`.  LABEL: NEW (`op114_a2_sum_succ`, induction on the order). -/
-- LABEL: NEW
theorem op114_n04c_blockF_congr (t m L : Nat) : ∀ n : Nat,
    op114_n04c_blockF t m n L % 3 ^ L = op114_n03c_block t m n % 3 ^ L
  | 0 => rfl
  | n + 1 => by
      show (op114_n04c_blockF t m n L + op114_n04c_termF t m (n + 1) L) % 3 ^ L =
        (op114_n03c_block t m n + op114_n03c_term t m (n + 1)) % 3 ^ L
      exact Nat.ModEq.add (op114_n04c_blockF_congr t m L n) (op114_n04c_termF_congr t m (n + 1) L)

/-- THE MODULAR CHART NUMBER IS N03C'S CHART NUMBER MODULO `3^L`.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_chartNumberF_congr (s k m n L : Nat) :
    op114_n04c_chartNumberF s k m n L % 3 ^ L = op114_n03c_chartNumber s k m n % 3 ^ L := by
  show (c s / 3 ^ k + (1 + 3 ^ (s + 1) * c s) * op114_n04c_blockF (s + k) m n L) % 3 ^ L =
    (c s / 3 ^ k + (1 + 3 ^ (s + 1) * c s) * op114_n03c_block (s + k) m n) % 3 ^ L
  exact Nat.ModEq.add (Nat.ModEq.refl _)
    (Nat.ModEq.mul (Nat.ModEq.refl _) (op114_n04c_blockF_congr (s + k) m L n))

/-- The cell flag of the modular chart number at row `j` is the cell flag of the chart number.  LABEL: NEW
(`op114_n02c_aux_residue_cell` × `op114_n3b_aux_affine_residue`). -/
-- LABEL: NEW
theorem op114_n04c_cellB_chartNumberF (D s k m n j : Nat) :
    op114_n03c_cellB D (op114_n04c_chartNumberF s k m n (j + 1)) j =
      op114_n03c_cellB D (op114_n03c_chartNumber s k m n) j := by
  unfold op114_n03c_cellB
  apply decide_eq_decide.2
  obtain ⟨hl, hd, _⟩ := op114_n02c_aux_residue_cell _ _ j (op114_n04c_chartNumberF_congr s k m n (j + 1))
  rw [hd, op114_n3b_aux_affine_residue _ _ _ j hl]

/-- The exit row of the chart `(1, k)` on the modular chart number of order `n`: a Boolean device for the tables
(the kernel avoids the tower values and the naive coefficient recursion).  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n04c_exitRow (k m n : Nat) : Bool :=
  (List.range n).any (fun j =>
    op114_n03c_cellB ((4 * (c 1 % 3 ^ k)) / 3 ^ k) (op114_n04c_chartNumberF 1 k m n (j + 1)) j)

/-- A decided exit table of the chart `(1, k)` through order `n`: every origin `1 ≤ m < 27` has its gate cell.
LABEL: NEW (auxiliary; N03C `op114_n03c_gate_iff_cellB` × `gst_omega_gate_zero_closes_parent`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n04c_aux_exit_of_table (k n : Nat)
    (hall : (List.range 27).all (fun m => decide (op114_n04c_exitRow k m n = decide (1 ≤ m))) = true)
    (m : Nat) (hm1 : 1 ≤ m) (hm : m < 27) :
    ¬ GSTOmegaInfiniteBadTrace 1 k m ∧ GSTNavigationWitness (gstNavigationConstant 1 (1 + 3 ^ k * m)) := by
  have hr : op114_n04c_exitRow k m n = decide (1 ≤ m) :=
    decide_eq_true_iff.1 ((List.all_eq_true).1 hall m (List.mem_range.2 hm))
  have htrue : decide (1 ≤ m) = true := decide_eq_true_iff.2 hm1
  obtain ⟨j, hjmem, hj⟩ := List.any_eq_true.1 (show op114_n04c_exitRow k m n = true from hr.trans htrue)
  have hjn : j < n := List.mem_range.1 hjmem
  have hcell : op114_n03c_cellB ((4 * (c 1 % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber 1 k m n) j = true := by
    rw [← op114_n04c_cellB_chartNumberF _ 1 k m n j]
    exact hj
  have hle : n * 1 ≤ n * (1 + k + 1) := Nat.mul_le_mul_left n (by omega : 1 ≤ 1 + k + 1)
  rw [Nat.mul_one] at hle
  have h0 : GSTOmegaGatePolynomial (gstOmega 1 k m j) = 0 :=
    (op114_n03c_gate_iff_cellB 1 k m n j (by decide) (by omega : j < n * (1 + k + 1))).2 hcell
  exact ⟨fun hbad => hbad j h0, gst_omega_gate_zero_closes_parent 1 k m (by decide) ⟨j, h0⟩⟩

/-- EXIT TABLE of the chart (1,1) (seed 1, seed tail 2): every origin `1 ≤ m < 27` has a gate cell of its chart
number of order 27 at a row `< 27`.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_one :
    (List.range 27).all (fun m => decide (op114_n04c_exitRow 1 m 27 = decide (1 ≤ m))) = true := by
  decide

/-- EXIT TABLE of the chart (1,2) (seed 3): order 25, rows `< 25`.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_two :
    (List.range 27).all (fun m => decide (op114_n04c_exitRow 2 m 25 = decide (1 ≤ m))) = true := by
  decide

/-- EXIT TABLE of the chart (1,3) (seed 1): order 31, rows `< 31`.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_three :
    (List.range 27).all (fun m => decide (op114_n04c_exitRow 3 m 31 = decide (1 ≤ m))) = true := by
  decide

/-- EXIT TABLE of the chart (1,5): order 19, rows `< 19`.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_five :
    (List.range 27).all (fun m => decide (op114_n04c_exitRow 5 m 19 = decide (1 ≤ m))) = true := by
  decide

/-- EXIT TABLE of the chart (1,6): order 37, rows `< 37`.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_six :
    (List.range 27).all (fun m => decide (op114_n04c_exitRow 6 m 37 = decide (1 ≤ m))) = true := by
  decide

/-- EXIT TABLE of the chart (1,7): order 21, rows `< 21`.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_seven :
    (List.range 27).all (fun m => decide (op114_n04c_exitRow 7 m 21 = decide (1 ≤ m))) = true := by
  decide

/-- EXIT TABLE of the chart (1,8): order 13, rows `< 13`.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_eight :
    (List.range 27).all (fun m => decide (op114_n04c_exitRow 8 m 13 = decide (1 ≤ m))) = true := by
  decide

/-- EXIT TABLE of the chart (1,9): order 17, rows `< 17`.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_nine :
    (List.range 27).all (fun m => decide (op114_n04c_exitRow 9 m 17 = decide (1 ≤ m))) = true := by
  decide

/-- EXIT TABLE of the chart (1,10): order 13, rows `< 13`.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_ten :
    (List.range 27).all (fun m => decide (op114_n04c_exitRow 10 m 13 = decide (1 ≤ m))) = true := by
  decide

/-- EXIT TABLE of the chart (1,11): order 16, rows `< 16`.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_table_one_eleven :
    (List.range 27).all (fun m => decide (op114_n04c_exitRow 11 m 16 = decide (1 ≤ m))) = true := by
  decide

/-- THE LEAVING TABLE: every class `m * 64`, `1 ≤ m < 27`, has left N03D's odometer tree by scale 13 (its
odometer with `c 13` read through the residue `c 13 mod 3^14`).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided)
theorem op114_n04c_leave_table :
    ∀ m : Nat, m < 27 → 1 ≤ m →
      ¬ (∀ j < 14, ¬ (gstDigit (m * 64 * op114_n04c_cmod 13 14) j = 2 ∧
        (gstCarry (m * 64 * op114_n04c_cmod 13 14) j = 0 ∨ gstCarry (m * 64 * op114_n04c_cmod 13 14) j = 3))) := by
  decide

/-- Every class `m * 64`, `1 ≤ m < 27`, has left the odometer tree by scale 13.  LABEL: NEW (`op114_n04c_leave_table`
× `op114_n04c_cmod_eq` × N03D `op114_n03d_aux_gf_congr`). -/
-- LABEL: NEW
theorem op114_n04c_leave_thirteen (m : Nat) (hm1 : 1 ≤ m) (hm : m < 27) :
    ¬ op114_n03d_odometer_free (m * 64) 13 := by
  intro h
  unfold op114_n03d_odometer_free at h
  have hm' : op114_n04c_cmod 13 14 % 3 ^ 14 = c 13 % 3 ^ 14 := by
    rw [op114_n04c_cmod_eq]
    exact Nat.mod_mod _ _
  have hcongr : (m * 64 * c 13) % 3 ^ 14 = (m * 64 * op114_n04c_cmod 13 14) % 3 ^ 14 :=
    (Nat.ModEq.mul (Nat.ModEq.refl (m * 64)) hm').symm
  exact op114_n04c_leave_table m hm hm1 ((op114_n03d_aux_gf_congr _ _ _ hcongr).1 h)

/-- EVERY CHART `(1, k)` WITH `k ≥ 12` EXITS: the first block of the child reaches the leaving scale 13 of every
class `m * 64`, `1 ≤ m < 27` (N03D's twist).  LABEL: NEW (N03D `op114_n03d_exit_closes` × `op114_n04c_leave_thirteen`). -/
-- LABEL: NEW
theorem op114_n04c_exit_one_twelve (k m : Nat) (hk : 12 ≤ k) (hm1 : 1 ≤ m) (hm : m < 27) :
    ¬ GSTOmegaInfiniteBadTrace 1 k m ∧ GSTNavigationWitness (gstNavigationConstant 1 (1 + 3 ^ k * m)) := by
  have hu : 4 * c 1 < 3 ^ k := by
    have h4 : (3 : Nat) ^ 4 = 81 := by decide
    have hle : 3 ^ 4 ≤ 3 ^ k := Nat.pow_le_pow_of_le (by decide : 1 < 3) (by omega : 4 ≤ k)
    rw [h4] at hle
    have hc1 : c 1 = 7 := by decide
    omega
  have h64 : (4 : Nat) ^ (3 ^ 1) = 64 := by decide
  apply op114_n03d_exit_closes 1 k m 13 (by decide) hu (by omega : 13 ≤ 1 + k)
  rw [h64]
  exact op114_n04c_leave_thirteen m hm1 hm

/-- (d) THE EXIT OF THE SMALL WORLD: for world `s = 1` EVERY chart `(1, k)`, `k ≥ 1`, and EVERY origin
`1 ≤ m < 27` has no complete-bad orbit, and the parent world has a Navigation witness.  The non-uniform charts
`(1,1)`, `(1,2)`, `(1,3)` and the uniform charts `(1,5)`..`(1,11)` are kernel-decided through N03C's chart
numbers (§6), the chart `(1,4)` is N03C's table (origins `< 81`), and every chart `(1, k)` with `k ≥ 12` exits
below the leaving scale 13 through N03D's twist.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n04c_world_one_exit (k m : Nat) (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hm : m < 27) :
    ¬ GSTOmegaInfiniteBadTrace 1 k m ∧ GSTNavigationWitness (gstNavigationConstant 1 (1 + 3 ^ k * m)) := by
  rcases Nat.lt_or_ge k 12 with hlt | hge
  · have hd : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact op114_n04c_aux_exit_of_table 1 27 op114_n04c_table_one_one m hm1 hm
    · exact op114_n04c_aux_exit_of_table 2 25 op114_n04c_table_one_two m hm1 hm
    · exact op114_n04c_aux_exit_of_table 3 31 op114_n04c_table_one_three m hm1 hm
    · exact op114_n03c_not_bad_one_four m hm1 (by omega : m < 81)
    · exact op114_n04c_aux_exit_of_table 5 19 op114_n04c_table_one_five m hm1 hm
    · exact op114_n04c_aux_exit_of_table 6 37 op114_n04c_table_one_six m hm1 hm
    · exact op114_n04c_aux_exit_of_table 7 21 op114_n04c_table_one_seven m hm1 hm
    · exact op114_n04c_aux_exit_of_table 8 13 op114_n04c_table_one_eight m hm1 hm
    · exact op114_n04c_aux_exit_of_table 9 17 op114_n04c_table_one_nine m hm1 hm
    · exact op114_n04c_aux_exit_of_table 10 13 op114_n04c_table_one_ten m hm1 hm
    · exact op114_n04c_aux_exit_of_table 11 16 op114_n04c_table_one_eleven m hm1 hm
  · exact op114_n04c_exit_one_twelve k m hge hm1 hm

/-- The sizes of the seeded trees of the three charts at depth `J` equal the sizes of the canonical seeded trees of
their seeds (`op114_n04c_N_unit`): the three size sequences are the sizes of the trees of seed 1, 2 and 3.
LABEL: NEW (`op114_n04c_N_unit`; the scale values are units modulo three). -/
-- LABEL: NEW
theorem op114_n04c_sizes_unit (k J : Nat) :
    op114_n04c_N ((4 * (c 1 % 3 ^ k)) / 3 ^ k) (c 1 / 3 ^ k) ((1 + 3 ^ (1 + 1) * c 1) * c (1 + k)) J =
      op114_n04c_N ((4 * (c 1 % 3 ^ k)) / 3 ^ k) 0 1 J := by
  apply op114_n04c_N_unit
  have hc : c (1 + k) % 3 = 1 := op114_n03c_aux_c_mod_three (1 + k) (by omega)
  have hz : (3 ^ (1 + 1) * c 1) % 3 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_mul_of_dvd_left (by decide : (3 : Nat) ∣ 3 ^ (1 + 1)) (c 1)
  have hz2 : (1 + 3 ^ (1 + 1) * c 1) % 3 = 1 := by
    rw [Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod]
  show ((1 + 3 ^ (1 + 1) * c 1) * c (1 + k)) % 3 = 1
  rw [Nat.mul_mod, hz2, Nat.one_mul, Nat.mod_mod, hc]

/-! ## §7 Axiom audit -/

#print axioms op114_n04c_sgateB_iff
#print axioms op114_n04c_freeB_iff
#print axioms op114_n04c_aux_bool_eq
#print axioms op114_n04c_aux_cell_congr
#print axioms op114_n04c_sgateB_congr
#print axioms op114_n04c_aux_residue_mod
#print axioms op114_n04c_freeB_mod
#print axioms op114_n04c_freeB_value
#print axioms op114_n04c_freeB_scale
#print axioms op114_n04c_freeB_mono
#print axioms op114_n04c_freeB_zero
#print axioms op114_n04c_badPrefix_iff
#print axioms op114_n04c_badPrefix_iff_class
#print axioms op114_n04c_aux_block_one
#print axioms op114_n04c_aux_chartNumber_one
#print axioms op114_n04c_gate_iff_unit
#print axioms op114_n04c_badPrefix_iff_unit
#print axioms op114_n04c_badPrefix_iff_unit_class
#print axioms op114_n04c_lift_residue
#print axioms op114_n04c_lift_rows
#print axioms op114_n04c_lift_digit
#print axioms op114_n04c_lift_carry
#print axioms op114_n04c_lift_iff
#print axioms op114_n04c_fiber_card
#print axioms op114_n04c_two_lifts
#print axioms op114_n04c_lift_exists
#print axioms op114_n04c_mem_classes
#print axioms op114_n04c_prefix
#print axioms op114_n04c_A_eq_sum
#print axioms op114_n04c_B_eq_sum
#print axioms op114_n04c_partition
#print axioms op114_n04c_count
#print axioms op114_n04c_count_bounds
#print axioms op114_n04c_count_lost
#print axioms op114_n04c_aux_add_cancel
#print axioms op114_n04c_N_unit
#print axioms op114_n04c_table_one_one_one
#print axioms op114_n04c_table_one_one_two
#print axioms op114_n04c_table_one_one_three
#print axioms op114_n04c_table_one_two_one
#print axioms op114_n04c_table_one_two_two
#print axioms op114_n04c_table_one_two_three
#print axioms op114_n04c_table_one_three_one
#print axioms op114_n04c_table_one_three_two
#print axioms op114_n04c_table_one_three_three
#print axioms op114_n04c_aux_mem_of_filter
#print axioms op114_n04c_tree_one_one
#print axioms op114_n04c_tree_one_two
#print axioms op114_n04c_tree_one_three
#print axioms op114_n04c_sizes_three
#print axioms op114_n04c_sizes_two
#print axioms op114_n04c_sizes_one
#print axioms op114_n04c_aux_pow_mod
#print axioms op114_n04c_cmod_eq
#print axioms op114_n04c_choose_absorb
#print axioms op114_n04c_chooseF_eq
#print axioms op114_n04c_termF_congr
#print axioms op114_n04c_blockF_congr
#print axioms op114_n04c_chartNumberF_congr
#print axioms op114_n04c_cellB_chartNumberF
#print axioms op114_n04c_aux_exit_of_table
#print axioms op114_n04c_table_one_one
#print axioms op114_n04c_table_one_two
#print axioms op114_n04c_table_one_three
#print axioms op114_n04c_table_one_five
#print axioms op114_n04c_table_one_six
#print axioms op114_n04c_table_one_seven
#print axioms op114_n04c_table_one_eight
#print axioms op114_n04c_table_one_nine
#print axioms op114_n04c_table_one_ten
#print axioms op114_n04c_table_one_eleven
#print axioms op114_n04c_leave_table
#print axioms op114_n04c_leave_thirteen
#print axioms op114_n04c_exit_one_twelve
#print axioms op114_n04c_world_one_exit
#print axioms op114_n04c_sizes_unit
