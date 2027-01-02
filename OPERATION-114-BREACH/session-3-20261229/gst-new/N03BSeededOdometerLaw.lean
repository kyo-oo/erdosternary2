/-
N03BSeededOdometerLaw.lean — seat N03B (round 3), OPERATION 114.
THEME: THE SEEDED ODOMETER — the first block of the parent orbit in EVERY chart, and the exit tables of the
non-weak charts.

Repository mathematics only.  Objects: the monolith `ErdosTernary2.lean` (`c` L255, `gstCarry` L4766, `gstDigit` L4769,
`gstNavigationConstant` L5102, `gst_navigation_affine_product_state` L5631, `gstAffineMulCarry` L6777, `gstOmega` L6870,
`gst_omega_parent_projection` L6925, `gst_omega_gate_polynomial_zero_iff` L6943, `gst_omega_gate_zero_closes_parent`
L6973, `GSTOmegaInfiniteBadTrace` L7035), the lane's R6 (`op114_r6_parent_digit_eq`, `op114_r6_parent_carry_eq`,
`op114_r6_first_block_residue`, `op114_r6_c_tower_residue`, `op114_r6_residue_lower`) and N02C (the seed-shift law
`op114_n02c_seed_shift`, `op114_n02c_robust_plus`, `op114_n02c_aux_chart_seed`, `op114_n02c_aux_residue_cell`,
`op114_n02c_exit_two`).  Mathlib is used inside proofs only (`omega`, `Nat.*` arithmetic lemmas, `List` lemmas,
`decide` on closed numerals; every exponent the kernel sees is at most 32).

VOCABULARY.  A CHART `(s, k, m)` (`s ≥ 1`, `k ≥ 1`, `m ≥ 1`) has the parent world `gstNavigationConstant s (1 + 3^k * m)`
and the child world `T = gstNavigationConstant (s+k) m`.  The parent world splits as `c s % 3^k + 3^k * X` with the
affine product `X = c s / 3^k + 4^(3^s) * T` (L5583); the rows `k + j` of the parent world are the rows `j` of `X` with the
bridge seed `D = (4 * (c s % 3^k)) / 3^k` (L5631).  The SEEDED ODOMETER of the chart is the number
`W = c s / 3^k + m * c (s+k)`: the seed tail `z = c s / 3^k` of the parent plus the first block `m * c (s+k)` of the child
world.  THE FIRST BLOCK is the set of indices `j ≤ s`.  A non-weak chart is a chart with `3^k ≤ c s` (then `z ≥ 1`); a
weak chart has `c s < 3^k`; the uniform charts of N4 / N8 (`4 * c s < 3^k`) are the weak charts with seed `D = 0`.
A Happy Gate at index `j` is a zero of `GSTOmegaGatePolynomial (gstOmega s k m j)` (digit two with carry zero or three).

DUPLICATE CHECK (searches run with dupcheck.sh on the newest branch `55fb83d0`; nearest statements):
  * `seeded|odometer`          → R6 `op114_r6_first_block_digit/_carry/_shifted` (the first block as the odometer
                                 `c s / 3^k + m * c s` of the PARENT's tower value, or `c s * (1 + 3^k m)` at `k + j`),
                                 N4 `op114_n4_uniform_pair` (uniform charts only), N02C `op114_n02c_reflection_cell`
                                 (weak charts only: the parent cell IS the child cell).  No theorem of the branch states
                                 the first block through the CHILD's tower value `m * c (s+k)` for every chart (§1), nor
                                 the world carry at row `k + j` as a plain carry plus a shift (§1).
  * `gstCarry \(gstNavigationConstant` → no theorem of the branch states the carry of a parent WORLD at a row `k + j`
                                 (L5631 states it for the affine product `X` with the full multiplier `4^(3^s)`).
  * `gstAffineMulCarry`        → N02C `op114_n02c_seed_shift` (seed against plain carry for every `X`), applied here.
  * `first_block|exit`         → N4 `op114_n4_first_block_*` / `op114_n4_first_gate_*` (decided tables of the charts
                                 (1,1..4), (2,1..4), (2,10), (3,1..7), (3,32)), N8 `op114_n8_*_exit0` (specific
                                 origins at row 0), N02C `op114_n02c_exit_two/_three` (weak charts, classes 5 and 10
                                 mod 27 at row 2, 5..30 mod 81 at row 3).  The tables of §3 are the charts that are on
                                 no table of the branch: the non-weak charts (2,5..8) and (3,8..30).
  * `∀ k, 1 ≤ k|every cut|every chart` → no theorem of the branch is uniform in the cut over weak AND non-weak charts
                                 (N02C and N8 are uniform over the weak / uniform charts only).
  * `[Rr]eflection`            → R2 `op114_r2_seeded_reflection` (the remaining statement), N02C
                                 `op114_n02c_seeded_reflection` (weak charts of the classes 5 and 10).  Not restated.

CALCULATION (`scripts/swarm/calc/N03BSeededOdometerLaw.py`, `python3 -I`, ALL CHECKS PASSED):
  * Chart facts re-verified: fact 1 (`c s = Z (3^(s-1)) / 3^(s-1)`, `s ≤ 7`), fact 8 (`4^(3^s) = 1 + 3^(s+1) c s`,
    `s ≤ 6`, exact), fact 2 (parent display, 6318 charts `s ≤ 6`, `k ≤ 13`, `m < 82`), identity 5 / fact 12 (the first
    block of the child world `Q t u` is the odometer `u * c t`, `t ≤ 6`, `u < 82`).
  * SEEDED ODOMETER DIGIT LAW, 28431 instances (`s ≤ 6`, `k ≤ 13`, `m < 82`, `j ≤ s`), 0 failures:
    `digit3 (Q s (1 + 3^k m)) (k + j) = digit3 (c s / 3^k + m * c (s+k)) j`.  At `j = s + 1` (the echo block) the
    digit differs in 540 of 810 cases: the law stops at the first block.
  * SEEDED CARRY LAW, the same 28431 instances, 0 failures: `carry (Q s (1 + 3^k m)) (k + j) = gstAffineMulCarry 4 D W j`
    and, for `j ≥ 1`, `= gstCarry W j + shift`, `shift = 1` iff `4 * W % 3^j + D ≥ 3^j`.  Histogram of
    (plain carry of the seeded odometer, shift) over `j ≥ 1`: `(0,0) 5503, (0,1) 1071, (1,0) 4478, (1,1) 1450,
    (2,0) 4199, (2,1) 1743, (3,0) 3669`: carry three never shifts, carry one never gives a gate.
  * EXIT LAW, the same instances: Happy Gate at `j ≤ s` iff `digit3 W j = 2` and the seeded carry is 0 or 3.
  * The Lean flag of §3 (the cell of `c s / 3^k + r * c s` with the seed `D`) against the parent world's cells:
    5499 cells (`s ≤ 3`, `k ≤ 13`, every class `r < 3^(s+1)`, `j ≤ s`), 0 failures.
  * Tower numerals: `c 1 = 7`, `c 2 = 9709` (`3^8 ≤ c 2 < 3^9`), `c 3 = 222399981598543` (`3^30 ≤ c 3 < 3^31`).
    So the non-weak charts are (1,1), (2, 1..8) and (3, 1..30); the uniform charts start at `k = 4, 10, 32`.
    Seeds `D` for `k = 1..10`: s=1: 1,3,1,0,0,0,0,0,0,0 ; s=2: 1,3,2,3,3,1,1,1,1,0 ; s=3: 1,3,2,0,1,0,0,2,3,3.
  * NON-WEAK EXIT TABLES (classes `r mod 3^(s+1)` with a first-block exit; first exit row in brackets):
      s=1: k=1 (N4): {6 [1], 7 [1]}.
      s=2: k=1..4 and 10 are N4's tables (agreement checked).  New: k=5: 13 classes {2,5,8,11,14,16,17,19,20,21,23,24,26};
        k=6: 9 classes {2,7,8,16,17,21,24,25,26}; k=7: 9 classes {3,6,7,8,11,16,17,25,26};
        k=8: 9 classes {1,2,10,11,15,18,19,20,23} (rows: 1→1, 2→1, 10→1, 11→1, 15→2, 18→2, 19→1, 20→1, 23→2).
      s=3: k=1..7 and 32 are N4's tables (agreement checked).  New: k = 8..30, 37 to 51 classes each (§3 lists them);
        e.g. k=30: 51 classes, class 50 exits at row 2 and class 69 at row 2.
    The boolean gate tables of (2,5), (2,6), (2,7), (2,8) are stated in full (§3).
  * REFUTATION OF A PLANNED STATEMENT.  No class `m mod 3^(s+1)` leaves the bad set in the first block at EVERY cut
    `k ≥ 1` (s = 1, 2, 3): the intersection of the exit classes over all cuts is empty (for `s = 2` the classes 5 and 10
    of N02C exit at every cut from `k = 9` on only: neither has a first-block exit at the chart (2,1); see the script).
    The corrected uniform statement: for world 2 the classes 10, 15, 18, 23 mod 27 exit at every cut `k ≥ 8`
    (first exit rows: 10: row 1 at k = 8, row 2 for k ≥ 9; 15: row 2 at k = 8, row 1 for k ≥ 9; 18: row 2 for all
    k ≥ 8; 23: row 2, row 1 (k = 9), row 0 (k ≥ 10)); no other class exits at every cut `k ≥ 8`; for world 3 the classes
    50 and 69 mod 81 exit at every cut `k ≥ 26` (rows 50: 3,2,1,0,2,1,0 at k = 26..32; 69: 3,0,1,3,2,1,1) and no class
    exits at every cut `k ≤ 25`; for world 1 the class 5 mod 9 exits at every cut `k ≥ 2` (rows 0 and 1 at k = 2,
    row 1 at k = 3, row 0 at k ≥ 4).  The charts `k = 9` (world 2) and `k = 31` (world 3) are weak but not uniform
    (seed 1); their exit classes are {5,6,10,13,14,15,18,23,24} and the 36 classes of the script.
  * COMPARISON WITH N8: N8's rows are rows of these tables: (2,5,2) → row 0 is row 0 of the new table (2,5) (class 2
    exits at rows 0 and 1 with carry three); (1,2,2) → row 0 is in N4's table (1,2) (class 2, row 0); (3,4,1) and
    (3,6,2) → row 0 are in N4's tables (3,4) and (3,6) (classes 1 and 2, row 0).  N8's origin-one rows (row 2 for
    `k ≥ 2`, row 7 for `k = 1`, world 1) lie ABOVE the first block (`j ≤ 1`): class 1 has no first-block exit in any
    chart (1,k), as N4's survivor tables say.

THE TARGET IS NOT PROVED HERE.  Residual termination (`GSTResidualOmegaTermination` L7058) and the target remain
unproved inputs.  What remains unproved by this file: (i) the classes without a first-block exit in a given chart (the
survivor classes of the tables; their exits, if any, sit in the echo block `j ≥ s+1`); (ii) every index `j > s` of the
parent orbit (the echo block, where the seeded odometer law fails — 540 of 810 cases above); (iii) a uniform-in-the-cut
statement for the other classes (the classes 5 and 10 mod 27 of N02C exit at every weak cut but have no first-block
exit at the chart (2,1)); (iv) the gate socket (every unit leaves the first-block tree at some scale); (v) R2's seeded
reflection for the non-weak charts.
-/
-- LABELS: every theorem is preceded by a `-- LABEL: NEW` line; the auxiliary lemmas carry `aux` in their name.
-- No sorry / admit / axiom / native_decide / set_option.  `decide` only on closed numerals; the largest exponent the
-- kernel sees is 32 (`3 ^ 32`, `c 3`); every table is a `List.all` over closed lists, never a `∀ k < N`.
import ErdosTernary2
import N02CRobustGateLaw

/-! ## §0 Auxiliary facts: residues and the seeded carry -/

/-- The seeded carry of `4` reads the residue below `3^j` only: equal residues give equal affine carries.
LABEL: NEW (auxiliary: the definition L6777). -/
-- LABEL: NEW (auxiliary)
theorem op114_n3b_aux_affine_residue (D X Y j : Nat) (h : X % 3^j = Y % 3^j) :
    gstAffineMulCarry 4 D X j = gstAffineMulCarry 4 D Y j := by
  simp only [gstAffineMulCarry, h]

/-- The class representative carries the product below the class modulus: `(m % 3^N) * c` and `m * c` agree mod `3^L`
for `L ≤ N`.  LABEL: NEW (auxiliary: `Nat.mul_mod`, `Nat.mod_mod_of_dvd`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n3b_aux_mul_mod (m c N L : Nat) (h : L ≤ N) :
    (m % 3^N * c) % 3^L = (m * c) % 3^L := by
  have hdvd : 3^L ∣ 3^N := Nat.pow_dvd_pow 3 h
  rw [Nat.mul_mod (m % 3^N) c (3^L), Nat.mul_mod m c (3^L), ← Nat.mod_mod_of_dvd m hdvd]

/-- The child's tower value and the parent's give the same odometer below `3^(s+1)`: `m * c (s+k) ≡ m * c s`.
LABEL: NEW (auxiliary: R6 `op114_r6_c_tower_residue`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n3b_aux_child_odometer_residue (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    (m * c (s+k)) % 3^(j+1) = (m * c s) % 3^(j+1) := by
  have hdvd : 3^(j+1) ∣ 3^(s+1) := Nat.pow_dvd_pow 3 (by omega : j + 1 ≤ s + 1)
  rw [Nat.mul_mod m (c (s+k)) (3^(j+1)), Nat.mul_mod m (c s) (3^(j+1)),
    ← Nat.mod_mod_of_dvd (c (s+k)) hdvd, op114_r6_c_tower_residue s k hs, Nat.mod_mod_of_dvd (c s) hdvd]

/-! ## §1 The seeded odometer: the first block of the parent orbit in every chart -/

/-- THE SEEDED RESIDUE.  For every chart `(s, k, m)` and every index `j ≤ s` the affine product
`X = c s / 3^k + 4^(3^s) * Q(s+k, m)` and the seeded odometer `W = c s / 3^k + m * c (s+k)` have the same residue
modulo `3^(j+1)`: the multiplier `4^(3^s)` is `1 + 3^(s+1) * c s` (L371), the child world is `m * c (s+k)` below
`3^(s+1)` (its own first block), and `c (s+k) ≡ c s` there (R6).  No hypothesis on `k`: weak and non-weak charts.
LABEL: NEW (R6 `op114_r6_first_block_residue` × `op114_n3b_aux_child_odometer_residue`). -/
-- LABEL: NEW
theorem op114_n3b_seeded_residue (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^(j+1) =
      (c s / 3^k + m * c (s+k)) % 3^(j+1) := by
  calc (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^(j+1)
      = (c s / 3^k + m * c s) % 3^(j+1) := op114_r6_first_block_residue s k m j hs hj
    _ = (c s / 3^k % 3^(j+1) + (m * c s) % 3^(j+1)) % 3^(j+1) :=
        Nat.add_mod (c s / 3^k) (m * c s) (3^(j+1))
    _ = (c s / 3^k % 3^(j+1) + (m * c (s+k)) % 3^(j+1)) % 3^(j+1) := by
        rw [op114_n3b_aux_child_odometer_residue s k m j hs hj]
    _ = (c s / 3^k + m * c (s+k)) % 3^(j+1) :=
        (Nat.add_mod (c s / 3^k) (m * c (s+k)) (3^(j+1))).symm

/-- THE SEEDED ODOMETER DIGIT LAW.  In EVERY chart `(s, k, m)` the digit of the parent world at row `k + j` (index
`j ≤ s` of the Ω∞ parent orbit) is the digit of the seeded odometer `c s / 3^k + m * c (s+k)` at `j`: the seed tail
of the parent plus the first block `m * c (s+k)` of the child world.  LABEL: NEW (`op114_n3b_seeded_residue` × L6925 ×
R6 `op114_r6_parent_digit_eq`; R6 states the block through `c s`, not through the child's `c (s+k)`). -/
-- LABEL: NEW
theorem op114_n3b_seeded_digit (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    gstDigit (gstNavigationConstant s (1 + 3^k * m)) (k + j) =
      gstDigit (c s / 3^k + m * c (s+k)) j := by
  rw [(gst_omega_parent_projection s k m j hs).1, op114_r6_parent_digit_eq s k m j]
  show (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) / 3^j % 3 =
    (c s / 3^k + m * c (s+k)) / 3^j % 3
  rw [digit_identity (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j,
    digit_identity (c s / 3^k + m * c (s+k)) j, op114_n3b_seeded_residue s k m j hs hj]

/-- THE SEEDED CARRY LAW.  In every chart the carry of the parent world at row `k + j` (`j ≤ s`) is the seeded carry of
the seeded odometer: `gstAffineMulCarry 4 D (c s / 3^k + m * c (s+k)) j` with the bridge seed
`D = (4 * (c s % 3^k)) / 3^k`.  LABEL: NEW (`op114_n3b_seeded_residue` × L6925 × R6 `op114_r6_parent_carry_eq`). -/
-- LABEL: NEW
theorem op114_n3b_seeded_carry (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    gstCarry (gstNavigationConstant s (1 + 3^k * m)) (k + j) =
      gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + m * c (s+k)) j := by
  rw [(gst_omega_parent_projection s k m j hs).2, op114_r6_parent_carry_eq s k m j]
  exact op114_n3b_aux_affine_residue _ _ _ j
    (op114_r6_residue_lower _ _ j (op114_n3b_seeded_residue s k m j hs hj))

/-- THE SHIFT FORM OF THE PARENT CARRY.  For `1 ≤ j ≤ s` the carry of the parent world at row `k + j` is the PLAIN
carry of the seeded odometer plus a shift of zero or one, the shift being one exactly when the low block `4 * W % 3^j`
comes within the seed `D` of the top `3^j` (the seed-shift law of N02C on the seeded odometer).  Weak and non-weak
charts.  LABEL: NEW (`op114_n3b_seeded_carry` × `op114_n02c_seed_shift`). -/
-- LABEL: NEW
theorem op114_n3b_seeded_carry_shift (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hj1 : 1 ≤ j) :
    gstCarry (gstNavigationConstant s (1 + 3^k * m)) (k + j) =
      gstCarry (c s / 3^k + m * c (s+k)) j +
        (if 4 * (c s / 3^k + m * c (s+k)) % 3^j + (4 * (c s % 3^k)) / 3^k < 3^j then 0 else 1) := by
  rw [op114_n3b_seeded_carry s k m j hs hj,
    op114_n02c_seed_shift (c s / 3^k + m * c (s+k)) ((4 * (c s % 3^k)) / 3^k) j hj1
      (op114_n02c_aux_chart_seed s k)]

/-- THE SEEDED CELL OF THE ORBIT.  For `j ≤ s` the parent digit of `gstOmega s k m j` is the digit of the seeded
odometer at `j` and the parent carry is its seeded carry.  LABEL: NEW (the two laws above through L6925). -/
-- LABEL: NEW
theorem op114_n3b_orbit_cell (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    (gstOmega s k m j).parentDigit = gstDigit (c s / 3^k + m * c (s+k)) j ∧
      (gstOmega s k m j).parentCarry =
        gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + m * c (s+k)) j :=
  ⟨(gst_omega_parent_projection s k m j hs).1.symm.trans (op114_n3b_seeded_digit s k m j hs hj),
    (gst_omega_parent_projection s k m j hs).2.symm.trans (op114_n3b_seeded_carry s k m j hs hj)⟩

/-! ## §2 The exit law of the first block -/

/-- THE EXIT LAW (every chart).  For `j ≤ s` the parent orbit has its Happy Gate at index `j` exactly when the seeded
odometer `W = c s / 3^k + m * c (s+k)` has digit two at `j` and its seeded carry (with the bridge seed of the chart)
is zero or three.  Weak and non-weak charts.  LABEL: NEW (`op114_n3b_orbit_cell` × L6943). -/
-- LABEL: NEW
theorem op114_n3b_exit_iff (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔
      gstDigit (c s / 3^k + m * c (s+k)) j = 2 ∧
        (gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + m * c (s+k)) j = 0 ∨
          gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + m * c (s+k)) j = 3) := by
  rw [gst_omega_gate_polynomial_zero_iff]
  obtain ⟨hd, hc⟩ := op114_n3b_orbit_cell s k m j hs hj
  rw [hd, hc]

/-- THE EXIT LAW IN PLAIN CARRIES.  For `1 ≤ j ≤ s` the parent orbit has its Happy Gate at index `j` exactly when the
seeded odometer `W` has digit two at `j` and its PLAIN carry is
  three (a GST+ cell: robust, the seed cannot push the carry of three), or
  two with the shift `3^j ≤ 4 * W % 3^j + D` (the seed lifts the carry two to three), or
  zero without the shift `4 * W % 3^j + D < 3^j` (the NULL cell keeps its gate);
a plain carry of one never gives a gate.  This is N02C's weak-chart exit law read on the seeded odometer, which
removes the hypothesis `c s < 3^k`.  LABEL: NEW (`op114_n3b_exit_iff` × `op114_n02c_seed_shift` ×
`op114_n02c_robust_plus`). -/
-- LABEL: NEW
theorem op114_n3b_exit_iff_plain (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hj1 : 1 ≤ j) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔
      gstDigit (c s / 3^k + m * c (s+k)) j = 2 ∧
        (gstCarry (c s / 3^k + m * c (s+k)) j = 3 ∨
          (gstCarry (c s / 3^k + m * c (s+k)) j = 2 ∧
            3^j ≤ 4 * (c s / 3^k + m * c (s+k)) % 3^j + (4 * (c s % 3^k)) / 3^k) ∨
          (gstCarry (c s / 3^k + m * c (s+k)) j = 0 ∧
            4 * (c s / 3^k + m * c (s+k)) % 3^j + (4 * (c s % 3^k)) / 3^k < 3^j)) := by
  have hc4 : gstCarry (c s / 3^k + m * c (s+k)) j < 4 := gstCarry_lt_four _ j hj1
  have hrob : gstCarry (c s / 3^k + m * c (s+k)) j = 3 →
      4 * (c s / 3^k + m * c (s+k)) % 3^j + (4 * (c s % 3^k)) / 3^k < 3^j := by
    intro h3
    have h1 : gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + m * c (s+k)) j = 3 :=
      op114_n02c_robust_plus _ _ j hj1 (op114_n02c_aux_chart_seed s k) h3
    rw [op114_n02c_seed_shift _ ((4 * (c s % 3^k)) / 3^k) j hj1 (op114_n02c_aux_chart_seed s k), h3] at h1
    by_cases hc : 4 * (c s / 3^k + m * c (s+k)) % 3^j + (4 * (c s % 3^k)) / 3^k < 3^j
    · exact hc
    · rw [if_neg hc] at h1
      exact absurd h1 (by decide)
  rw [op114_n3b_exit_iff s k m j hs hj,
    op114_n02c_seed_shift (c s / 3^k + m * c (s+k)) ((4 * (c s % 3^k)) / 3^k) j hj1
      (op114_n02c_aux_chart_seed s k)]
  by_cases hshift : 4 * (c s / 3^k + m * c (s+k)) % 3^j + (4 * (c s % 3^k)) / 3^k < 3^j
  · rw [if_pos hshift]
    omega
  · rw [if_neg hshift]
    have hnot3 : gstCarry (c s / 3^k + m * c (s+k)) j ≠ 3 := fun h3 => absurd (hrob h3) hshift
    omega

/-- A Happy cell of the seeded odometer closes the chart: no complete-bad orbit, and a Navigation witness for the
parent world.  LABEL: NEW (`op114_n3b_exit_iff` × L6973). -/
-- LABEL: NEW
theorem op114_n3b_exit_of_cell (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s)
    (h : gstDigit (c s / 3^k + m * c (s+k)) j = 2 ∧
      (gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + m * c (s+k)) j = 0 ∨
        gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + m * c (s+k)) j = 3)) :
    ¬ GSTOmegaInfiniteBadTrace s k m ∧ GSTNavigationWitness (gstNavigationConstant s (1 + 3^k * m)) := by
  have h0 : GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := (op114_n3b_exit_iff s k m j hs hj).2 h
  exact ⟨fun hbad => hbad j h0, gst_omega_gate_zero_closes_parent s k m hs ⟨j, h0⟩⟩

/-- ROBUST EXITS OF THE SEEDED ODOMETER.  A GST+ cell of the seeded odometer (digit two, plain carry three) at an
index `1 ≤ j ≤ s` is a Happy Gate of the parent orbit with parent carry three, in every chart: the robust gates of
N02C read on the seeded odometer instead of the affine product.  LABEL: NEW (`op114_n3b_exit_iff_plain`,
`op114_n3b_orbit_cell`, `op114_n02c_robust_plus`). -/
-- LABEL: NEW
theorem op114_n3b_exit_plus (s k m j : Nat) (hs : 1 ≤ s) (hj1 : 1 ≤ j) (hj : j ≤ s)
    (hd : gstDigit (c s / 3^k + m * c (s+k)) j = 2) (hc : gstCarry (c s / 3^k + m * c (s+k)) j = 3) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ∧ (gstOmega s k m j).parentCarry = 3 :=
  ⟨(op114_n3b_exit_iff_plain s k m j hs hj hj1).2 ⟨hd, Or.inl hc⟩,
    (op114_n3b_orbit_cell s k m j hs hj).2.trans
      (op114_n02c_robust_plus _ _ j hj1 (op114_n02c_aux_chart_seed s k) hc)⟩

/-- NULL EXITS OF THE SEEDED ODOMETER.  A NULL cell of the seeded odometer (digit two, plain carry zero) at an index
`1 ≤ j ≤ s` is a Happy Gate exactly when the low block of `4 * W` stays the seed below the top.
LABEL: NEW (`op114_n3b_exit_iff_plain`; N02C's NULL criterion on the seeded odometer). -/
-- LABEL: NEW
theorem op114_n3b_exit_null_iff (s k m j : Nat) (hs : 1 ≤ s) (hj1 : 1 ≤ j) (hj : j ≤ s)
    (hc : gstCarry (c s / 3^k + m * c (s+k)) j = 0) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔
      gstDigit (c s / 3^k + m * c (s+k)) j = 2 ∧
        4 * (c s / 3^k + m * c (s+k)) % 3^j + (4 * (c s % 3^k)) / 3^k < 3^j := by
  rw [op114_n3b_exit_iff_plain s k m j hs hj hj1, hc]
  omega

/-! ## §3 The class bridge and the exit tables of the non-weak charts -/

/-- Boolean gate flag of the first block on the class representative `r` of the chart `(s, k)` at index `j`: the
Happy cell of the seeded odometer `c s / 3^k + r * c s` with the bridge seed of the chart.  A closed numeral for every
literal chart; no power of four and no child tower value enters.  LABEL: NEW (definition). -/
-- LABEL: NEW (definition)
def op114_n3b_gateB (s k r j : Nat) : Bool :=
  decide (gstDigit (c s / 3^k + r * c s) j = 2 ∧
    (gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + r * c s) j = 0 ∨
      gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k) (c s / 3^k + r * c s) j = 3))

/-- THE CLASS BRIDGE.  For `j ≤ s` the Ω∞ gate at index `j` vanishes exactly when the flag of the class
`m % 3^(s+1)` is set: the first block is a statement about the class of `m` alone, read on the seeded odometer.
LABEL: NEW (`op114_n3b_exit_iff` × `op114_n3b_seeded_residue` × N02C `op114_n02c_aux_residue_cell`). -/
-- LABEL: NEW
theorem op114_n3b_gate_iff_gateB (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔ op114_n3b_gateB s k (m % 3^(s+1)) j = true := by
  rw [op114_n3b_gateB, decide_eq_true_iff, op114_n3b_exit_iff s k m j hs hj]
  have hres : (c s / 3^k + m * c (s+k)) % 3^(j+1) =
      (c s / 3^k + (m % 3^(s+1)) * c s) % 3^(j+1) := by
    calc (c s / 3^k + m * c (s+k)) % 3^(j+1)
        = (c s / 3^k + m * c s) % 3^(j+1) := by
          rw [Nat.add_mod (c s / 3^k) (m * c (s+k)) (3^(j+1)),
            Nat.add_mod (c s / 3^k) (m * c s) (3^(j+1)),
            op114_n3b_aux_child_odometer_residue s k m j hs hj]
      _ = (c s / 3^k + (m % 3^(s+1)) * c s) % 3^(j+1) := by
          rw [Nat.add_mod (c s / 3^k) (m * c s) (3^(j+1)),
            Nat.add_mod (c s / 3^k) ((m % 3^(s+1)) * c s) (3^(j+1)),
            op114_n3b_aux_mul_mod m (c s) (s+1) (j+1) (by omega : j + 1 ≤ s + 1)]
  have hcell := op114_n02c_aux_residue_cell _ _ j hres
  rw [hcell.2.1, op114_n3b_aux_affine_residue _ _ _ j hcell.1]

/-- The flag does not depend on the cut inside the uniform charts `4 * c s < 3^k`: the seed tail and the seed vanish
together.  LABEL: NEW (uniform charts; N4 `op114_n4_firstGateB_uniform` for the flag of N4). -/
-- LABEL: NEW
theorem op114_n3b_gateB_uniform (s k k' r j : Nat) (hk : 4 * c s < 3^k) (hk' : 4 * c s < 3^k') :
    op114_n3b_gateB s k r j = op114_n3b_gateB s k' r j := by
  unfold op114_n3b_gateB
  apply decide_eq_decide.2
  have e1 : c s / 3^k = 0 := Nat.div_eq_of_lt (by omega)
  have e2 : c s % 3^k = c s := Nat.mod_eq_of_lt (by omega)
  have e3 : 4 * c s / 3^k = 0 := Nat.div_eq_of_lt hk
  have f1 : c s / 3^k' = 0 := Nat.div_eq_of_lt (by omega)
  have f2 : c s % 3^k' = c s := Nat.mod_eq_of_lt (by omega)
  have f3 : 4 * c s / 3^k' = 0 := Nat.div_eq_of_lt hk'
  rw [e1, e2, e3, Nat.zero_add, f1, f2, f3, Nat.zero_add]

/-- The decided `any` over the first block as an existential.  LABEL: NEW (auxiliary: `List.any_eq_true`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n3b_aux_any_iff (s k r : Nat) :
    ((List.range (s+1)).any (fun j => op114_n3b_gateB s k r j)) = true ↔
      ∃ j, j ≤ s ∧ op114_n3b_gateB s k r j = true := by
  constructor
  · intro h
    obtain ⟨j, hjmem, hj⟩ := List.any_eq_true.1 h
    have hjle : j ≤ s := by
      have hx := List.mem_range.1 hjmem
      omega
    exact ⟨j, hjle, hj⟩
  · rintro ⟨j, hjle, hj⟩
    exact List.any_eq_true.2 ⟨j, List.mem_range.2 (by omega : j < s + 1), hj⟩

/-- A decided table `F` of exit classes: if for every class `r < 3^(s+1)` the first-block flag of `r` is set exactly
when `r ∈ F`, then for every origin `m` the first block of the chart `(s, k)` contains a Happy Gate exactly when the
class of `m` lies in `F`.  LABEL: NEW (`op114_n3b_gate_iff_gateB`). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes (s k : Nat) (hs : 1 ≤ s) (F : List Nat)
    (hF : (List.range (3^(s+1))).all
      (fun r => ((List.range (s+1)).any (fun j => op114_n3b_gateB s k r j)) = F.contains r) = true) :
    ∀ m : Nat, (∃ j, j ≤ s ∧ GSTOmegaGatePolynomial (gstOmega s k m j) = 0) ↔ m % 3^(s+1) ∈ F := by
  intro m
  have hmodlt : m % 3^(s+1) < 3^(s+1) := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))
  have hall : (List.range (s+1)).any (fun j => op114_n3b_gateB s k (m % 3^(s+1)) j) =
      F.contains (m % 3^(s+1)) :=
    of_decide_eq_true ((List.all_eq_true).1 hF (m % 3^(s+1)) (List.mem_range.2 hmodlt))
  constructor
  · rintro ⟨j, hjle, h0⟩
    have hj : (List.range (s+1)).any (fun j => op114_n3b_gateB s k (m % 3^(s+1)) j) = true :=
      List.any_eq_true.2 ⟨j, List.mem_range.2 (by omega : j < s + 1),
        (op114_n3b_gate_iff_gateB s k m j hs hjle).1 h0⟩
    exact List.contains_iff_mem.1 (hall.symm.trans hj)
  · intro hm
    have hcont : F.contains (m % 3^(s+1)) = true := List.contains_iff_mem.2 hm
    have hjany : (List.range (s+1)).any (fun j => op114_n3b_gateB s k (m % 3^(s+1)) j) = true :=
      ((hcont.symm).trans hall.symm).symm
    obtain ⟨j, hjmem, hflag⟩ := List.any_eq_true.1 hjany
    have hjle : j ≤ s := by
      have hx := List.mem_range.1 hjmem
      omega
    exact ⟨j, hjle, (op114_n3b_gate_iff_gateB s k m j hs hjle).2 hflag⟩

/-- THE EXIT CLASSES of the first block of the non-weak charts that are on no table of the branch: `op114_n3b_F s k`
is the list of the classes `r mod 3^(s+1)` whose parent orbit in the chart `(s, k)` has a Happy Gate at some index
`j ≤ s` (computed by the calculation script, certified below by the kernel).  The charts (2, 1..4), (2,10), (3, 1..7)
and (3,32) are N4's tables and are not repeated.  LABEL: NEW (data; theorems below). -/
-- LABEL: NEW (definition; data)
def op114_n3b_F : Nat → Nat → List Nat
  | 2, 5 => [2, 5, 8, 11, 14, 16, 17, 19, 20, 21, 23, 24, 26]
  | 2, 6 => [2, 7, 8, 16, 17, 21, 24, 25, 26]
  | 2, 7 => [3, 6, 7, 8, 11, 16, 17, 25, 26]
  | 2, 8 => [1, 2, 10, 11, 15, 18, 19, 20, 23]
  | 3, 8 => [0, 1, 4, 9, 10, 14, 17, 18, 19, 22, 27, 28, 36, 37, 41, 44, 45, 46, 49, 51, 54, 55, 56, 60, 61, 63, 64, 65, 66, 68, 70, 71, 72, 73, 75, 76, 80]
  | 3, 9 => [0, 3, 5, 6, 9, 10, 12, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 27, 29, 30, 33, 34, 36, 39, 42, 44, 45, 47, 48, 49, 51, 52, 54, 57, 60, 63, 66, 69, 71, 72, 74, 75, 76, 78, 79]
  | 3, 10 => [0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 16, 17, 19, 22, 25, 27, 28, 30, 31, 32, 34, 35, 37, 40, 43, 46, 49, 52, 54, 55, 57, 58, 59, 61, 62, 64, 67, 69, 70, 73, 74, 76, 78, 79]
  | 3, 11 => [0, 1, 3, 4, 8, 9, 10, 13, 18, 19, 23, 26, 27, 28, 31, 36, 37, 45, 46, 50, 53, 54, 55, 58, 60, 63, 64, 65, 69, 70, 72, 73, 74, 75, 77, 79, 80]
  | 3, 12 => [0, 1, 3, 6, 9, 12, 15, 18, 20, 21, 23, 24, 25, 27, 28, 30, 33, 35, 36, 39, 40, 42, 44, 45, 47, 48, 49, 50, 51, 52, 54, 55, 57, 59, 60, 63, 64, 66, 69, 72, 74, 75, 77, 78, 79]
  | 3, 13 => [0, 2, 5, 8, 10, 11, 13, 14, 15, 17, 18, 20, 23, 26, 29, 32, 35, 37, 38, 40, 41, 42, 44, 45, 47, 50, 52, 53, 56, 57, 59, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 74, 76, 77, 80]
  | 3, 14 => [0, 5, 6, 14, 15, 19, 22, 23, 24, 27, 29, 32, 33, 34, 38, 39, 41, 42, 43, 44, 46, 48, 49, 50, 51, 53, 54, 58, 59, 60, 63, 68, 69, 73, 76, 77, 78]
  | 3, 15 => [0, 2, 3, 5, 8, 9, 11, 13, 14, 16, 17, 18, 20, 21, 23, 26, 27, 29, 32, 35, 36, 38, 40, 41, 43, 44, 45, 47, 48, 50, 53, 54, 55, 56, 59, 60, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 74, 75, 77, 79, 80]
  | 3, 16 => [0, 1, 3, 5, 6, 7, 9, 10, 12, 15, 16, 18, 20, 21, 23, 24, 25, 27, 28, 30, 33, 34, 36, 39, 42, 43, 45, 47, 48, 50, 51, 52, 54, 55, 57, 60, 61, 62, 63, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79]
  | 3, 17 => [0, 5, 6, 14, 15, 19, 22, 23, 24, 27, 29, 32, 33, 34, 38, 39, 41, 42, 43, 44, 46, 48, 49, 50, 51, 53, 54, 58, 59, 60, 63, 68, 69, 73, 76, 77, 78]
  | 3, 18 => [0, 2, 3, 5, 8, 9, 11, 13, 14, 16, 17, 18, 20, 21, 23, 26, 27, 29, 32, 35, 36, 38, 40, 41, 43, 44, 45, 47, 48, 50, 53, 54, 55, 56, 59, 60, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 74, 75, 77, 79, 80]
  | 3, 19 => [0, 1, 3, 6, 7, 8, 9, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 30, 32, 33, 34, 36, 37, 39, 42, 43, 45, 47, 48, 50, 51, 52, 54, 55, 57, 60, 61, 63, 66, 69, 70, 72, 74, 75, 77, 78, 79]
  | 3, 20 => [1, 4, 5, 6, 9, 14, 15, 23, 24, 28, 31, 32, 33, 36, 38, 41, 42, 43, 47, 48, 50, 51, 52, 53, 55, 57, 58, 59, 60, 62, 63, 67, 68, 69, 72, 77, 78]
  | 3, 21 => [1, 2, 3, 5, 6, 8, 11, 12, 14, 16, 17, 19, 20, 21, 23, 24, 26, 29, 30, 32, 35, 38, 39, 41, 43, 44, 46, 47, 48, 50, 51, 53, 56, 57, 58, 59, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 80]
  | 3, 22 => [1, 2, 4, 6, 7, 8, 10, 11, 13, 16, 17, 19, 21, 22, 24, 25, 26, 28, 29, 31, 34, 35, 37, 40, 43, 44, 46, 48, 49, 51, 52, 53, 55, 56, 58, 61, 62, 63, 64, 67, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80]
  | 3, 23 => [2, 4, 7, 8, 9, 13, 14, 16, 17, 18, 19, 21, 23, 24, 25, 26, 28, 29, 33, 34, 35, 38, 43, 44, 48, 51, 52, 53, 56, 61, 62, 70, 71, 75, 78, 79, 80]
  | 3, 24 => [0, 1, 3, 5, 6, 7, 8, 10, 11, 15, 16, 17, 20, 25, 26, 30, 33, 34, 35, 38, 43, 44, 52, 53, 57, 60, 61, 62, 65, 67, 70, 71, 72, 76, 77, 79, 80]
  | 3, 25 => [0, 1, 2, 5, 10, 11, 19, 20, 24, 27, 28, 29, 32, 34, 37, 38, 39, 43, 44, 46, 47, 48, 49, 51, 53, 54, 55, 56, 58, 59, 63, 64, 65, 68, 73, 74, 78]
  | 3, 26 => [0, 3, 8, 9, 13, 16, 17, 18, 21, 26, 27, 35, 36, 40, 43, 44, 45, 48, 50, 53, 54, 55, 59, 60, 62, 63, 64, 65, 67, 69, 70, 71, 72, 74, 75, 79, 80]
  | 3, 27 => [0, 1, 3, 6, 7, 8, 9, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 30, 32, 33, 34, 36, 37, 39, 42, 43, 45, 47, 48, 50, 51, 52, 54, 55, 57, 60, 61, 63, 66, 69, 70, 72, 74, 75, 77, 78, 79]
  | 3, 28 => [1, 3, 4, 5, 6, 8, 9, 13, 14, 15, 18, 23, 24, 28, 31, 32, 33, 36, 41, 42, 50, 51, 55, 58, 59, 60, 63, 65, 68, 69, 70, 74, 75, 77, 78, 79, 80]
  | 3, 29 => [1, 2, 3, 5, 6, 8, 11, 12, 14, 17, 20, 21, 23, 25, 26, 28, 29, 30, 32, 33, 35, 38, 39, 40, 41, 44, 45, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 59, 60, 62, 64, 65, 66, 68, 69, 71, 74, 75, 77, 79, 80]
  | 3, 30 => [1, 2, 4, 7, 10, 11, 13, 15, 16, 18, 19, 20, 22, 23, 25, 28, 29, 30, 31, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 49, 50, 52, 54, 55, 56, 58, 59, 61, 64, 65, 67, 69, 70, 72, 73, 74, 76, 77, 79]
  | _, _ => []

/-- Chart (2,5) [`3^5 ≤ c 2`]: the classes modulo 27 whose parent orbit leaves the bad set in its first block.
LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (2,k), k ≤ 4 and k = 10). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_2_5 (m : Nat) :
    (∃ j, j ≤ 2 ∧ GSTOmegaGatePolynomial (gstOmega 2 5 m j) = 0) ↔ m % 27 ∈ op114_n3b_F 2 5 := by
  have h := op114_n3b_exit_classes 2 5 (by decide) (op114_n3b_F 2 5) (by decide) m
  rw [show (3 : Nat) ^ (2 + 1) = 27 from by decide] at h
  exact h

/-- Chart (2,6): the exit classes modulo 27.  LABEL: NEW (kernel-decided table). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_2_6 (m : Nat) :
    (∃ j, j ≤ 2 ∧ GSTOmegaGatePolynomial (gstOmega 2 6 m j) = 0) ↔ m % 27 ∈ op114_n3b_F 2 6 := by
  have h := op114_n3b_exit_classes 2 6 (by decide) (op114_n3b_F 2 6) (by decide) m
  rw [show (3 : Nat) ^ (2 + 1) = 27 from by decide] at h
  exact h

/-- Chart (2,7): the exit classes modulo 27.  LABEL: NEW (kernel-decided table). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_2_7 (m : Nat) :
    (∃ j, j ≤ 2 ∧ GSTOmegaGatePolynomial (gstOmega 2 7 m j) = 0) ↔ m % 27 ∈ op114_n3b_F 2 7 := by
  have h := op114_n3b_exit_classes 2 7 (by decide) (op114_n3b_F 2 7) (by decide) m
  rw [show (3 : Nat) ^ (2 + 1) = 27 from by decide] at h
  exact h

/-- Chart (2,8), the last non-weak chart of world 2: the exit classes modulo 27 are 1, 2, 10, 11, 15, 18, 19, 20, 23.
LABEL: NEW (kernel-decided table). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_2_8 (m : Nat) :
    (∃ j, j ≤ 2 ∧ GSTOmegaGatePolynomial (gstOmega 2 8 m j) = 0) ↔ m % 27 ∈ op114_n3b_F 2 8 := by
  have h := op114_n3b_exit_classes 2 8 (by decide) (op114_n3b_F 2 8) (by decide) m
  rw [show (3 : Nat) ^ (2 + 1) = 27 from by decide] at h
  exact h

/-- THE COMPLETE GATE TABLE of chart (2,5): for every class `r < 27` the gate flags of the indices 0, 1, 2.
LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_gate_table_2_5 :
    (List.range 27).map (fun r => (List.range 3).map (fun j => op114_n3b_gateB 2 5 r j)) =
    [[false, false, false], [false, false, false], [true, true, false], [false, false, false], [false, false, false], [true, false, false], [false, false, false], [false, false, false], [true, false, false], [false, false, false], [false, false, false], [true, true, true], [false, false, false], [false, false, false], [true, false, false], [false, false, false], [false, false, true], [true, false, false], [false, false, false], [false, false, true], [true, true, false], [false, false, true], [false, false, false], [true, false, false], [false, false, true], [false, false, false], [true, false, false]] := by
  decide

/-- THE COMPLETE GATE TABLE of chart (2,6).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_gate_table_2_6 :
    (List.range 27).map (fun r => (List.range 3).map (fun j => op114_n3b_gateB 2 6 r j)) =
    [[false, false, false], [false, false, false], [false, false, true], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, true, false], [false, true, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, true, true], [false, true, false], [false, false, false], [false, false, false], [false, false, false], [false, false, true], [false, false, false], [false, false, false], [false, false, true], [false, true, false], [false, true, false]] := by
  decide

/-- THE COMPLETE GATE TABLE of chart (2,7).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_gate_table_2_7 :
    (List.range 27).map (fun r => (List.range 3).map (fun j => op114_n3b_gateB 2 7 r j)) =
    [[false, false, false], [false, false, false], [false, false, false], [false, false, true], [false, false, false], [false, false, false], [false, false, true], [false, true, false], [false, true, false], [false, false, false], [false, false, false], [false, false, true], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, true, false], [false, true, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, true, true], [false, true, false]] := by
  decide

/-- THE COMPLETE GATE TABLE of chart (2,8).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_gate_table_2_8 :
    (List.range 27).map (fun r => (List.range 3).map (fun j => op114_n3b_gateB 2 8 r j)) =
    [[false, false, false], [false, true, false], [false, true, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, false, false], [false, true, true], [false, true, false], [false, false, false], [false, false, false], [false, false, false], [false, false, true], [false, false, false], [false, false, false], [false, false, true], [false, true, false], [false, true, false], [false, false, false], [false, false, false], [false, false, true], [false, false, false], [false, false, false], [false, false, false]] := by
  decide

/-- Chart (3,8) [`3^8 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_8 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 8 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 8 := by
  have h := op114_n3b_exit_classes 3 8 (by decide) (op114_n3b_F 3 8) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,9) [`3^9 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_9 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 9 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 9 := by
  have h := op114_n3b_exit_classes 3 9 (by decide) (op114_n3b_F 3 9) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,10) [`3^10 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_10 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 10 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 10 := by
  have h := op114_n3b_exit_classes 3 10 (by decide) (op114_n3b_F 3 10) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,11) [`3^11 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_11 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 11 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 11 := by
  have h := op114_n3b_exit_classes 3 11 (by decide) (op114_n3b_F 3 11) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,12) [`3^12 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_12 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 12 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 12 := by
  have h := op114_n3b_exit_classes 3 12 (by decide) (op114_n3b_F 3 12) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,13) [`3^13 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_13 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 13 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 13 := by
  have h := op114_n3b_exit_classes 3 13 (by decide) (op114_n3b_F 3 13) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,14) [`3^14 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_14 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 14 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 14 := by
  have h := op114_n3b_exit_classes 3 14 (by decide) (op114_n3b_F 3 14) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,15) [`3^15 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_15 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 15 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 15 := by
  have h := op114_n3b_exit_classes 3 15 (by decide) (op114_n3b_F 3 15) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,16) [`3^16 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_16 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 16 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 16 := by
  have h := op114_n3b_exit_classes 3 16 (by decide) (op114_n3b_F 3 16) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,17) [`3^17 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_17 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 17 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 17 := by
  have h := op114_n3b_exit_classes 3 17 (by decide) (op114_n3b_F 3 17) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,18) [`3^18 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_18 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 18 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 18 := by
  have h := op114_n3b_exit_classes 3 18 (by decide) (op114_n3b_F 3 18) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,19) [`3^19 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_19 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 19 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 19 := by
  have h := op114_n3b_exit_classes 3 19 (by decide) (op114_n3b_F 3 19) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,20) [`3^20 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_20 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 20 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 20 := by
  have h := op114_n3b_exit_classes 3 20 (by decide) (op114_n3b_F 3 20) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,21) [`3^21 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_21 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 21 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 21 := by
  have h := op114_n3b_exit_classes 3 21 (by decide) (op114_n3b_F 3 21) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,22) [`3^22 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_22 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 22 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 22 := by
  have h := op114_n3b_exit_classes 3 22 (by decide) (op114_n3b_F 3 22) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,23) [`3^23 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_23 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 23 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 23 := by
  have h := op114_n3b_exit_classes 3 23 (by decide) (op114_n3b_F 3 23) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,24) [`3^24 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_24 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 24 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 24 := by
  have h := op114_n3b_exit_classes 3 24 (by decide) (op114_n3b_F 3 24) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,25) [`3^25 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_25 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 25 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 25 := by
  have h := op114_n3b_exit_classes 3 25 (by decide) (op114_n3b_F 3 25) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,26) [`3^26 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_26 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 26 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 26 := by
  have h := op114_n3b_exit_classes 3 26 (by decide) (op114_n3b_F 3 26) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,27) [`3^27 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_27 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 27 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 27 := by
  have h := op114_n3b_exit_classes 3 27 (by decide) (op114_n3b_F 3 27) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,28) [`3^28 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_28 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 28 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 28 := by
  have h := op114_n3b_exit_classes 3 28 (by decide) (op114_n3b_F 3 28) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,29) [`3^29 ≤ c 3`, non-weak]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_29 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 29 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 29 := by
  have h := op114_n3b_exit_classes 3 29 (by decide) (op114_n3b_F 3 29) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h

/-- Chart (3,30) [`3^30 ≤ c 3`, the last non-weak chart of world 3]: the classes modulo 81 whose parent orbit leaves the bad set in its
first block.  LABEL: NEW (kernel-decided table of the seeded odometer; N4 has the charts (3,k), k ≤ 7 and k = 32). -/
-- LABEL: NEW
theorem op114_n3b_exit_classes_3_30 (m : Nat) :
    (∃ j, j ≤ 3 ∧ GSTOmegaGatePolynomial (gstOmega 3 30 m j) = 0) ↔ m % 81 ∈ op114_n3b_F 3 30 := by
  have h := op114_n3b_exit_classes 3 30 (by decide) (op114_n3b_F 3 30) (by decide) m
  rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide] at h
  exact h


/-- A set flag of the class of `m` at index `j ≤ s` destroys the complete-bad orbit.  LABEL: NEW (auxiliary:
`op114_n3b_gate_iff_gateB`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n3b_aux_not_bad_of_flag (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s)
    (h : op114_n3b_gateB s k (m % 3^(s+1)) j = true) : ¬ GSTOmegaInfiniteBadTrace s k m :=
  fun hbad => hbad j ((op114_n3b_gate_iff_gateB s k m j hs hj).2 h)

/-- A set flag of the class of `m` at index `j ≤ s` gives the parent world a Navigation witness.  LABEL: NEW
(auxiliary: `op114_n3b_gate_iff_gateB` × L6973). -/
-- LABEL: NEW (auxiliary)
theorem op114_n3b_aux_witness_of_flag (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s)
    (h : op114_n3b_gateB s k (m % 3^(s+1)) j = true) :
    GSTNavigationWitness (gstNavigationConstant s (1 + 3^k * m)) :=
  gst_omega_gate_zero_closes_parent s k m hs ⟨j, (op114_n3b_gate_iff_gateB s k m j hs hj).2 h⟩

/-! ## §4 Uniform in the cut: the classes that leave the bad set at every cut from one on -/

/-- Membership in the class list of world 2.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n3b_aux_mem_four (a : Nat) (h : a = 10 ∨ a = 15 ∨ a = 18 ∨ a = 23) : a ∈ [10, 15, 18, 23] := by
  rcases h with rfl | rfl | rfl | rfl
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

/-- Membership in the class list of world 3.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n3b_aux_mem_two (a : Nat) (h : a = 50 ∨ a = 69) : a ∈ [50, 69] := by
  rcases h with rfl | rfl
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)

/-- World 2, cut 8 (the last non-weak chart): the classes 10, 15, 18, 23 modulo 27 leave the bad set in the first
block.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_flags_2_8 :
    ([10, 15, 18, 23]).all (fun r => (List.range 3).any (fun j => op114_n3b_gateB 2 8 r j)) = true := by
  decide

/-- World 2, cut 9 (weak, seed one, not uniform): the same classes leave the bad set in the first block.
LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_flags_2_9 :
    ([10, 15, 18, 23]).all (fun r => (List.range 3).any (fun j => op114_n3b_gateB 2 9 r j)) = true := by
  decide

/-- World 2, cut 10 (the first uniform chart): the same classes leave the bad set in the first block.
LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_flags_2_10 :
    ([10, 15, 18, 23]).all (fun r => (List.range 3).any (fun j => op114_n3b_gateB 2 10 r j)) = true := by
  decide

/-- UNIFORM IN THE CUT, WORLD 2.  For EVERY cut `k ≥ 8` and every origin of the classes 10, 15, 18, 23 modulo 27 the
parent orbit of the world 2 has its Happy Gate in the first block, so it carries no complete-bad orbit: the last
non-weak chart `k = 8` (§3), the weak chart `k = 9` with seed one (§3), and every uniform chart `k ≥ 10` (§3 at the
threshold, `op114_n3b_gateB_uniform`).  N02C's uniform statement covers the classes 5 and 10 from `k = 9` on; this one
covers four classes from `k = 8` on, across the weak and the non-weak charts.  LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n3b_uniform_two (k m : Nat) (hk : 8 ≤ k)
    (hm : m % 27 = 10 ∨ m % 27 = 15 ∨ m % 27 = 18 ∨ m % 27 = 23) :
    ¬ GSTOmegaInfiniteBadTrace 2 k m := by
  have hmem : m % 27 ∈ [10, 15, 18, 23] := op114_n3b_aux_mem_four _ hm
  have hmod : m % 3 ^ (2 + 1) = m % 27 := by rw [show (3 : Nat) ^ (2 + 1) = 27 from by decide]
  have hex : ∃ j, j ≤ 2 ∧ op114_n3b_gateB 2 k (m % 27) j = true := by
    by_cases hk10 : 10 ≤ k
    · have hu : 4 * c 2 < 3 ^ k := by
        have h10 : (3 : Nat) ^ 10 = 59049 := by decide
        have hle : 3 ^ 10 ≤ 3 ^ k := Nat.pow_le_pow_of_le (by decide : 1 < 3) hk10
        rw [h10] at hle
        have hc2 : c 2 = 9709 := by decide
        omega
      obtain ⟨j, hj, hf⟩ := (op114_n3b_aux_any_iff 2 10 (m % 27)).1
        ((List.all_eq_true).1 op114_n3b_flags_2_10 (m % 27) hmem)
      exact ⟨j, hj, by rw [op114_n3b_gateB_uniform 2 k 10 (m % 27) j hu (by decide)]; exact hf⟩
    · have h89 : k = 8 ∨ k = 9 := by omega
      rcases h89 with rfl | rfl
      · exact (op114_n3b_aux_any_iff 2 8 (m % 27)).1
          ((List.all_eq_true).1 op114_n3b_flags_2_8 (m % 27) hmem)
      · exact (op114_n3b_aux_any_iff 2 9 (m % 27)).1
          ((List.all_eq_true).1 op114_n3b_flags_2_9 (m % 27) hmem)
  obtain ⟨j, hj, hf⟩ := hex
  rw [← hmod] at hf
  exact op114_n3b_aux_not_bad_of_flag 2 k m j (by decide) hj hf

/-- World 3, cut 26: the classes 50 and 69 modulo 81 leave the bad set in the first block.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_flags_3_26 :
    ([50, 69]).all (fun r => (List.range 4).any (fun j => op114_n3b_gateB 3 26 r j)) = true := by
  decide

/-- World 3, cut 27.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_flags_3_27 :
    ([50, 69]).all (fun r => (List.range 4).any (fun j => op114_n3b_gateB 3 27 r j)) = true := by
  decide

/-- World 3, cut 28.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_flags_3_28 :
    ([50, 69]).all (fun r => (List.range 4).any (fun j => op114_n3b_gateB 3 28 r j)) = true := by
  decide

/-- World 3, cut 29.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_flags_3_29 :
    ([50, 69]).all (fun r => (List.range 4).any (fun j => op114_n3b_gateB 3 29 r j)) = true := by
  decide

/-- World 3, cut 30 (the last non-weak chart).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_flags_3_30 :
    ([50, 69]).all (fun r => (List.range 4).any (fun j => op114_n3b_gateB 3 30 r j)) = true := by
  decide

/-- World 3, cut 31 (weak, seed one, not uniform).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_flags_3_31 :
    ([50, 69]).all (fun r => (List.range 4).any (fun j => op114_n3b_gateB 3 31 r j)) = true := by
  decide

/-- World 3, cut 32 (the first uniform chart).  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_flags_3_32 :
    ([50, 69]).all (fun r => (List.range 4).any (fun j => op114_n3b_gateB 3 32 r j)) = true := by
  decide

/-- UNIFORM IN THE CUT, WORLD 3.  For every cut `k ≥ 26` and every origin of the classes 50 or 69 modulo 81 the parent
orbit of the world 3 has its Happy Gate in the first block: the non-weak charts `k = 26..30` (§3), the weak chart
`k = 31` with seed one, and every uniform chart `k ≥ 32`.  No class leaves at every cut `k ≤ 25` (calculation).
LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n3b_uniform_three (k m : Nat) (hk : 26 ≤ k)
    (hm : m % 81 = 50 ∨ m % 81 = 69) : ¬ GSTOmegaInfiniteBadTrace 3 k m := by
  have hmem : m % 81 ∈ [50, 69] := op114_n3b_aux_mem_two _ hm
  have hmod : m % 3 ^ (3 + 1) = m % 81 := by rw [show (3 : Nat) ^ (3 + 1) = 81 from by decide]
  have hex : ∃ j, j ≤ 3 ∧ op114_n3b_gateB 3 k (m % 81) j = true := by
    by_cases hk32 : 32 ≤ k
    · have hu : 4 * c 3 < 3 ^ k := by
        have h32 : (3 : Nat) ^ 32 = 1853020188851841 := by decide
        have hle : 3 ^ 32 ≤ 3 ^ k := Nat.pow_le_pow_of_le (by decide : 1 < 3) hk32
        rw [h32] at hle
        have hc3 : c 3 = 222399981598543 := by decide
        omega
      obtain ⟨j, hj, hf⟩ := (op114_n3b_aux_any_iff 3 32 (m % 81)).1
        ((List.all_eq_true).1 op114_n3b_flags_3_32 (m % 81) hmem)
      exact ⟨j, hj, by rw [op114_n3b_gateB_uniform 3 k 32 (m % 81) j hu (by decide)]; exact hf⟩
    · have h26 : k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
      rcases h26 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (op114_n3b_aux_any_iff 3 26 (m % 81)).1
          ((List.all_eq_true).1 op114_n3b_flags_3_26 (m % 81) hmem)
      · exact (op114_n3b_aux_any_iff 3 27 (m % 81)).1
          ((List.all_eq_true).1 op114_n3b_flags_3_27 (m % 81) hmem)
      · exact (op114_n3b_aux_any_iff 3 28 (m % 81)).1
          ((List.all_eq_true).1 op114_n3b_flags_3_28 (m % 81) hmem)
      · exact (op114_n3b_aux_any_iff 3 29 (m % 81)).1
          ((List.all_eq_true).1 op114_n3b_flags_3_29 (m % 81) hmem)
      · exact (op114_n3b_aux_any_iff 3 30 (m % 81)).1
          ((List.all_eq_true).1 op114_n3b_flags_3_30 (m % 81) hmem)
      · exact (op114_n3b_aux_any_iff 3 31 (m % 81)).1
          ((List.all_eq_true).1 op114_n3b_flags_3_31 (m % 81) hmem)
  obtain ⟨j, hj, hf⟩ := hex
  rw [← hmod] at hf
  exact op114_n3b_aux_not_bad_of_flag 3 k m j (by decide) hj hf

/-- World 1, cut 2: the class 5 modulo 9 leaves the bad set in the first block (rows 0 and 1).  LABEL: NEW
(kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_flags_1_2 :
    (List.range 2).any (fun j => op114_n3b_gateB 1 2 5 j) = true := by
  decide

/-- World 1, cut 3: the class 5 leaves the bad set at row 1.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_flags_1_3 :
    (List.range 2).any (fun j => op114_n3b_gateB 1 3 5 j) = true := by
  decide

/-- World 1, cut 4 (the first uniform chart): the class 5 leaves the bad set at row 0.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW
theorem op114_n3b_flags_1_4 :
    (List.range 2).any (fun j => op114_n3b_gateB 1 4 5 j) = true := by
  decide

/-- UNIFORM IN THE CUT, WORLD 1.  For every cut `k ≥ 2` and every origin of the class 5 modulo 9 the parent orbit of
the world 1 has its Happy Gate in the first block (the only non-weak chart (1,1) has the exit classes 6 and 7, N4).
LABEL: NEW. -/
-- LABEL: NEW
theorem op114_n3b_uniform_one (k m : Nat) (hk : 2 ≤ k) (hm : m % 9 = 5) :
    ¬ GSTOmegaInfiniteBadTrace 1 k m := by
  have hmod : m % 3 ^ (1 + 1) = m % 9 := by rw [show (3 : Nat) ^ (1 + 1) = 9 from by decide]
  have hex : ∃ j, j ≤ 1 ∧ op114_n3b_gateB 1 k (m % 9) j = true := by
    by_cases hk4 : 4 ≤ k
    · have hu : 4 * c 1 < 3 ^ k := by
        have h4 : (3 : Nat) ^ 4 = 81 := by decide
        have hle : 3 ^ 4 ≤ 3 ^ k := Nat.pow_le_pow_of_le (by decide : 1 < 3) hk4
        rw [h4] at hle
        have hc1 : c 1 = 7 := by decide
        omega
      obtain ⟨j, hj, hf⟩ := (op114_n3b_aux_any_iff 1 4 5).1 op114_n3b_flags_1_4
      refine ⟨j, hj, ?_⟩
      have hm9 : m % 9 = 5 := hm
      rw [hm9, op114_n3b_gateB_uniform 1 k 4 5 j hu (by decide)]
      exact hf
    · have h23 : k = 2 ∨ k = 3 := by omega
      rcases h23 with rfl | rfl
      · have hm9 : m % 9 = 5 := hm
        rw [hm9]
        exact (op114_n3b_aux_any_iff 1 2 5).1 op114_n3b_flags_1_2
      · have hm9 : m % 9 = 5 := hm
        rw [hm9]
        exact (op114_n3b_aux_any_iff 1 3 5).1 op114_n3b_flags_1_3
  obtain ⟨j, hj, hf⟩ := hex
  rw [← hmod] at hf
  exact op114_n3b_aux_not_bad_of_flag 1 k m j (by decide) hj hf

/-! ## §5 Axiom audit -/

#print axioms op114_n3b_aux_affine_residue
#print axioms op114_n3b_aux_mul_mod
#print axioms op114_n3b_aux_child_odometer_residue
#print axioms op114_n3b_seeded_residue
#print axioms op114_n3b_seeded_digit
#print axioms op114_n3b_seeded_carry
#print axioms op114_n3b_seeded_carry_shift
#print axioms op114_n3b_orbit_cell
#print axioms op114_n3b_exit_iff
#print axioms op114_n3b_exit_iff_plain
#print axioms op114_n3b_exit_of_cell
#print axioms op114_n3b_exit_plus
#print axioms op114_n3b_exit_null_iff
#print axioms op114_n3b_gate_iff_gateB
#print axioms op114_n3b_gateB_uniform
#print axioms op114_n3b_aux_any_iff
#print axioms op114_n3b_exit_classes
#print axioms op114_n3b_exit_classes_3_8
#print axioms op114_n3b_exit_classes_3_9
#print axioms op114_n3b_exit_classes_3_10
#print axioms op114_n3b_exit_classes_3_11
#print axioms op114_n3b_exit_classes_3_12
#print axioms op114_n3b_exit_classes_3_13
#print axioms op114_n3b_exit_classes_3_14
#print axioms op114_n3b_exit_classes_3_15
#print axioms op114_n3b_exit_classes_3_16
#print axioms op114_n3b_exit_classes_3_17
#print axioms op114_n3b_exit_classes_3_18
#print axioms op114_n3b_exit_classes_3_19
#print axioms op114_n3b_exit_classes_3_20
#print axioms op114_n3b_exit_classes_3_21
#print axioms op114_n3b_exit_classes_3_22
#print axioms op114_n3b_exit_classes_3_23
#print axioms op114_n3b_exit_classes_3_24
#print axioms op114_n3b_exit_classes_3_25
#print axioms op114_n3b_exit_classes_3_26
#print axioms op114_n3b_exit_classes_3_27
#print axioms op114_n3b_exit_classes_3_28
#print axioms op114_n3b_exit_classes_3_29
#print axioms op114_n3b_exit_classes_3_30
#print axioms op114_n3b_exit_classes_2_5
#print axioms op114_n3b_gate_table_2_5
#print axioms op114_n3b_exit_classes_2_6
#print axioms op114_n3b_gate_table_2_6
#print axioms op114_n3b_exit_classes_2_7
#print axioms op114_n3b_gate_table_2_7
#print axioms op114_n3b_exit_classes_2_8
#print axioms op114_n3b_gate_table_2_8
#print axioms op114_n3b_aux_not_bad_of_flag
#print axioms op114_n3b_aux_witness_of_flag
#print axioms op114_n3b_aux_mem_four
#print axioms op114_n3b_aux_mem_two
#print axioms op114_n3b_flags_2_8
#print axioms op114_n3b_flags_2_9
#print axioms op114_n3b_flags_2_10
#print axioms op114_n3b_uniform_two
#print axioms op114_n3b_flags_3_26
#print axioms op114_n3b_flags_3_27
#print axioms op114_n3b_flags_3_28
#print axioms op114_n3b_flags_3_29
#print axioms op114_n3b_flags_3_30
#print axioms op114_n3b_flags_3_31
#print axioms op114_n3b_flags_3_32
#print axioms op114_n3b_uniform_three
#print axioms op114_n3b_flags_1_2
#print axioms op114_n3b_flags_1_3
#print axioms op114_n3b_flags_1_4
#print axioms op114_n3b_uniform_one
