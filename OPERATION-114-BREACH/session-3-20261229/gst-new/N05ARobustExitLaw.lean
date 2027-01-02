/-
N05ARobustExitLaw.lean — seat N05A (round 5), OPERATION 114.
THEME: THE ROBUST EXIT CLASSES — the GST+ cells (digit two, carry three) of the first block of the child world, the
classes they close on the parent orbit in every chart, the robust exits of the echo block of the uniform charts, and
the robust survivor counts.

Repository mathematics only.  Objects: the monolith `ErdosTernary2.lean` (`c` L255, `c_mod3` L435, `c_mod81_stable`
L3061, `c_mod243_stable` L3086, `gstCarry` L4766, `gstDigit` L4769, `gstNavigationConstant` L5102,
`gstAffineMulCarry` L6777, `gstOmega` L6870, `gst_omega_gate_polynomial_zero_iff` L6943,
`gst_omega_gate_zero_closes_parent` L6973, `GSTOmegaInfiniteBadTrace` L7035), the lane's R2 §6
(`op114_r2_digit_residue`, `op114_r2_carry_residue`, `op114_r2_seeded_reflection`), R6
(`op114_r6_nav_const_linear_residue`, `op114_r6_first_block_residue`, `op114_r6_parent_digit_eq`,
`op114_r6_parent_carry_eq`), N02C (`op114_n02c_aux_residue_cell`, `op114_n02c_aux_carry_three_pos`,
`op114_n02c_reflection_cell`, `op114_n02c_reflection_plus`, `op114_n02c_parent_gate_of_plus_cell`) and N03D
(`op114_n03d_V`, `op114_n03d_aux_c_stable`, `op114_n03d_aux_cell_congr`, `op114_n03d_aux_mul_congr_l/_r`,
`op114_n03d_orbit_cell`).  Mathlib is used inside proofs only (`omega`, `Nat.*` arithmetic lemmas, `Finset`,
`decide` on closed numerals).

VOCABULARY.  A chart `(s, k, m)` (`s ≥ 1`, `k ≥ 1`) has the child world `T = gstNavigationConstant (s+k) m`, the
affine product `X = c s / 3^k + 4^(3^s) * T` (the seeded parent), the seed `δ = (4 * (c s % 3^k)) / 3^k` and the
Ω∞ parent cell `(gstOmega s k m j).parentDigit = gstDigit X j`, `(gstOmega s k m j).parentCarry =
gstAffineMulCarry 4 δ X j`.  A GST+ CELL of a number `Y` at row `j` is `gstDigit Y j = 2 ∧ gstCarry Y j = 3`; by
N02C (`op114_n02c_robust_plus`) a GST+ cell of `X` is a Happy Gate of the parent orbit for EVERY seed.  The ROBUST
EXIT CLASSES of a chart at index `j` are the origins `m` whose affine product `X` has a GST+ cell at row `j`.  A weak
chart has `c s < 3^k` (then the seed tail `c s / 3^k` is zero); a uniform chart has `4 * c s < 3^k` (seed zero).

DUPLICATE CHECK (searches run with dupcheck.sh on the newest branch `2acd0eaf`; nearest statements):
  * `robust|GST\+|carry_three`  → N02C `op114_n02c_robust_plus` (a GST+ cell is a seeded gate for every seed),
                                 `op114_n02c_parent_gate_of_plus_cell` (a GST+ cell of `X` is a parent gate),
                                 `op114_n02c_chart_row_two (s u) (hs : 2 ≤ s) (hu : u % 27 = 5 ∨ u % 27 = 10)`,
                                 `op114_n02c_chart_row_three`, `op114_n02c_exit_two`, `op114_n02c_exit_three`,
                                 `op114_n02c_seeded_reflection` (the classes 5 and 10 modulo 27, index 2).  N02C
                                 states the direction "class → GST+ cell" for rows 2 and 3 only and lists "the GST+
                                 classes of rows ≥ 4 in Lean" as remaining (its header item (iv)).  New here: the
                                 two-sided class tables of rows 0..4 (§1), row 4 with its twenty classes modulo 243,
                                 the exit at index 4 (§2), the class tables of the non-weak charts (§3), the echo
                                 block (§4) and the robust survivor counts (§5).
  * `243`                       → `c_mod243_stable` (L3086, used here), R2 `op114_r2_c_mod243`, N01D
                                 `op114_n01d_E_stable_three`.  No GST+ class table modulo 243 exists on the branch.
  * `row_four|row 4`            → N7 `op114_n7_pow_eight_gate_row_four` (one number), N9 `op114_n9_row_four_class_exits`
                                 (physical Happy cells of the power `4^(3^s (1 + 3^k m))` for `s + k ≤ 3`; another object).
  * `echo`                      → N02A `op114_n02a_echo`, `op114_n02a_echo_table_one_four` (all gates of the echo number
                                 `52 m` of the chart (1,4)), N03C `op114_n03c_echo_two_uniform`.  New here: the GST+-only
                                 tables of the echo block for EVERY uniform cut (indices 2, 3, 4 of the world 1, index 3 of
                                 the world 2).
  * `uniform|4 \* c s < 3 \^ k` → N03D `op114_n03d_orbit_cell` (the parent cell of a uniform chart is the plain cell of
                                 `m V` at every index `< s+k+1`) and `op114_n03d_tree_sizes` (sizes of the gate-free
                                 trees).  New here: the cell read on the row's own scale `c j` twisted by the multiplier
                                 (§4), the GST+ classes of `m V`, the ROBUST tree (GST+ cells only) and its sizes.
  * `c s / 3 \^ k \+ m \* c s`  → R6 `op114_r6_first_block_digit/_carry`, N03B `op114_n3b_exit_plus` (the seeded odometer
                                 `c s / 3^k + m * c (s+k)`; robust exits at `1 ≤ j ≤ s`).  New here: the two-sided
                                 statement on the GST+ cell of the affine product (§3) and the translated class tables
                                 of the non-weak charts (2, k), `k = 1..8`.
  * `\.card = |survivor`        → N03A `op114_n03a_N_one/_two` (gate-free odometer classes, scales 1, 2), N03D
                                 `op114_n03d_tree_sizes`.  No count of GST+-free (robust) classes exists.
  * `parentCarry = 3`           → PH `op114_ph_mirror_survive_mass_eleven` (a mass; another object).

CALCULATION (`scripts/swarm/calc/N05ARobustExitLaw.py`, `python3 -I`, ALL CHECKS PASSED):
  * Chart facts re-verified: 1 (`c s = Z (3^(s-1)) / 3^(s-1)`, `s ≤ 6`), 2 (parent display), 5 (first block = odometer
    `u c s`), 8 (`4^(3^s) = 1 + 3^(s+1) c s`), 9 (the parent projection), 11 (the seed shift), 16 (`X ≡ m V`).
  * THE GST+ RESIDUE SETS: `PLUS_r = {R mod 3^(r+1) : digit two, carry three at row r} = {2·3^r + t : ceil(3^(r+1)/4) ≤
    t < 3^r}`; `|PLUS_r| = 3^r - ceil(3^(r+1)/4)`: rows 0..6 → 0, 0, 2, 6, 20, 60, 182; `PLUS_2 = {25, 26}`,
    `PLUS_3 = {75, …, 80}`, `PLUS_4 = {223, …, 242}`, `PLUS_5 = {669, …, 728}`, `PLUS_6 = {2005, …, 2186}`.
  * THE GST+ CLASS TABLES OF THE FIRST BLOCK (`s ≤ 5`, `u < 3^6`; the classes of row r are `PLUS_r / (c s mod 3^(r+1))`):
    rows 0, 1: none; row 2 (`s ≥ 2`): `u ≡ 5, 10 (mod 27)`; row 3 (`s ≥ 3`): `u ≡ 5, 10, 15, 20, 25, 30 (mod 81)`;
    row 4 (`s ≥ 4`, `c s ≡ 178 (mod 243)`): the twenty classes 4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146,
    161, 172, 176, 187, 202, 217, 232 (mod 243); row 5 (`s ≥ 5`, not in Lean): sixty classes mod 729 beginning
    12, 23, 34, 45, 57, 68, …  The union of the rows 0..4 is 44 classes mod 243: 4, 5, 10, 15, 19, 20, 25, 30, 32, 37, 45,
    59, 60, 64, 75, 86, 90, 91, 96, 101, 106, 111, 113, 116, 118, 131, 140, 145, 146, 161, 167, 172, 176, 177, 182,
    187, 192, 194, 199, 202, 217, 221, 226, 232.
  * THE TRUTH OF THE REFLECTION (`s ≤ 4`, `1 ≤ k ≤ 40`, `r ≤ 4`): the child's GST+ cell at row r reflects to a GST+
    cell of the affine product at index r for every origin of the class exactly when `r ≤ s` AND the seed tail
    `c s / 3^k` is `0` modulo `3^(r+1)`: world 2 at index 2 for `k ≥ 9` (the weak cuts); world 3 at index 2 for
    `k = 13, 31, 32, …` and at index 3 for `k ≥ 31`; world 4 at index 2 for `k = 25..28`, index 3 for `k = 25..27`,
    index 4 for `k = 25, 26`; NEVER at an index `r > s` (the multiplier changes the rows above s).  REFUTATION of the
    planned statement "every chart, `s + k ≥ 3`, `m ≡ 5, …, 30 (mod 81)` exits at index 3": (s,k,m,r) = (2,1,5,2):
    child cell (2,3), parent digit 2, carry of `X` 1; (3,5,5,3): child (2,3), carry of `X` 2; (1,1,5,2): child (2,3),
    parent digit 2, carry of `X` 0; (3,1,5,2): parent digit 0.  The corrected law: in EVERY chart and for every
    index `r ≤ s` the robust exit classes are the classes of `c s / 3^k + m c s` in `PLUS_r` — a translate of the
    child's classes by the seed tail: `m ≡ (v - c s / 3^k) / c s (mod 3^(r+1))`, `v ∈ PLUS_r`; exactly `|PLUS_r|`
    classes at every index `2 ≤ r ≤ s`.  The translated tables of the non-weak charts (2, k) at index 2 (mod 27):
    k=1: {12, 17}; k=2: {0, 22}; k=3: {18, 23}; k=4: {6, 11}; k=5: {11, 16}; k=6: {16, 21}; k=7: {3, 25}; k=8: {10, 15}
    (seed tails 3236, 1078, 359, 119, 39, 13, 4, 1).
  * THE ECHO BLOCK OF THE UNIFORM CHARTS (indices `s < j < s+k+1`): the parent cell at index j is the plain cell of
    `m · c j · (1 + 3^(s+1) c s)` at row j — it depends on (s, j) only, not on k (checked on (1,4), (1,6), (1,9),
    (2,10), (2,12), (2,15), (3,32)).  World 1 (multiplier `64 c j`, `k ≥ 4`): index 2: `m ≡ 1, 14 (mod 27)`;
    index 3: `m ≡ 3, 14, 28, 42, 56, 70 (mod 81)`; index 4 (`214 m ≡ 223..242`): the twenty classes 9, 17, 34, 42, 59,
    76, 84, 101, 109, 118, 126, 143, 151, 168, 176, 185, 193, 210, 218, 235 (mod 243); index 5: 60 classes mod 729.
    World 2 (`k ≥ 10`, multiplier `(1 + 27 c 2) c j ≡ 43 c j (mod 81)`): index 3: `m ≡ 15, 30, 32, 47, 64, 79 (mod 81)`;
    index 4: 11, 28, 45, 62, 73, 79, 90, 96, 107, 113, 124, 141, 158, 175, 192, 203, 209, 220, 226, 237 (mod 243).
    These classes are NOT the child's: the child's GST+ classes at row j (`5, 10, …`) never reflect at `j > s`.
  * THE ROBUST SURVIVOR CLASSES (no GST+ exit at any index `< J`; in uniform charts the orbit is GST+-free below J iff
    `m V` is, `J ≤ s+k+1`, so the classes are `PLUS`-free residues divided by the unit `V`): counts `|R_J|` for
    `J = 1..7`: 3, 9, 25, 71, 199, 561, 1577 (of 3, 9, 27, 81, 243, 729, 2187); killed at the rows 2, 3, 4, 5, 6:
    2, 4, 14, 36, 106 new classes at each row.  Checked against the parent orbit on the charts (1,4), (2,10), (3,32)
    for `J ≤ 6` (identical counts; the classes depend on (s, J) only): (1,4) closed classes at depth 3: {1, 14};
    depth 4: {1, 3, 14, 28, 41, 42, 55, 56, 68, 70}; depth 5: 44 classes.  Fractions closed by robust exits:
    10/81 = 12.3 % of the classes at index ≤ 3, 44/243 = 18.1 % at index ≤ 4, 168/729 = 23.0 % at index ≤ 5 — against
    51/81 and 169/243 closed by ALL gates (the full survivor counts 2, 5, 12, 30, 74, 184): most closures are NULL
    gates and depend on the seed.  Beyond the first block of the child ((1,4), depth 7, 8) the robust counts 1577
    and 4439 are facts of the calculation only.

THE TARGET IS NOT PROVED HERE.  Residual termination (`GSTResidualOmegaTermination` L7058) and the target remain
unproved inputs.  What remains unproved by this file: (i) the robust survivors — the classes without a GST+ exit
(at depth 5 they are 199 of 243 classes; their exits, if any, are NULL gates that depend on the seed, or sit at
indices beyond the first block of the child); (ii) the reflection at indices `r > s` of non-uniform charts and at
`r ≤ s` of the non-weak charts through the CHILD's classes (refuted above: only the translated classes of §3 exit);
(iii) R2's seeded reflection for the robust survivor classes; (iv) the GST+ classes of rows ≥ 5 (row 5 has sixty
classes modulo 729, a fact of the calculation); (v) the gate socket.
-/
-- LABELS: every theorem is preceded by a `-- LABEL: NEW` line; the auxiliary lemmas carry `aux` in their name.
-- No sorry / admit / axiom / native_decide / set_option.  `decide` only on closed numerals; the largest exponent the
-- kernel sees is `3 ^ 5`; the largest tower value evaluated by the kernel is `c 3` (`c 4` enters through
-- `c_mod243_stable` only).
import ErdosTernary2
import N02CRobustGateLaw
import N03DOrbitTreeLaw

/-! ## §0 Auxiliary facts: GST+ cells and residues -/

/-- A GST+ cell (digit two, carry three) at row `r` reads the residue modulo `3^(r+1)` only.
LABEL: NEW (auxiliary: R2 `op114_r2_digit_residue`, `op114_r2_carry_residue`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05a_aux_plus_residue (R r : Nat) :
    (gstDigit R r = 2 ∧ gstCarry R r = 3) ↔
      (gstDigit (R % 3 ^ (r + 1)) r = 2 ∧ gstCarry (R % 3 ^ (r + 1)) r = 3) := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨by rw [op114_r2_digit_residue R (r + 1) r (by omega : r < r + 1)]; exact h1,
      by rw [op114_r2_carry_residue R (r + 1) r (by omega : r ≤ r + 1)]; exact h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨by rw [← op114_r2_digit_residue R (r + 1) r (by omega : r < r + 1)]; exact h1,
      by rw [← op114_r2_carry_residue R (r + 1) r (by omega : r ≤ r + 1)]; exact h2⟩

/-- The carry at index one is at most two.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05a_aux_carry_one (R : Nat) : gstCarry R 1 ≤ 2 := by
  have hlt : R % 3 < 3 := Nat.mod_lt R (by decide)
  show (4 * (R % 3 ^ 1)) / 3 ^ 1 ≤ 2
  rw [Nat.pow_one]
  omega

/-- The carry at index one is at most two, so index one carries no GST+ cell (and index zero neither, since its carry
is zero).  LABEL: NEW (auxiliary: the definitions L4766 / L4769). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05a_aux_plus_rows_zero_one (R : Nat) :
    ¬ (gstDigit R 0 = 2 ∧ gstCarry R 0 = 3) ∧ ¬ (gstDigit R 1 = 2 ∧ gstCarry R 1 = 3) := by
  refine ⟨fun h => absurd (op114_n02c_aux_carry_three_pos R 0 h.2) (by decide), fun h => ?_⟩
  have h1 : gstCarry R 1 ≤ 2 := op114_n05a_aux_carry_one R
  rw [h.2] at h1
  exact absurd h1 (by decide)

/-- The class of `z + m t` modulo `n` depends on the class of `m`.  LABEL: NEW (auxiliary: `Nat.ModEq`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05a_aux_mod_class (z m t n : Nat) : (z + m * t) % n = (z + m % n * t) % n :=
  (Nat.ModEq.add_left z (Nat.ModEq.mul_right t (Nat.mod_mod m n))).symm

/-- Kernel table of the GST+ residues at row two.  LABEL: NEW (decided by the kernel). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_aux_table_two : ∀ r < 27, (gstDigit r 2 = 2 ∧ gstCarry r 2 = 3) ↔ (r = 25 ∨ r = 26) := by
  decide

/-- Kernel table of the GST+ residues at row three.  LABEL: NEW (decided by the kernel). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_aux_table_three : ∀ r < 81, (gstDigit r 3 = 2 ∧ gstCarry r 3 = 3) ↔ (75 ≤ r ∧ r ≤ 80) := by
  decide

/-- A number has the GST+ cell at row two exactly when its residue modulo 27 is 25 or 26.
LABEL: NEW (auxiliary: `op114_n05a_aux_plus_residue` × the kernel table). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05a_aux_plus_two (R : Nat) :
    (gstDigit R 2 = 2 ∧ gstCarry R 2 = 3) ↔ (R % 27 = 25 ∨ R % 27 = 26) := by
  rw [op114_n05a_aux_plus_residue R 2]
  have h27 : (3 : Nat) ^ (2 + 1) = 27 := by decide
  rw [h27]
  exact op114_n05a_aux_table_two (R % 27) (Nat.mod_lt R (by decide))

/-- A number has the GST+ cell at row three exactly when its residue modulo 81 lies between 75 and 80.
LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05a_aux_plus_three (R : Nat) :
    (gstDigit R 3 = 2 ∧ gstCarry R 3 = 3) ↔ (75 ≤ R % 81 ∧ R % 81 ≤ 80) := by
  rw [op114_n05a_aux_plus_residue R 3]
  have h81 : (3 : Nat) ^ (3 + 1) = 81 := by decide
  rw [h81]
  exact op114_n05a_aux_table_three (R % 81) (Nat.mod_lt R (by decide))

/-- A number has the GST+ cell at row four exactly when its residue modulo 243 lies between 223 and 242 (the twenty
GST+ residues of row four: digit two needs the trit `r / 81` equal to two, carry three needs `4 (r % 81) ≥ 243`).
LABEL: NEW (auxiliary; `omega` on the definitions L4766 / L4769 — the 243-row table is beyond the kernel's decision
depth, see the three-chunk bridge below). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05a_aux_plus_four (R : Nat) :
    (gstDigit R 4 = 2 ∧ gstCarry R 4 = 3) ↔ (223 ≤ R % 243 ∧ R % 243 ≤ 242) := by
  rw [op114_n05a_aux_plus_residue R 4]
  have h243 : (3 : Nat) ^ (4 + 1) = 243 := by decide
  rw [h243]
  have hr : R % 243 < 243 := Nat.mod_lt R (by decide)
  show (R % 243 / 3 ^ 4 % 3 = 2 ∧ 4 * (R % 243 % 3 ^ 4) / 3 ^ 4 = 3) ↔ (223 ≤ R % 243 ∧ R % 243 ≤ 242)
  rw [show (3 : Nat) ^ 4 = 81 from by decide]
  omega

/-- THE THREE-CHUNK BRIDGE: a class table over the 243 classes modulo 243 is decided in three tables of 81 classes
(the kernel's decision depth does not reach a single 243-row table).  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05a_aux_table_243 (P : Nat → Prop) (L : List Nat)
    (h1 : ∀ r < 81, P r ↔ r ∈ L) (h2 : ∀ r < 81, P (81 + r) ↔ 81 + r ∈ L)
    (h3 : ∀ r < 81, P (162 + r) ↔ 162 + r ∈ L) : ∀ v < 243, P v ↔ v ∈ L := by
  intro v hv
  rcases Nat.lt_or_ge v 81 with h | h
  · exact h1 v h
  · rcases Nat.lt_or_ge v 162 with h2' | h2'
    · obtain ⟨r, hr, rfl⟩ : ∃ r, r < 81 ∧ v = 81 + r := ⟨v - 81, by omega, by omega⟩
      exact h2 r hr
    · obtain ⟨r, hr, rfl⟩ : ∃ r, r < 81 ∧ v = 162 + r := ⟨v - 162, by omega, by omega⟩
      exact h3 r hr

/-- THE CLASS TABLE BRIDGE: if `t ≡ w (mod n)` with `n = 3^(r+1)` and the GST+ cell at row `r` of `v · w` decides the
membership of `v` in a list for every `v < n`, then the GST+ cell of `m · t` at row `r` decides the class of `m`
modulo `n`.  LABEL: NEW (auxiliary: `op114_n05a_aux_plus_residue` × `Nat.mul_mod`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05a_aux_mul_table (t w r n : Nat) (L : List Nat) (hn : n = 3 ^ (r + 1))
    (hw : t % n = w % n)
    (h : ∀ v < n, (gstDigit (v * w) r = 2 ∧ gstCarry (v * w) r = 3) ↔ v ∈ L) (m : Nat) :
    (gstDigit (m * t) r = 2 ∧ gstCarry (m * t) r = 3) ↔ m % n ∈ L := by
  subst hn
  have hcongr : (m * t) % 3 ^ (r + 1) = (m % 3 ^ (r + 1) * w) % 3 ^ (r + 1) := by
    calc (m * t) % 3 ^ (r + 1) = (m % 3 ^ (r + 1) * (t % 3 ^ (r + 1))) % 3 ^ (r + 1) :=
        Nat.mul_mod m t (3 ^ (r + 1))
      _ = (m % 3 ^ (r + 1) * (w % 3 ^ (r + 1))) % 3 ^ (r + 1) := by rw [hw]
      _ = ((m % 3 ^ (r + 1)) % 3 ^ (r + 1) * (w % 3 ^ (r + 1))) % 3 ^ (r + 1) := by rw [Nat.mod_mod]
      _ = (m % 3 ^ (r + 1) * w) % 3 ^ (r + 1) := (Nat.mul_mod (m % 3 ^ (r + 1)) w (3 ^ (r + 1))).symm
  rw [op114_n05a_aux_plus_residue (m * t) r, hcongr,
    ← op114_n05a_aux_plus_residue (m % 3 ^ (r + 1) * w) r]
  exact h (m % 3 ^ (r + 1)) (Nat.mod_lt m (Nat.pow_pos (by decide : 0 < 3)))

/-- A number congruent to one modulo three is coprime to three.  LABEL: NEW (auxiliary: core `Nat.gcd`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05a_aux_coprime (M : Nat) (h : M % 3 = 1) : M.Coprime 3 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h, Nat.gcd_one_left]

/-- Every uniform chart of the world one has a cut `k ≥ 4`.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05a_aux_k_one (k : Nat) (hk : 4 * c 1 < 3 ^ k) : 4 ≤ k := by
  by_contra hcon
  have hle : 3 ^ k ≤ 3 ^ 3 := Nat.pow_le_pow_of_le (by decide : 1 < 3) (by omega : k ≤ 3)
  have h27 : (3 : Nat) ^ 3 = 27 := by decide
  rw [h27] at hle
  have hc1 : c 1 = 7 := by decide
  rw [hc1] at hk
  omega

/-- Every uniform chart of the world two has a positive cut.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05a_aux_k_two (k : Nat) (hk : 4 * c 2 < 3 ^ k) : 1 ≤ k := by
  by_contra hcon
  have hk0 : k = 0 := by omega
  subst hk0
  rw [Nat.pow_zero] at hk
  have hc2 : c 2 = 9709 := by decide
  rw [hc2] at hk
  omega

/-! ## §1 The GST+ class tables of the first block of the child world -/

/-- ROWS ZERO AND ONE carry no GST+ cell: for every world `s ≥ 1` and every origin the Navigation Constant has
digit-two-carry-three at no index below two.  LABEL: NEW (`op114_n05a_aux_plus_rows_zero_one`). -/
-- LABEL: NEW
theorem op114_n05a_chart_rows_zero_one (s u : Nat) :
    ¬ (gstDigit (gstNavigationConstant s u) 0 = 2 ∧ gstCarry (gstNavigationConstant s u) 0 = 3) ∧
      ¬ (gstDigit (gstNavigationConstant s u) 1 = 2 ∧ gstCarry (gstNavigationConstant s u) 1 = 3) :=
  op114_n05a_aux_plus_rows_zero_one _

/-- ROW TWO, TWO-SIDED.  For every world `s ≥ 2` the Navigation Constant `Q s u` has the GST+ cell at row two exactly
for the classes `u ≡ 5, 10 (mod 27)` (N02C `op114_n02c_chart_row_two` is the "if" direction).
LABEL: NEW (R6 `op114_r6_nav_const_linear_residue` × `op114_s3_c_mod27` × kernel table). -/
-- LABEL: NEW
theorem op114_n05a_chart_row_two_iff (s u : Nat) (hs : 2 ≤ s) :
    (gstDigit (gstNavigationConstant s u) 2 = 2 ∧ gstCarry (gstNavigationConstant s u) 2 = 3) ↔
      (u % 27 = 5 ∨ u % 27 = 10) := by
  have h27 : (3 : Nat) ^ 3 = 27 := by decide
  have hc27 : c s % 27 = 16 := by
    by_cases hs2 : s = 2
    · subst hs2
      decide
    · have h3 : 3 ≤ s := by omega
      rw [← Nat.mod_mod_of_dvd (c s) (by decide : (27 : Nat) ∣ 81), c_mod81_stable s h3]
  have hlin : gstNavigationConstant s u % 3 ^ 3 = (u * c s) % 3 ^ 3 :=
    op114_r6_nav_const_linear_residue s u 3 (by omega : 1 ≤ s) (by omega : 3 ≤ s + 1)
  rw [h27, Nat.mul_mod, hc27] at hlin
  rw [op114_n05a_aux_plus_two (gstNavigationConstant s u), hlin]
  have htab : ∀ v < 27, ((v * 16) % 27 = 25 ∨ (v * 16) % 27 = 26) ↔ (v = 5 ∨ v = 10) := by decide
  exact htab (u % 27) (Nat.mod_lt u (by decide))

/-- ROW THREE, TWO-SIDED.  For every world `s ≥ 3` the Navigation Constant `Q s u` has the GST+ cell at row three
exactly for the classes `u ≡ 5, 10, 15, 20, 25, 30 (mod 81)`.
LABEL: NEW (R6 × `c_mod81_stable` × kernel table; N02C `op114_n02c_chart_row_three` is the "if" direction). -/
-- LABEL: NEW
theorem op114_n05a_chart_row_three_iff (s u : Nat) (hs : 3 ≤ s) :
    (gstDigit (gstNavigationConstant s u) 3 = 2 ∧ gstCarry (gstNavigationConstant s u) 3 = 3) ↔
      u % 81 ∈ [5, 10, 15, 20, 25, 30] := by
  have h81 : (3 : Nat) ^ 4 = 81 := by decide
  have hc81 : c s % 81 = 16 := c_mod81_stable s hs
  have hlin : gstNavigationConstant s u % 3 ^ 4 = (u * c s) % 3 ^ 4 :=
    op114_r6_nav_const_linear_residue s u 4 (by omega : 1 ≤ s) (by omega : 4 ≤ s + 1)
  rw [h81, Nat.mul_mod, hc81] at hlin
  rw [op114_n05a_aux_plus_three (gstNavigationConstant s u), hlin]
  have htab : ∀ v < 81, (75 ≤ (v * 16) % 81 ∧ (v * 16) % 81 ≤ 80) ↔ v ∈ [5, 10, 15, 20, 25, 30] := by decide
  exact htab (u % 81) (Nat.mod_lt u (by decide))

/-- ROW FOUR, TWO-SIDED.  For every world `s ≥ 4` the Navigation Constant `Q s u` has the GST+ cell at row four
exactly for the twenty classes `u ≡ 4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146, 161, 172, 176, 187, 202,
217, 232 (mod 243)` (`c s ≡ 178 (mod 243)`).  LABEL: NEW (R6 × `c_mod243_stable` × kernel table; new on the branch). -/
-- LABEL: NEW
theorem op114_n05a_chart_row_four_iff (s u : Nat) (hs : 4 ≤ s) :
    (gstDigit (gstNavigationConstant s u) 4 = 2 ∧ gstCarry (gstNavigationConstant s u) 4 = 3) ↔
      u % 243 ∈ [4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146, 161, 172, 176, 187, 202, 217, 232] := by
  have h243 : (3 : Nat) ^ 5 = 243 := by decide
  have hc : c s % 243 = 178 := c_mod243_stable s hs
  have hlin : gstNavigationConstant s u % 3 ^ 5 = (u * c s) % 3 ^ 5 :=
    op114_r6_nav_const_linear_residue s u 5 (by omega : 1 ≤ s) (by omega : 5 ≤ s + 1)
  rw [h243, Nat.mul_mod, hc] at hlin
  rw [op114_n05a_aux_plus_four (gstNavigationConstant s u), hlin]
  have htab : ∀ v < 243, (223 ≤ (v * 178) % 243 ∧ (v * 178) % 243 ≤ 242) ↔
      v ∈ [4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146, 161, 172, 176, 187, 202, 217, 232] :=
    op114_n05a_aux_table_243 (fun v => 223 ≤ (v * 178) % 243 ∧ (v * 178) % 243 ≤ 242)
      [4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146, 161, 172, 176, 187, 202, 217, 232]
      (by decide) (by decide) (by decide)
  exact htab (u % 243) (Nat.mod_lt u (by decide))

/-- ROW FOUR OF THE FIRST BLOCK: the twenty classes give the GST+ cell at row four (the "if" direction, N02C's form).
LABEL: NEW (instance of `op114_n05a_chart_row_four_iff`). -/
-- LABEL: NEW
theorem op114_n05a_chart_row_four (s u : Nat) (hs : 4 ≤ s)
    (hu : u % 243 ∈ [4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146, 161, 172, 176, 187, 202, 217, 232]) :
    gstDigit (gstNavigationConstant s u) 4 = 2 ∧ gstCarry (gstNavigationConstant s u) 4 = 3 :=
  (op114_n05a_chart_row_four_iff s u hs).2 hu

/-- THE FULL ROBUST TABLE OF THE FIRST BLOCK (worlds `s ≥ 4`, rows 0..4): the Navigation Constant `Q s u` has a GST+
cell in some row `r ≤ 4` exactly when `u` is in the row-two classes modulo 27, or the row-three classes modulo 81,
or the row-four classes modulo 243.  LABEL: NEW (the two-sided tables of rows 0..4 combined). -/
-- LABEL: NEW
theorem op114_n05a_chart_table (s u : Nat) (hs : 4 ≤ s) :
    (∃ r, r ≤ 4 ∧ gstDigit (gstNavigationConstant s u) r = 2 ∧ gstCarry (gstNavigationConstant s u) r = 3) ↔
      ((u % 27 = 5 ∨ u % 27 = 10) ∨ u % 81 ∈ [5, 10, 15, 20, 25, 30] ∨
        u % 243 ∈ [4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146, 161, 172, 176, 187, 202, 217, 232]) := by
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · have hr1 : r = 0 ∨ r = 1 := by omega
      rcases hr1 with rfl | rfl
      · exact absurd ⟨h1, h2⟩ (op114_n05a_chart_rows_zero_one s u).1
      · exact absurd ⟨h1, h2⟩ (op114_n05a_chart_rows_zero_one s u).2
    · rcases Nat.lt_or_ge r 3 with hr3 | hr3
      · have hr2' : r = 2 := by omega
        subst hr2'
        exact Or.inl ((op114_n05a_chart_row_two_iff s u (by omega : 2 ≤ s)).1 ⟨h1, h2⟩)
      · rcases Nat.lt_or_ge r 4 with hr4 | hr4
        · have hr3' : r = 3 := by omega
          subst hr3'
          exact Or.inr (Or.inl ((op114_n05a_chart_row_three_iff s u (by omega : 3 ≤ s)).1 ⟨h1, h2⟩))
        · have hr4' : r = 4 := by omega
          subst hr4'
          exact Or.inr (Or.inr ((op114_n05a_chart_row_four_iff s u (by omega : 4 ≤ s)).1 ⟨h1, h2⟩))
  · intro h
    rcases h with (h | h) | (h | h)
    · exact ⟨2, by decide, (op114_n05a_chart_row_two_iff s u (by omega : 2 ≤ s)).2 (Or.inl h)⟩
    · exact ⟨2, by decide, (op114_n05a_chart_row_two_iff s u (by omega : 2 ≤ s)).2 (Or.inr h)⟩
    · exact ⟨3, by decide, (op114_n05a_chart_row_three_iff s u (by omega : 3 ≤ s)).2 h⟩
    · exact ⟨4, by decide, (op114_n05a_chart_row_four_iff s u (by omega : 4 ≤ s)).2 h⟩

/-- The union of the robust classes of the rows 0..4 is the list of 44 classes modulo 243 (kernel-decided).
LABEL: NEW (kernel table of the union). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_chart_table_classes : ∀ v < 243,
    ((v % 27 = 5 ∨ v % 27 = 10) ∨ v % 81 ∈ [5, 10, 15, 20, 25, 30] ∨
      v % 243 ∈ [4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146, 161, 172, 176, 187, 202, 217, 232]) ↔
      v ∈ [4, 5, 10, 15, 19, 20, 25, 30, 32, 37, 45, 59, 60, 64, 75, 86, 90, 91, 96, 101, 106, 111, 113, 116, 118,
        131, 140, 145, 146, 161, 167, 172, 176, 177, 182, 187, 192, 194, 199, 202, 217, 221, 226, 232] :=
  op114_n05a_aux_table_243
    (fun v => ((v % 27 = 5 ∨ v % 27 = 10) ∨ v % 81 ∈ [5, 10, 15, 20, 25, 30] ∨
      v % 243 ∈ [4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146, 161, 172, 176, 187, 202, 217, 232]))
    [4, 5, 10, 15, 19, 20, 25, 30, 32, 37, 45, 59, 60, 64, 75, 86, 90, 91, 96, 101, 106, 111, 113, 116, 118,
      131, 140, 145, 146, 161, 167, 172, 176, 177, 182, 187, 192, 194, 199, 202, 217, 221, 226, 232]
    (by decide) (by decide) (by decide)

/-! ## §2 The weak charts: the robust exits at index 4 and the two-sided exit table -/

/-- In a weak chart (`c s < 3^k`) the affine product has the GST+ cell at an index `j ≤ s` exactly when the child has
it (N02C's reflection, two-sided on the GST+ cell).  LABEL: NEW (two-sided form of N02C `op114_n02c_reflection_cell`). -/
-- LABEL: NEW
theorem op114_n05a_weak_plus_iff (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hk : c s < 3 ^ k) :
    (gstDigit (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) j = 2 ∧
      gstCarry (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) j = 3) ↔
      (gstDigit (gstNavigationConstant (s + k) m) j = 2 ∧ gstCarry (gstNavigationConstant (s + k) m) j = 3) := by
  have hcell := op114_n02c_reflection_cell s k m j hs hj hk
  have hd : gstDigit (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) j =
      gstDigit (gstNavigationConstant (s + k) m) j := by
    rw [← op114_r6_parent_digit_eq s k m j]
    exact hcell.1
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hd.symm.trans h1, hcell.2.symm.trans h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hd.trans h1, hcell.2.trans h2⟩

/-- THE ROBUST EXIT TABLE OF THE WEAK CHARTS (worlds `s ≥ 4`, indices `0..4`): in a weak chart the affine product
has a GST+ cell at index `j ≤ 4` exactly for the child's classes: index 2 the classes 5, 10 modulo 27; index 3 the
classes 5, 10, 15, 20, 25, 30 modulo 81; index 4 the twenty classes modulo 243; no class at indices 0 and 1.
LABEL: NEW (the two-sided class tables through `op114_n05a_weak_plus_iff`). -/
-- LABEL: NEW
theorem op114_n05a_weak_table (s k m j : Nat) (hs : 4 ≤ s) (hk : c s < 3 ^ k) (hj : j ≤ 4) :
    (gstDigit (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) j = 2 ∧
      gstCarry (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) j = 3) ↔
      ((j = 2 ∧ (m % 27 = 5 ∨ m % 27 = 10)) ∨ (j = 3 ∧ m % 81 ∈ [5, 10, 15, 20, 25, 30]) ∨
        (j = 4 ∧ m % 243 ∈ [4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146, 161, 172, 176, 187, 202, 217, 232])) := by
  have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hj4 with rfl | rfl | rfl | rfl | rfl
  · rw [op114_n05a_weak_plus_iff s k m 0 (by omega : 1 ≤ s) (by omega : 0 ≤ s) hk]
    refine iff_of_false (fun h => absurd h (op114_n05a_aux_plus_rows_zero_one _).1) ?_
    rintro (⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩)
    exacts [absurd hj (by decide), absurd hj (by decide), absurd hj (by decide)]
  · rw [op114_n05a_weak_plus_iff s k m 1 (by omega : 1 ≤ s) (by omega : 1 ≤ s) hk]
    refine iff_of_false (fun h => absurd h (op114_n05a_aux_plus_rows_zero_one _).2) ?_
    rintro (⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩)
    exacts [absurd hj (by decide), absurd hj (by decide), absurd hj (by decide)]
  · rw [op114_n05a_weak_plus_iff s k m 2 (by omega : 1 ≤ s) (by omega : 2 ≤ s) hk,
      op114_n05a_chart_row_two_iff (s + k) m (by omega : 2 ≤ s + k)]
    constructor
    · intro h
      exact Or.inl ⟨rfl, h⟩
    · intro h
      rcases h with h | h
      · exact h.2
      · rcases h with ⟨hj, _⟩ | ⟨hj, _⟩
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
  · rw [op114_n05a_weak_plus_iff s k m 3 (by omega : 1 ≤ s) (by omega : 3 ≤ s) hk,
      op114_n05a_chart_row_three_iff (s + k) m (by omega : 3 ≤ s + k)]
    constructor
    · intro h
      exact Or.inr (Or.inl ⟨rfl, h⟩)
    · intro h
      rcases h with ⟨hj, _⟩ | h
      · exact absurd hj (by decide)
      · rcases h with h | ⟨hj, _⟩
        · exact h.2
        · exact absurd hj (by decide)
  · rw [op114_n05a_weak_plus_iff s k m 4 (by omega : 1 ≤ s) (by omega : 4 ≤ s) hk,
      op114_n05a_chart_row_four_iff (s + k) m (by omega : 4 ≤ s + k)]
    constructor
    · intro h
      exact Or.inr (Or.inr ⟨rfl, h⟩)
    · intro h
      rcases h with ⟨hj, _⟩ | h
      · exact absurd hj (by decide)
      · rcases h with ⟨hj, _⟩ | h
        · exact absurd hj (by decide)
        · exact h.2

/-- EXIT AT INDEX FOUR.  In every weak chart of a world `s ≥ 4` whose origin is in one of the twenty classes modulo
243, the Ω∞ parent orbit has its Happy Gate at index four with parent carry three (the child's GST+ cell at row four
reflects).  LABEL: NEW (N02C `op114_n02c_reflection_plus` × `op114_n05a_chart_row_four`; new index). -/
-- LABEL: NEW
theorem op114_n05a_exit_four (s k m : Nat) (hs : 4 ≤ s) (hk : c s < 3 ^ k)
    (hm : m % 243 ∈ [4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146, 161, 172, 176, 187, 202, 217, 232]) :
    GSTOmegaGatePolynomial (gstOmega s k m 4) = 0 ∧ (gstOmega s k m 4).parentCarry = 3 :=
  ⟨(op114_n02c_reflection_plus s k m 4 (by omega : 1 ≤ s) (by omega : 4 ≤ s) hk
    (op114_n05a_chart_row_four (s + k) m (by omega : 4 ≤ s + k) hm)).2.2,
    (op114_n02c_reflection_plus s k m 4 (by omega : 1 ≤ s) (by omega : 4 ≤ s) hk
      (op114_n05a_chart_row_four (s + k) m (by omega : 4 ≤ s + k) hm)).2.1⟩

/-- No weak chart of the twenty classes carries a complete-bad orbit.  LABEL: NEW (`op114_n05a_exit_four`). -/
-- LABEL: NEW
theorem op114_n05a_not_bad_trace_four (s k m : Nat) (hs : 4 ≤ s) (hk : c s < 3 ^ k)
    (hm : m % 243 ∈ [4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146, 161, 172, 176, 187, 202, 217, 232]) :
    ¬ GSTOmegaInfiniteBadTrace s k m :=
  fun hbad => hbad 4 (op114_n05a_exit_four s k m hs hk hm).1

/-- The parent world of a weak chart of the twenty classes has a Navigation witness (at position `k + 4`).
LABEL: NEW (`gst_omega_gate_zero_closes_parent` × `op114_n05a_exit_four`). -/
-- LABEL: NEW
theorem op114_n05a_parent_witness_four (s k m : Nat) (hs : 4 ≤ s) (hk : c s < 3 ^ k)
    (hm : m % 243 ∈ [4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146, 161, 172, 176, 187, 202, 217, 232]) :
    GSTNavigationWitness (gstNavigationConstant s (1 + 3 ^ k * m)) :=
  gst_omega_gate_zero_closes_parent s k m (by omega : 1 ≤ s) ⟨4, (op114_n05a_exit_four s k m hs hk hm).1⟩

/-- R2'S SEEDED REFLECTION IS PROVED for every weak chart of the twenty classes modulo 243 (world `s ≥ 4`): the child's
GST+ gate at row four is a seeded parent gate at index four for the chart's seed.
LABEL: NEW (instance of the remaining statement `op114_r2_seeded_reflection`, R2 §6). -/
-- LABEL: NEW
theorem op114_n05a_seeded_reflection_four (s k m : Nat) (hs : 4 ≤ s) (hk : c s < 3 ^ k)
    (hm : m % 243 ∈ [4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146, 161, 172, 176, 187, 202, 217, 232]) :
    op114_r2_seeded_reflection s k m := by
  have h := op114_n02c_reflection_plus s k m 4 (by omega : 1 ≤ s) (by omega : 4 ≤ s) hk
    (op114_n05a_chart_row_four (s + k) m (by omega : 4 ≤ s + k) hm)
  rw [op114_r6_parent_digit_eq s k m 4, op114_r6_parent_carry_eq s k m 4] at h
  exact fun _ => ⟨4, h.1, Or.inr h.2.1⟩

/-! ## §3 Every chart: the robust exit classes at the indices of the first block -/

/-- THE ROBUST CELL OF THE AFFINE PRODUCT IN EVERY CHART.  For every chart (weak or not) and every index `j ≤ s` the
affine product `X` has the GST+ cell at row `j` exactly when the odometer `c s / 3^k + m · c s` (the parent's first
block, R6) has it.  LABEL: NEW (R6 `op114_r6_first_block_residue` × N02C `op114_n02c_aux_residue_cell`). -/
-- LABEL: NEW
theorem op114_n05a_every_chart_plus_iff (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) :
    (gstDigit (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) j = 2 ∧
      gstCarry (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) j = 3) ↔
      (gstDigit (c s / 3 ^ k + m * c s) j = 2 ∧ gstCarry (c s / 3 ^ k + m * c s) j = 3) := by
  have h := op114_n02c_aux_residue_cell
    (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) (c s / 3 ^ k + m * c s) j
    (op114_r6_first_block_residue s k m j hs hj)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h.2.1.symm.trans h1, h.2.2.symm.trans h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h.2.1.trans h1, h.2.2.trans h2⟩

/-- THE TRANSLATED ROBUST EXIT (every chart).  In every chart, for every index `r ≤ s`: if the odometer
`c s / 3^k + m · c s` is congruent modulo `3^(r+1)` to a number `v` with the GST+ cell at row `r`, the parent orbit has
its Happy Gate at index `r` with parent carry three.  The robust exit classes of a chart at index `r ≤ s` are the
GST+ residues `PLUS_r` translated by the seed tail `c s / 3^k`; in a weak chart the tail is zero and the classes are
the child's (N02C).  LABEL: NEW (R6 × N02C `op114_n02c_parent_gate_of_plus_cell`; the two-sided cell law above). -/
-- LABEL: NEW
theorem op114_n05a_translate (s k m r v : Nat) (hs : 1 ≤ s) (hr : r ≤ s)
    (hv : gstDigit v r = 2 ∧ gstCarry v r = 3)
    (hm : (c s / 3 ^ k + m * c s) % 3 ^ (r + 1) = v) :
    (gstOmega s k m r).parentDigit = 2 ∧ (gstOmega s k m r).parentCarry = 3 ∧
      GSTOmegaGatePolynomial (gstOmega s k m r) = 0 := by
  have hy : gstDigit (c s / 3 ^ k + m * c s) r = 2 ∧ gstCarry (c s / 3 ^ k + m * c s) r = 3 := by
    apply (op114_n05a_aux_plus_residue (c s / 3 ^ k + m * c s) r).2
    rw [hm]
    exact hv
  have hx := (op114_n05a_every_chart_plus_iff s k m r hs hr).2 hy
  obtain ⟨h1, h2, h3⟩ := op114_n02c_parent_gate_of_plus_cell s k m r hx.1 hx.2
  exact ⟨h1, h2, h3⟩

/-- The class-table bridge of the world two: the GST+ cell of the affine product at index two (a chart `(2, k)`,
every cut) is decided by the class `m` modulo 27 through the table of the numbers `c 2 / 3^k + v · c 2`.
LABEL: NEW (auxiliary: `op114_n05a_every_chart_plus_iff` × the residue law). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05a_two_table (k : Nat) (L : List Nat)
    (h : ∀ v < 3 ^ (2 + 1),
      (gstDigit (c 2 / 3 ^ k + v * c 2) 2 = 2 ∧ gstCarry (c 2 / 3 ^ k + v * c 2) 2 = 3) ↔ v ∈ L)
    (m : Nat) :
    (gstDigit (c 2 / 3 ^ k + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + k) m) 2 = 2 ∧
      gstCarry (c 2 / 3 ^ k + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + k) m) 2 = 3) ↔ m % 27 ∈ L := by
  rw [op114_n05a_every_chart_plus_iff 2 k m 2 (by decide : 1 ≤ 2) (by decide : 2 ≤ 2),
    op114_n05a_aux_plus_residue (c 2 / 3 ^ k + m * c 2) 2,
    op114_n05a_aux_mod_class (c 2 / 3 ^ k) m (c 2) (3 ^ (2 + 1)),
    ← op114_n05a_aux_plus_residue (c 2 / 3 ^ k + m % 3 ^ (2 + 1) * c 2) 2]
  have htab := h (m % 3 ^ (2 + 1)) (Nat.mod_lt m (Nat.pow_pos (by decide : 0 < 3)))
  rw [show (3 : Nat) ^ (2 + 1) = 27 from by decide] at htab
  exact htab

/-- The robust exit classes at index two of the non-weak chart (2, 1): the classes 12 and 17 modulo 27 (the child's
classes 5 and 10 translated by the seed tail `c 2 / 3 = 3236`).  LABEL: NEW (kernel table). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_two_k1 (m : Nat) :
    (gstDigit (c 2 / 3 ^ 1 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 1) m) 2 = 2 ∧
      gstCarry (c 2 / 3 ^ 1 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 1) m) 2 = 3) ↔ m % 27 ∈ [12, 17] :=
  op114_n05a_two_table 1 [12, 17] (by decide) m

/-- The robust exit classes at index two of the non-weak chart (2, 2): the classes 0 and 22 modulo 27.
LABEL: NEW (kernel table). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_two_k2 (m : Nat) :
    (gstDigit (c 2 / 3 ^ 2 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 2) m) 2 = 2 ∧
      gstCarry (c 2 / 3 ^ 2 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 2) m) 2 = 3) ↔ m % 27 ∈ [0, 22] :=
  op114_n05a_two_table 2 [0, 22] (by decide) m

/-- The robust exit classes at index two of the non-weak chart (2, 3): the classes 18 and 23 modulo 27.
LABEL: NEW (kernel table). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_two_k3 (m : Nat) :
    (gstDigit (c 2 / 3 ^ 3 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 3) m) 2 = 2 ∧
      gstCarry (c 2 / 3 ^ 3 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 3) m) 2 = 3) ↔ m % 27 ∈ [18, 23] :=
  op114_n05a_two_table 3 [18, 23] (by decide) m

/-- The robust exit classes at index two of the non-weak chart (2, 4): the classes 6 and 11 modulo 27.
LABEL: NEW (kernel table). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_two_k4 (m : Nat) :
    (gstDigit (c 2 / 3 ^ 4 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 4) m) 2 = 2 ∧
      gstCarry (c 2 / 3 ^ 4 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 4) m) 2 = 3) ↔ m % 27 ∈ [6, 11] :=
  op114_n05a_two_table 4 [6, 11] (by decide) m

/-- The robust exit classes at index two of the non-weak chart (2, 5): the classes 11 and 16 modulo 27.
LABEL: NEW (kernel table). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_two_k5 (m : Nat) :
    (gstDigit (c 2 / 3 ^ 5 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 5) m) 2 = 2 ∧
      gstCarry (c 2 / 3 ^ 5 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 5) m) 2 = 3) ↔ m % 27 ∈ [11, 16] :=
  op114_n05a_two_table 5 [11, 16] (by decide) m

/-- The robust exit classes at index two of the non-weak chart (2, 6): the classes 16 and 21 modulo 27.
LABEL: NEW (kernel table). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_two_k6 (m : Nat) :
    (gstDigit (c 2 / 3 ^ 6 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 6) m) 2 = 2 ∧
      gstCarry (c 2 / 3 ^ 6 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 6) m) 2 = 3) ↔ m % 27 ∈ [16, 21] :=
  op114_n05a_two_table 6 [16, 21] (by decide) m

/-- The robust exit classes at index two of the non-weak chart (2, 7): the classes 3 and 25 modulo 27.
LABEL: NEW (kernel table). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_two_k7 (m : Nat) :
    (gstDigit (c 2 / 3 ^ 7 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 7) m) 2 = 2 ∧
      gstCarry (c 2 / 3 ^ 7 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 7) m) 2 = 3) ↔ m % 27 ∈ [3, 25] :=
  op114_n05a_two_table 7 [3, 25] (by decide) m

/-- The robust exit classes at index two of the non-weak chart (2, 8): the classes 10 and 15 modulo 27 (the last
non-weak cut of the world two: the weak cuts `k ≥ 9` have the child's classes 5 and 10, N02C).
LABEL: NEW (kernel table). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_two_k8 (m : Nat) :
    (gstDigit (c 2 / 3 ^ 8 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 8) m) 2 = 2 ∧
      gstCarry (c 2 / 3 ^ 8 + 4 ^ (3 ^ 2) * gstNavigationConstant (2 + 8) m) 2 = 3) ↔ m % 27 ∈ [10, 15] :=
  op114_n05a_two_table 8 [10, 15] (by decide) m

/-! ## §4 The echo block of the uniform charts: robust exits beyond the parent's scale -/

/-- THE ECHO-BLOCK CELL LAW.  On a uniform chart (`4 c s < 3^k`) the Ω∞ parent cell at every index `j < s+k+1` is the
plain cell of `m · c j · (1 + 3^(s+1) c s)` at row j: the linear odometer of the ROW'S OWN scale `c j`, twisted by
the chart's multiplier `1 + 3^(s+1) c s = 4^(3^s)`.  The cell depends on `(s, j)` only, not on the cut `k`.
LABEL: NEW (N03D `op114_n03d_orbit_cell` × `op114_n03d_aux_c_stable`). -/
-- LABEL: NEW
theorem op114_n05a_echo_cell (s k m j : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hj : j < s + k + 1) :
    (gstOmega s k m j).parentDigit = gstDigit (m * c j * (1 + 3 ^ (s + 1) * c s)) j ∧
      (gstOmega s k m j).parentCarry = gstCarry (m * c j * (1 + 3 ^ (s + 1) * c s)) j := by
  have h := op114_n03d_orbit_cell s k m j hs hk hj
  have hstab : c (s + k) % 3 ^ (j + 1) = c j % 3 ^ (j + 1) :=
    op114_n03d_aux_c_stable j (s + k) (by omega : j ≤ s + k)
  have hcongr : (m * op114_n03d_V s k) % 3 ^ (j + 1) = (m * (c j * (1 + 3 ^ (s + 1) * c s))) % 3 ^ (j + 1) := by
    unfold op114_n03d_V
    exact op114_n03d_aux_mul_congr_l _ _ _ _ (op114_n03d_aux_mul_congr_r _ _ _ _ hstab)
  obtain ⟨hd, hc⟩ := op114_n03d_aux_cell_congr (m * op114_n03d_V s k) (m * (c j * (1 + 3 ^ (s + 1) * c s))) j hcongr
  rw [Nat.mul_assoc]
  exact ⟨h.1.trans hd, h.2.trans hc⟩

/-- THE ECHO-BLOCK ROBUST EXIT.  On a uniform chart a GST+ cell of `m · c j · (1 + 3^(s+1) c s)` at row `j < s+k+1`
is a Happy Gate of the parent orbit at index `j` with parent carry three.
LABEL: NEW (`op114_n05a_echo_cell` × L6943). -/
-- LABEL: NEW
theorem op114_n05a_echo_exit (s k m j : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hj : j < s + k + 1)
    (h : gstDigit (m * c j * (1 + 3 ^ (s + 1) * c s)) j = 2 ∧ gstCarry (m * c j * (1 + 3 ^ (s + 1) * c s)) j = 3) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ∧ (gstOmega s k m j).parentCarry = 3 := by
  obtain ⟨hd, hc⟩ := op114_n05a_echo_cell s k m j hs hk hj
  exact ⟨(gst_omega_gate_polynomial_zero_iff _).2 ⟨hd.trans h.1, Or.inr (hc.trans h.2)⟩, hc.trans h.2⟩

/-- The echo-block exit closes the chart: no complete-bad orbit and a Navigation witness for the parent world.
LABEL: NEW (`gst_omega_gate_zero_closes_parent` × `op114_n05a_echo_exit`). -/
-- LABEL: NEW
theorem op114_n05a_echo_closes (s k m j : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hj : j < s + k + 1)
    (h : gstDigit (m * c j * (1 + 3 ^ (s + 1) * c s)) j = 2 ∧ gstCarry (m * c j * (1 + 3 ^ (s + 1) * c s)) j = 3) :
    ¬ GSTOmegaInfiniteBadTrace s k m ∧ GSTNavigationWitness (gstNavigationConstant s (1 + 3 ^ k * m)) := by
  obtain ⟨h0, -⟩ := op114_n05a_echo_exit s k m j hs hk hj h
  exact ⟨fun hbad => hbad j h0, gst_omega_gate_zero_closes_parent s k m hs ⟨j, h0⟩⟩

/-- R2'S SEEDED REFLECTION at an echo index: on a uniform chart a GST+ cell of `m · c j · (1 + 3^(s+1) c s)` at row
`j < s+k+1` is a seeded parent gate at index `j`.  LABEL: NEW (instance of `op114_r2_seeded_reflection`). -/
-- LABEL: NEW
theorem op114_n05a_echo_seeded_reflection (s k m j : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k)
    (hj : j < s + k + 1)
    (h : gstDigit (m * c j * (1 + 3 ^ (s + 1) * c s)) j = 2 ∧ gstCarry (m * c j * (1 + 3 ^ (s + 1) * c s)) j = 3) :
    op114_r2_seeded_reflection s k m := by
  have hcell := op114_n05a_echo_cell s k m j hs hk hj
  rw [op114_r6_parent_digit_eq s k m j, op114_r6_parent_carry_eq s k m j] at hcell
  exact fun _ => ⟨j, hcell.1.trans h.1, Or.inr (hcell.2.trans h.2)⟩

/-- The GST+ classes of the echo odometer of the world one at row two: `m · c 2 · 64` has the GST+ cell at row two
exactly for `m ≡ 1, 14 (mod 27)` (`c 2 · 64 ≡ 25 (mod 27)`).  LABEL: NEW (kernel table). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_cell_one_two (m : Nat) :
    (gstDigit (m * c 2 * (1 + 3 ^ (1 + 1) * c 1)) 2 = 2 ∧ gstCarry (m * c 2 * (1 + 3 ^ (1 + 1) * c 1)) 2 = 3) ↔
      m % 27 ∈ [1, 14] := by
  have h := op114_n05a_aux_mul_table (c 2 * (1 + 3 ^ (1 + 1) * c 1)) 25 2 27 [1, 14] (by decide) (by decide)
    (by decide) m
  rw [← Nat.mul_assoc] at h
  exact h

/-- THE ECHO TABLE OF THE WORLD ONE, INDEX TWO.  On every uniform chart `(1, k)` (`k ≥ 4`) the parent orbit has its
GST+ cell at index two exactly for the classes 1 and 14 modulo 27 — NOT the child's classes (5 and 10 modulo 27,
which reflect only at indices `≤ s`).  N8's origin-one chart `(1, k, 1)` is the class 1.
LABEL: NEW (`op114_n05a_echo_cell` × `op114_n05a_cell_one_two`). -/
-- LABEL: NEW
theorem op114_n05a_echo_one_two (k m : Nat) (hk : 4 * c 1 < 3 ^ k) :
    (gstOmega 1 k m 2).parentDigit = 2 ∧ (gstOmega 1 k m 2).parentCarry = 3 ↔ m % 27 ∈ [1, 14] := by
  have hk4 : 4 ≤ k := op114_n05a_aux_k_one k hk
  obtain ⟨hd, hc⟩ := op114_n05a_echo_cell 1 k m 2 (by decide : 1 ≤ 1) hk (by omega : 2 < 1 + k + 1)
  rw [hd, hc, op114_n05a_cell_one_two m]

/-- The GST+ classes of the echo odometer of the world one at row three (`c 3 · 64 ≡ 52 (mod 81)`): the classes
3, 14, 28, 42, 56, 70 modulo 81.  LABEL: NEW (kernel table). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_cell_one_three (m : Nat) :
    (gstDigit (m * c 3 * (1 + 3 ^ (1 + 1) * c 1)) 3 = 2 ∧ gstCarry (m * c 3 * (1 + 3 ^ (1 + 1) * c 1)) 3 = 3) ↔
      m % 81 ∈ [3, 14, 28, 42, 56, 70] := by
  have h := op114_n05a_aux_mul_table (c 3 * (1 + 3 ^ (1 + 1) * c 1)) 52 3 81 [3, 14, 28, 42, 56, 70] (by decide)
    (by decide) (by decide) m
  rw [← Nat.mul_assoc] at h
  exact h

/-- THE ECHO TABLE OF THE WORLD ONE, INDEX THREE: on every uniform chart `(1, k)` the parent orbit has its GST+ cell
at index three exactly for the classes 3, 14, 28, 42, 56, 70 modulo 81.  LABEL: NEW (instance). -/
-- LABEL: NEW
theorem op114_n05a_echo_one_three (k m : Nat) (hk : 4 * c 1 < 3 ^ k) :
    (gstOmega 1 k m 3).parentDigit = 2 ∧ (gstOmega 1 k m 3).parentCarry = 3 ↔ m % 81 ∈ [3, 14, 28, 42, 56, 70] := by
  have hk4 : 4 ≤ k := op114_n05a_aux_k_one k hk
  obtain ⟨hd, hc⟩ := op114_n05a_echo_cell 1 k m 3 (by decide : 1 ≤ 1) hk (by omega : 3 < 1 + k + 1)
  rw [hd, hc, op114_n05a_cell_one_three m]

/-- The GST+ classes of the echo odometer of the world one at row four (`c 4 · 64 ≡ 214 (mod 243)`): the twenty
classes 9, 17, 34, 42, 59, 76, 84, 101, 109, 118, 126, 143, 151, 168, 176, 185, 193, 210, 218, 235 modulo 243.
LABEL: NEW (kernel table; `c 4` enters through `c_mod243_stable`). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_cell_one_four (m : Nat) :
    (gstDigit (m * c 4 * (1 + 3 ^ (1 + 1) * c 1)) 4 = 2 ∧ gstCarry (m * c 4 * (1 + 3 ^ (1 + 1) * c 1)) 4 = 3) ↔
      m % 243 ∈ [9, 17, 34, 42, 59, 76, 84, 101, 109, 118, 126, 143, 151, 168, 176, 185, 193, 210, 218, 235] := by
  have hc : c 4 % 243 = 178 := c_mod243_stable 4 (by decide)
  have hB : (1 : Nat) + 3 ^ (1 + 1) * c 1 = 64 := by decide
  have hw : c 4 * (1 + 3 ^ (1 + 1) * c 1) % 243 = 214 % 243 := by
    rw [hB, Nat.mul_mod, hc]
  have htab : ∀ v < 243, (gstDigit (v * 214) 4 = 2 ∧ gstCarry (v * 214) 4 = 3) ↔
      v ∈ [9, 17, 34, 42, 59, 76, 84, 101, 109, 118, 126, 143, 151, 168, 176, 185, 193, 210, 218, 235] :=
    op114_n05a_aux_table_243 (fun v => gstDigit (v * 214) 4 = 2 ∧ gstCarry (v * 214) 4 = 3)
      [9, 17, 34, 42, 59, 76, 84, 101, 109, 118, 126, 143, 151, 168, 176, 185, 193, 210, 218, 235]
      (by decide) (by decide) (by decide)
  have h := op114_n05a_aux_mul_table (c 4 * (1 + 3 ^ (1 + 1) * c 1)) 214 4 243
    [9, 17, 34, 42, 59, 76, 84, 101, 109, 118, 126, 143, 151, 168, 176, 185, 193, 210, 218, 235]
    (by decide) hw htab m
  rw [← Nat.mul_assoc] at h
  exact h

/-- THE ECHO TABLE OF THE WORLD ONE, INDEX FOUR: on every uniform chart `(1, k)` the parent orbit has its GST+ cell
at index four exactly for the twenty classes 9, 17, …, 235 modulo 243.  LABEL: NEW (instance). -/
-- LABEL: NEW
theorem op114_n05a_echo_one_four (k m : Nat) (hk : 4 * c 1 < 3 ^ k) :
    (gstOmega 1 k m 4).parentDigit = 2 ∧ (gstOmega 1 k m 4).parentCarry = 3 ↔
      m % 243 ∈ [9, 17, 34, 42, 59, 76, 84, 101, 109, 118, 126, 143, 151, 168, 176, 185, 193, 210, 218, 235] := by
  have hk4 : 4 ≤ k := op114_n05a_aux_k_one k hk
  obtain ⟨hd, hc⟩ := op114_n05a_echo_cell 1 k m 4 (by decide : 1 ≤ 1) hk (by omega : 4 < 1 + k + 1)
  rw [hd, hc, op114_n05a_cell_one_four m]

/-- The GST+ classes of the echo odometer of the world two at row three (`c 3 · (1 + 27 c 2) ≡ 43 (mod 81)`): the
classes 15, 30, 32, 47, 64, 79 modulo 81.  LABEL: NEW (kernel table). -/
-- LABEL: NEW (kernel table)
theorem op114_n05a_cell_two_three (m : Nat) :
    (gstDigit (m * c 3 * (1 + 3 ^ (2 + 1) * c 2)) 3 = 2 ∧ gstCarry (m * c 3 * (1 + 3 ^ (2 + 1) * c 2)) 3 = 3) ↔
      m % 81 ∈ [15, 30, 32, 47, 64, 79] := by
  have h := op114_n05a_aux_mul_table (c 3 * (1 + 3 ^ (2 + 1) * c 2)) 43 3 81 [15, 30, 32, 47, 64, 79] (by decide)
    (by decide) (by decide) m
  rw [← Nat.mul_assoc] at h
  exact h

/-- THE ECHO TABLE OF THE WORLD TWO, INDEX THREE: on every uniform chart `(2, k)` (`k ≥ 10`) the parent orbit has its
GST+ cell at index three exactly for the classes 15, 30, 32, 47, 64, 79 modulo 81 (the child's classes 5, 10, …
reflect at the indices `≤ 2` only).  LABEL: NEW (instance). -/
-- LABEL: NEW
theorem op114_n05a_echo_two_three (k m : Nat) (hk : 4 * c 2 < 3 ^ k) :
    (gstOmega 2 k m 3).parentDigit = 2 ∧ (gstOmega 2 k m 3).parentCarry = 3 ↔ m % 81 ∈ [15, 30, 32, 47, 64, 79] := by
  have hk1 : 1 ≤ k := op114_n05a_aux_k_two k hk
  obtain ⟨hd, hc⟩ := op114_n05a_echo_cell 2 k m 3 (by decide : 1 ≤ 2) hk (by omega : 3 < 2 + k + 1)
  rw [hd, hc, op114_n05a_cell_two_three m]

/-- THE ECHO CLASSES OF THE WORLD ONE CLOSE THE PARENT.  On every uniform chart `(1, k)` (`k ≥ 4`) the origins of
the classes 1 and 14 modulo 27 (the echo block, index two) have no complete-bad orbit, a Navigation witness for the
parent world, and R2's seeded reflection.  LABEL: NEW (`op114_n05a_echo_closes` × `op114_n05a_echo_seeded_reflection`). -/
-- LABEL: NEW
theorem op114_n05a_echo_one_two_closes (k m : Nat) (hk : 4 * c 1 < 3 ^ k) (hm : m % 27 ∈ [1, 14]) :
    ¬ GSTOmegaInfiniteBadTrace 1 k m ∧ GSTNavigationWitness (gstNavigationConstant 1 (1 + 3 ^ k * m)) ∧
      op114_r2_seeded_reflection 1 k m := by
  have hk4 : 4 ≤ k := op114_n05a_aux_k_one k hk
  have h := (op114_n05a_cell_one_two m).2 hm
  obtain ⟨h1, h2⟩ := op114_n05a_echo_closes 1 k m 2 (by decide : 1 ≤ 1) hk (by omega : 2 < 1 + k + 1) h
  exact ⟨h1, h2, op114_n05a_echo_seeded_reflection 1 k m 2 (by decide : 1 ≤ 1) hk (by omega : 2 < 1 + k + 1) h⟩

/-! ## §5 The robust survivor classes of the uniform charts -/

/-- ROBUST-FREE below row `J`: no GST+ cell (digit two, carry three) in the rows `0 .. J-1`. -/
-- LABEL: NEW (definition)
def op114_n05a_robustFree (x J : Nat) : Prop := ∀ j < J, ¬ (gstDigit x j = 2 ∧ gstCarry x j = 3)

/-- The boolean flag of robust-freeness (for the kernel-decided counts). -/
-- LABEL: NEW (definition)
def op114_n05a_robustFreeB (x J : Nat) : Bool :=
  (List.range J).all (fun j => decide (¬ (gstDigit x j = 2 ∧ gstCarry x j = 3)))

/-- The flag decides the property.  LABEL: NEW (`List.all_eq_true`). -/
-- LABEL: NEW
theorem op114_n05a_robustFreeB_iff (x J : Nat) : op114_n05a_robustFreeB x J = true ↔ op114_n05a_robustFree x J := by
  unfold op114_n05a_robustFreeB
  constructor
  · intro h
    have hall := (List.all_eq_true).1 h
    intro j hj
    exact of_decide_eq_true (hall j (List.mem_range.mpr hj))
  · intro h
    rw [List.all_eq_true]
    intro j hj
    exact decide_eq_true (h j (List.mem_range.mp hj))

/-- Robust-freeness below row `J` reads the residue modulo `3^J`.  LABEL: NEW (R2 residue lemmas). -/
-- LABEL: NEW
theorem op114_n05a_robustFree_mod (x J : Nat) : op114_n05a_robustFree x J ↔ op114_n05a_robustFree (x % 3 ^ J) J := by
  unfold op114_n05a_robustFree
  constructor
  · intro h j hj hcell
    rw [op114_r2_digit_residue x J j hj, op114_r2_carry_residue x J j (by omega : j ≤ J)] at hcell
    exact h j hj hcell
  · intro h j hj hcell
    rw [← op114_r2_digit_residue x J j hj, ← op114_r2_carry_residue x J j (by omega : j ≤ J)] at hcell
    exact h j hj hcell

/-- THE ROBUST TREE OF THE UNIFORM CHARTS.  On a uniform chart the orbit of `m` has no GST+ parent cell at the
indices `< J` (`J ≤ s+k+1`) exactly when the unit multiple `m V` is robust-free below row `J`.
LABEL: NEW (N03D `op114_n03d_orbit_cell` on the GST+ cells). -/
-- LABEL: NEW
theorem op114_n05a_uniform_robust_tree (s k m J : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hJ : J ≤ s + k + 1) :
    (∀ j < J, ¬ ((gstOmega s k m j).parentDigit = 2 ∧ (gstOmega s k m j).parentCarry = 3)) ↔
      op114_n05a_robustFree (m * op114_n03d_V s k) J := by
  constructor
  · intro h j hj hcell
    obtain ⟨hd, hc⟩ := op114_n03d_orbit_cell s k m j hs hk (by omega : j < s + k + 1)
    exact h j hj ⟨hd.trans hcell.1, hc.trans hcell.2⟩
  · intro h j hj hcell
    obtain ⟨hd, hc⟩ := op114_n03d_orbit_cell s k m j hs hk (by omega : j < s + k + 1)
    exact h j hj ⟨hd.symm.trans hcell.1, hc.symm.trans hcell.2⟩

/-- Kernel count: 25 of the 27 residues below 27 are robust-free below row three.
LABEL: NEW (decided by the kernel). -/
-- LABEL: NEW (kernel count)
theorem op114_n05a_robust_card_three :
    ((Finset.range (3 ^ 3)).filter (fun r => op114_n05a_robustFreeB r 3 = true)).card = 25 := by
  decide

/-- Kernel count: 71 of the 81 residues below 81 are robust-free below row four.
LABEL: NEW (decided by the kernel). -/
-- LABEL: NEW (kernel count)
theorem op114_n05a_robust_card_four :
    ((Finset.range (3 ^ 4)).filter (fun r => op114_n05a_robustFreeB r 4 = true)).card = 71 := by
  decide

/-- THE COUNT SPLIT: the count of a flag over the `a + b` classes below `a + b` is the count over the lower `a`
classes plus the count of the shifted flag over the upper `b` classes.  LABEL: NEW (auxiliary: `Finset.ext` ×
`Finset.card_union_of_disjoint` × `Finset.card_image_of_injOn`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n05a_aux_card_split (f : Nat → Bool) (a b : Nat) :
    ((Finset.range (a + b)).filter (fun r => f r = true)).card =
      ((Finset.range a).filter (fun r => f r = true)).card +
        ((Finset.range b).filter (fun r => f (a + r) = true)).card := by
  have hEq : (Finset.range (a + b)).filter (fun r => f r = true) =
      (Finset.range a).filter (fun r => f r = true) ∪
        ((Finset.range b).filter (fun r => f (a + r) = true)).image (fun r => a + r) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hx : x < a
      · exact Or.inl ⟨hx, h2⟩
      · refine Or.inr ⟨x - a, ⟨?_, ?_⟩, ?_⟩
        · omega
        · rw [show a + (x - a) = x from by omega]
          exact h2
        · omega
    · rintro (⟨h1, h2⟩ | ⟨r, ⟨hr, hP⟩, rfl⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, hP⟩
  rw [hEq, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injOn]
    intro p _ q _ hpq
    exact Nat.add_left_cancel hpq
  · rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_image] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    omega

/-- Kernel count in three chunks (71 + 71 + 57): 199 of the 243 residues below 243 are robust-free below row five.
LABEL: NEW (decided by the kernel, three tables of 81). -/
-- LABEL: NEW (kernel count)
theorem op114_n05a_robust_card_five :
    ((Finset.range (3 ^ 5)).filter (fun r => op114_n05a_robustFreeB r 5 = true)).card = 199 := by
  rw [show (3 : Nat) ^ 5 = 81 + 81 + 81 from by decide, op114_n05a_aux_card_split _ (81 + 81) 81,
    op114_n05a_aux_card_split _ 81 81]
  have h1 : ((Finset.range 81).filter (fun r => op114_n05a_robustFreeB r 5 = true)).card = 71 := by decide
  have h2 : ((Finset.range 81).filter (fun r => op114_n05a_robustFreeB (81 + r) 5 = true)).card = 71 := by
    decide
  have h3 : ((Finset.range 81).filter (fun r => op114_n05a_robustFreeB (81 + 81 + r) 5 = true)).card = 57 := by
    decide
  omega

/-- THE ROBUST COUNT OF EVERY UNIFORM CHART.  On a uniform chart the number of origins `m < 3^J` whose orbit is
GST+-free below `J ≤ s+k+1` equals the number of residues below `3^J` that are robust-free below row `J`: the unit
`V` (`V ≡ 1 (mod 3)`) permutes the classes modulo `3^J` and carries the orbit tree onto the robust tree.
LABEL: NEW (`op114_n05a_uniform_robust_tree` ideas × `Nat.ModEq.cancel_left_of_coprime` ×
`Finset.card_image_of_injOn`; N03D `op114_n03d_tree_sizes` counts the gate-free trees). -/
-- LABEL: NEW
theorem op114_n05a_uniform_robust_card (s k J : Nat) (hs : 1 ≤ s) (_hk : 4 * c s < 3 ^ k) (_hJ : J ≤ s + k + 1) :
    ((Finset.range (3 ^ J)).filter (fun m => op114_n05a_robustFreeB (m * op114_n03d_V s k) J = true)).card =
      ((Finset.range (3 ^ J)).filter (fun r => op114_n05a_robustFreeB r J = true)).card := by
  have hpos : 0 < 3 ^ J := Nat.pow_pos (by decide : 0 < 3)
  -- the unit V is one modulo three
  have hc3 : c (s + k) % 3 = 1 := c_mod3 (s + k) (by omega : 1 ≤ s + k)
  have hpow : 3 ^ (s + 1) * c s = 3 * (3 ^ s * c s) := by
    rw [Nat.pow_succ]
    ring
  have hW : (1 + 3 ^ (s + 1) * c s) % 3 = 1 := by
    rw [hpow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : 1 < 3)]
  have hV : op114_n03d_V s k % 3 = 1 := by
    unfold op114_n03d_V
    rw [Nat.mul_mod, hc3, hW, Nat.one_mul, Nat.mod_eq_of_lt (by decide : 1 < 3)]
  have hcop : Nat.Coprime (3 ^ J) (op114_n03d_V s k) :=
    (op114_n05a_aux_coprime (op114_n03d_V s k) hV).pow_right J |>.symm
  -- the multiplier is injective on the classes modulo 3^J
  have hcancel : ∀ x y : Nat, x < 3 ^ J → y < 3 ^ J →
      (x * op114_n03d_V s k) % 3 ^ J = (y * op114_n03d_V s k) % 3 ^ J → x = y := by
    intro x y hx hy hxy
    have hmul : op114_n03d_V s k * x % 3 ^ J = op114_n03d_V s k * y % 3 ^ J := by
      rw [Nat.mul_comm (op114_n03d_V s k) x, Nat.mul_comm (op114_n03d_V s k) y]
      exact hxy
    have hc : x % 3 ^ J = y % 3 ^ J := Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one hmul
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hc
    exact hc
  -- robust-freeness of m V below J reads the residue (m V) % 3^J
  have hmem : ∀ m : Nat, m < 3 ^ J →
      (op114_n05a_robustFreeB (m * op114_n03d_V s k) J = true ↔
        op114_n05a_robustFreeB ((m * op114_n03d_V s k) % 3 ^ J) J = true) := by
    intro m hm
    rw [op114_n05a_robustFreeB_iff, op114_n05a_robustFreeB_iff]
    exact op114_n05a_robustFree_mod (m * op114_n03d_V s k) J
  have hinj : Set.InjOn (fun m => (m * op114_n03d_V s k) % 3 ^ J) (Finset.range (3 ^ J)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    exact hcancel x y hx hy hxy
  have himg : ((Finset.range (3 ^ J)).image (fun m => (m * op114_n03d_V s k) % 3 ^ J)) =
      Finset.range (3 ^ J) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨m, _, rfl⟩ := hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ hpos)
    · exact le_of_eq (Finset.card_image_of_injOn hinj).symm
  have hOD : (((Finset.range (3 ^ J)).filter (fun m => op114_n05a_robustFreeB (m * op114_n03d_V s k) J = true)).image
        (fun m => (m * op114_n03d_V s k) % 3 ^ J)) =
      (Finset.range (3 ^ J)).filter (fun r => op114_n05a_robustFreeB r J = true) := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx ⊢
      obtain ⟨m, hm, rfl⟩ := hx
      exact ⟨Nat.mod_lt _ hpos, (hmem m hm.1).1 hm.2⟩
    · intro hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      have hx' : x ∈ (Finset.range (3 ^ J)).image (fun m => (m * op114_n03d_V s k) % 3 ^ J) := by
        rw [himg]
        exact Finset.mem_range.mpr hx.1
      simp only [Finset.mem_image] at hx'
      obtain ⟨m, hm, hfm⟩ := hx'
      have hm' : m < 3 ^ J := Finset.mem_range.mp hm
      have hmemm : op114_n05a_robustFreeB (m * op114_n03d_V s k) J = true := by
        apply (hmem m hm').2
        rw [hfm]
        exact hx.2
      simp only [Finset.mem_image]
      exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmemm⟩, hfm⟩
  rw [← hOD, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
  exact hcancel x y hx.1 hy.1 hxy

/-- THE ROBUST SURVIVOR COUNT AT DEPTH THREE: on every uniform chart with `s + k ≥ 2` exactly 25 of the 27 classes
modulo 27 have no GST+ exit at the indices `0, 1, 2` (the classes 5 and 10 of the child are the exits).
LABEL: NEW (`op114_n05a_uniform_robust_card` × the kernel count). -/
-- LABEL: NEW
theorem op114_n05a_uniform_robust_three (s k : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hsk : 2 ≤ s + k) :
    ((Finset.range (3 ^ 3)).filter (fun m => op114_n05a_robustFreeB (m * op114_n03d_V s k) 3 = true)).card = 25 := by
  rw [op114_n05a_uniform_robust_card s k 3 hs hk (by omega : 3 ≤ s + k + 1)]
  exact op114_n05a_robust_card_three

/-- THE ROBUST SURVIVOR COUNT AT DEPTH FOUR: on every uniform chart with `s + k ≥ 3` exactly 71 of the 81 classes
modulo 81 have no GST+ exit at the indices `0..3`.  LABEL: NEW (instance). -/
-- LABEL: NEW
theorem op114_n05a_uniform_robust_four (s k : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hsk : 3 ≤ s + k) :
    ((Finset.range (3 ^ 4)).filter (fun m => op114_n05a_robustFreeB (m * op114_n03d_V s k) 4 = true)).card = 71 := by
  rw [op114_n05a_uniform_robust_card s k 4 hs hk (by omega : 4 ≤ s + k + 1)]
  exact op114_n05a_robust_card_four

/-- THE ROBUST SURVIVOR COUNT AT DEPTH FIVE: on every uniform chart with `s + k ≥ 4` exactly 199 of the 243 classes
modulo 243 have no GST+ exit at the indices `0..4` (44 classes are closed by robust exits at an index `≤ 4`).
LABEL: NEW (instance). -/
-- LABEL: NEW
theorem op114_n05a_uniform_robust_five (s k : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hsk : 4 ≤ s + k) :
    ((Finset.range (3 ^ 5)).filter (fun m => op114_n05a_robustFreeB (m * op114_n03d_V s k) 5 = true)).card = 199 := by
  rw [op114_n05a_uniform_robust_card s k 5 hs hk (by omega : 5 ≤ s + k + 1)]
  exact op114_n05a_robust_card_five

/-- THE SMALLEST INSTANCE: on every uniform chart `(1, k)` (`k ≥ 4`) the orbit of `m` is GST+-free at the indices
`0, 1, 2` exactly when `m` is in neither of the echo classes 1 and 14 modulo 27 (the indices 0 and 1 carry no GST+
cell, the index 2 is the echo table).  LABEL: NEW (instance of the robust tree at depth 3). -/
-- LABEL: NEW
theorem op114_n05a_robust_one_three (k m : Nat) (hk : 4 * c 1 < 3 ^ k) :
    (∀ j < 3, ¬ ((gstOmega 1 k m j).parentDigit = 2 ∧ (gstOmega 1 k m j).parentCarry = 3)) ↔
      ¬ (m % 27 ∈ [1, 14]) := by
  have hk4 : 4 ≤ k := op114_n05a_aux_k_one k hk
  constructor
  · intro h hm
    exact h 2 (by decide) ((op114_n05a_echo_one_two k m hk).2 hm)
  · intro h j hj hcell
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have hj1 : j = 0 ∨ j = 1 := by omega
      obtain ⟨hd, hc⟩ := op114_n05a_echo_cell 1 k m j (by decide : 1 ≤ 1) hk (by omega : j < 1 + k + 1)
      rw [hd, hc] at hcell
      rcases hj1 with rfl | rfl
      · exact absurd hcell (op114_n05a_aux_plus_rows_zero_one _).1
      · exact absurd hcell (op114_n05a_aux_plus_rows_zero_one _).2
    · have hj2' : j = 2 := by omega
      subst hj2'
      exact h ((op114_n05a_echo_one_two k m hk).1 hcell)

/-- The boolean flag of a GST+-free orbit below index `J`. -/
-- LABEL: NEW (definition)
def op114_n05a_orbitRobustFreeB (s k m J : Nat) : Bool :=
  (List.range J).all (fun j => decide (¬ ((gstOmega s k m j).parentDigit = 2 ∧ (gstOmega s k m j).parentCarry = 3)))

/-- The orbit flag decides the orbit property.  LABEL: NEW (`List.all_eq_true`). -/
-- LABEL: NEW
theorem op114_n05a_orbitRobustFreeB_iff (s k m J : Nat) :
    op114_n05a_orbitRobustFreeB s k m J = true ↔
      ∀ j < J, ¬ ((gstOmega s k m j).parentDigit = 2 ∧ (gstOmega s k m j).parentCarry = 3) := by
  unfold op114_n05a_orbitRobustFreeB
  constructor
  · intro h
    have hall := (List.all_eq_true).1 h
    intro j hj
    exact of_decide_eq_true (hall j (List.mem_range.mpr hj))
  · intro h
    rw [List.all_eq_true]
    intro j hj
    exact decide_eq_true (h j (List.mem_range.mp hj))

/-- THE ROBUST SURVIVORS OF THE WORLD ONE: on every uniform chart `(1, k)` exactly 25 of the 27 classes modulo 27
carry an orbit without any GST+ exit below index three.  LABEL: NEW (`op114_n05a_robust_one_three`). -/
-- LABEL: NEW
theorem op114_n05a_robust_one_three_card (k : Nat) (hk : 4 * c 1 < 3 ^ k) :
    ((Finset.range 27).filter (fun m => op114_n05a_orbitRobustFreeB 1 k m 3 = true)).card = 25 := by
  have hEq : ((Finset.range 27).filter (fun m => op114_n05a_orbitRobustFreeB 1 k m 3 = true)) =
      (Finset.range 27).filter (fun m => ¬ (m % 27 ∈ [1, 14])) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [op114_n05a_orbitRobustFreeB_iff, op114_n05a_robust_one_three k m hk]
  rw [hEq]
  decide

/-! ## Axiom audit -/

#print axioms op114_n05a_aux_plus_residue
#print axioms op114_n05a_aux_plus_rows_zero_one
#print axioms op114_n05a_aux_carry_one
#print axioms op114_n05a_aux_mod_class
#print axioms op114_n05a_aux_table_two
#print axioms op114_n05a_aux_table_three
#print axioms op114_n05a_aux_table_243
#print axioms op114_n05a_aux_plus_two
#print axioms op114_n05a_aux_plus_three
#print axioms op114_n05a_aux_plus_four
#print axioms op114_n05a_aux_mul_table
#print axioms op114_n05a_aux_coprime
#print axioms op114_n05a_aux_k_one
#print axioms op114_n05a_aux_k_two
#print axioms op114_n05a_chart_rows_zero_one
#print axioms op114_n05a_chart_row_two_iff
#print axioms op114_n05a_chart_row_three_iff
#print axioms op114_n05a_chart_row_four_iff
#print axioms op114_n05a_chart_row_four
#print axioms op114_n05a_chart_table
#print axioms op114_n05a_chart_table_classes
#print axioms op114_n05a_weak_plus_iff
#print axioms op114_n05a_weak_table
#print axioms op114_n05a_exit_four
#print axioms op114_n05a_not_bad_trace_four
#print axioms op114_n05a_parent_witness_four
#print axioms op114_n05a_seeded_reflection_four
#print axioms op114_n05a_every_chart_plus_iff
#print axioms op114_n05a_translate
#print axioms op114_n05a_two_table
#print axioms op114_n05a_two_k1
#print axioms op114_n05a_two_k2
#print axioms op114_n05a_two_k3
#print axioms op114_n05a_two_k4
#print axioms op114_n05a_two_k5
#print axioms op114_n05a_two_k6
#print axioms op114_n05a_two_k7
#print axioms op114_n05a_two_k8
#print axioms op114_n05a_echo_cell
#print axioms op114_n05a_echo_exit
#print axioms op114_n05a_echo_closes
#print axioms op114_n05a_echo_seeded_reflection
#print axioms op114_n05a_cell_one_two
#print axioms op114_n05a_echo_one_two
#print axioms op114_n05a_cell_one_three
#print axioms op114_n05a_echo_one_three
#print axioms op114_n05a_cell_one_four
#print axioms op114_n05a_echo_one_four
#print axioms op114_n05a_cell_two_three
#print axioms op114_n05a_echo_two_three
#print axioms op114_n05a_echo_one_two_closes
#print axioms op114_n05a_robustFreeB_iff
#print axioms op114_n05a_robustFree_mod
#print axioms op114_n05a_uniform_robust_tree
#print axioms op114_n05a_robust_card_three
#print axioms op114_n05a_robust_card_four
#print axioms op114_n05a_robust_card_five
#print axioms op114_n05a_uniform_robust_card
#print axioms op114_n05a_uniform_robust_three
#print axioms op114_n05a_uniform_robust_four
#print axioms op114_n05a_uniform_robust_five
#print axioms op114_n05a_robust_one_three
#print axioms op114_n05a_aux_card_split
#print axioms op114_n05a_orbitRobustFreeB_iff
#print axioms op114_n05a_robust_one_three_card
