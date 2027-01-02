-- Operation 114, seat N03A (round 3): THE GATE-FREE TREE OF THE FIRST BLOCK OF THE CHART — THE LIFT LAW, THE PREFIX
-- LAW, THE COUNTS AND THE GATE SOCKET.  Repository mathematics only: the monolith `ErdosTernary2.lean` (`c` L255,
-- `c_recursion` L293, `gstCarry` L4766, `gstDigit` L4769, `gstNavigationConstant` L5102, `gstCarry_lt_four` L4889,
-- `gst_state_eq_of_prefix_residueS` L9256, `gst_omega_gate_polynomial_zero_iff` L6943, `gst_omega_gate_zero_closes_parent`
-- L6973, `GSTOmegaBadPrefix` L7161), B2SpineLaw (`op114_b2_E`, `op114_b2_E_rec`, `op114_b2_E_zero`,
-- `op114_b2_E_mod_three`, `op114_b2_pow_three`), R6OdometerLocalityLaw (`op114_r6_nav_const_linear_residue`,
-- `op114_r6_first_block_digit`, `op114_r6_first_block_carry`, `op114_r6_badPrefix_iff`).  N4NumerologyForcingLaw is NOT
-- imported: in the pre-check environment of 2027-01-02 (run 53237246072) its line 514 fails (`rw` does not find the
-- pattern `?m / 3 ^ 2 % 3` in `... / 9 % 3`), so its olean is not built; its two ingredients used here — the happy cell
-- (same definition as `op114_n03a_gate`) and the uniform pair `op114_n4_uniform_pair` — are re-derived from R6 below.
-- Mathlib lemmas and tactics inside proofs only.
--
-- OBJECT.  A GATE CELL of a number `N` at row `p` is digit two with carry zero (NULL) or three (GST+) — the cell form of
-- `gst_omega_gate_polynomial_zero_iff`, the happy cell of N4 (`op114_n4_happy`, the same definition).  A class `r` at scale `s` (a number `r < 3^(s+1)`) is
-- GATE-FREE when its odometer `r * c s` has no gate cell at rows `0..s`; by the first-block cell law below this is
-- exactly: the world `gstNavigationConstant s r` has no gate cell in its first block (rows `0..s`), the block the
-- Omega parent orbit reads through the linear odometer (R6 L1, N4 `op114_n4_uniform_pair`).  N4 decides, scale by scale, WHICH
-- classes survive the first block; this file states the LAWS of that tree:
--   §1 the tower is the spine unit (`c (s+1) = op114_b2_E s`), its unit law and its one-step stability; the first-block
--      cell law of the world (digit AND carry); a class depends on its residue only;
--   §2 THE LIFT LAW: the three lifts `r + t * 3^(s+1)`, `t ∈ {0, 1, 2}`, of a gate-free class share rows `0..s`; row
--      `s+1` of lift `t` has digit `(head r s + t) % 3` and the SAME carry `op114_n03a_lcarry r s`; so exactly one lift
--      carries digit two at row `s+1`, and it is a gate exactly when that carry is 0 or 3: a class with carry 0 or 3 has
--      exactly two gate-free lifts, any other class keeps all three — no gate-free class dies (`op114_n03a_lift_iff`,
--      `op114_n03a_fiber_card`, `op114_n03a_two_lifts`, `op114_n03a_lift_exists`);
--   §3 THE PREFIX LAW: a gate-free class at scale `s+1` reduces modulo `3^(s+1)` to a gate-free class at scale `s`, and
--      every class below `3^(s+2)` is such a lift;
--   §4 THE COUNT LAW: `N (s+1) = 2 * A s + 3 * B s` (`A s` = gate-free classes at scale `s` with carry 0 or 3 at row
--      `s+1`, `B s` = the others), `A s + B s = N s`, `2 * N s ≤ N (s+1) ≤ 3 * N s`, and the kernel-decided class lists
--      at scales 1 and 2;
--   §5 THE LINK TO THE OMEGA VOCABULARY: in a uniform chart (`4 * c s < 3^k`) the first block of the parent orbit is
--      bad exactly when the class is gate-free, and a class that is not gate-free closes its parent world;
--   §6 THE GATE SOCKET (unproved input, a `Prop`): every unit `u` leaves the tree;
--   §7 THE DIGIT-FREE TREE (no digit two at all): its lift law (exactly two lifts) and the comparison with the
--      gate-free tree.
--
-- DUPLICATE CHECK (scripts/swarm/dupcheck.sh, 2027-01-02):
--   `gate`              nearest: N4 `op114_n4_happy` (the cell — the same definition, `op114_n03a_gate`);
--                       MX4 `mx4_lift_digit` / `mx4_lift_carry` / `mx4_lift_iff` / `mx4_lift_gate_iff` /
--                       `mx4Lifts_length` / `mx4_count_step` / `mx4_count_bounds` / `mx4_states_rec`: the lift law and
--                       the counting law of the DODGING CLASSES OF THE POWER `4^a` (rows `1..s+1`; counts 3, 7, 18, 44,
--                       110, 272, 676, 1676).  The gate-free tree of the first block of the chart is a DIFFERENT tree:
--                       its odometer is `u * c s` at rows `0..s` of the world `gstNavigationConstant s u` (counts 2, 5,
--                       12, 30, 74, 184, 456, 1132, 2808, 6968), because the rows of the power carry the seed of its
--                       forced prefix (CHART-FACTS 11) while row `0` of the world has carry 0: class `2` dodges level 1
--                       of the power and has a gate at row 0 of the chart.  Every law here is about the two odometers
--                       `r * c s` and `(r + t * 3^(s+1)) * c (s+1)` of consecutive scales of the tower: new.
--   `lift`              nearest: A1 `a1_lift`, AX3 `op114_ax3_lift_digit` / `_carry` / `_below` (lifts of a NUMBER by
--                       `t * 3^n`), C3 `op114_c3_lift_A`, BX1 `op114_bx1_lift_digits` (the digit tree of `Z_m`: exactly
--                       two lifts per class — a smaller tree, §7).  The chart lift law compares two scales of `c`
--                       (stability `c (s+1) ≡ c s (mod 3^(s+1))`, unit law `c (s+1) ≡ 1 (mod 3)`): new.
--   `tree`, `firstBlock`, `prefix.*mod 3`, `gateFree|gate_free|digitFree`, `c (s + 1) = op114_b2_E`,
--   `gstCarry (gstNavigationConstant`   no declaration of the branch states these (R2 `op114_r2_prefix_gate_free` is
--                       about the rows below `k` of a parent; R6 `op114_r6_first_block_*` reads the block through the
--                       Omega state; N6 `op114_n6_gate_in_origin_prefix` is one gate at one row of one world).
--   `survive.*class`    nearest: MX4 `mx4Classes`, N01A survivor units — tables of other objects.
--
-- CALCULATION (scripts/swarm/calc/N03AGateTreeLaw.py, `python3 -I`, 0 FAILS on 2027-01-02; every law below was
-- checked before it was written):
--   identity 1: `c (s+1) = op114_b2_E s` (s ≤ 5) and `c s = gstNavigationConstant s 1` (1 ≤ s ≤ 6);
--   first-block cell law: digit and carry of `gstNavigationConstant s u` equal those of `u * c s` at rows `p ≤ s`
--     (s ≤ 6, all `u < 3^(s+1)`); the two may differ from row `s+1` on;
--   gate-free classes `N s`, `s = 0..9`: 2, 5, 12, 30, 74, 184, 456, 1132, 2808, 6968; scale 1: {0, 1, 3, 4, 7} mod 9;
--     scale 2: {0, 1, 3, 4, 7, 9, 12, 16, 19, 21, 22, 25} mod 27; scale 3 (mod 81): 0, 1, 3, 4, 7, 9, 12, 16, 19, 21,
--     22, 27, 28, 31, 36, 43, 46, 48, 52, 55, 57, 58, 61, 63, 66, 70, 73, 75, 76, 79;
--   lift law over all gate-free classes for `s ≤ 6`: rows `0..s` agree, row `s+1` digit `(d + t) % 3` with
--     `d = gstDigit (r * c (s+1)) (s+1)`, common carry `C = gstCarry (r * c s) (s+1)`, gate-free lifts per class only 2
--     or 3 (395 classes with 2, 366 with 3).  REFUTATION recorded: `d` is NOT `gstDigit (r * c s) (s+1)` — the
--     stability `c (s+1) ≡ c s (mod 3^(s+1))` says nothing about the quotient by `3^(s+1)`;
--   `A s` (carry 0 or 3 at row `s+1`), `s = 0..8`: 1, 3, 6, 16, 38, 96, 236, 588, 1456; `B s`: 1, 2, 6, 14, 36, 88,
--     220, 544, 1352; `N (s+1) = 2 A s + 3 B s = 3 N s - A s` for `s ≤ 8`; carry distribution at row `s+1` over the
--     gate-free classes, `s = 8`: 912, 985, 367, 544 for carries 0, 1, 2, 3;
--   prefix law (`s ≤ 6`) and the lift decomposition of every class below `3^(s+2)`;
--   gate socket statistics for the units `u < 3^6` (486 units): the first scale with a gate in the first block is 1 for
--     243 units, 2 for 54, 3 for 27, 4 for 30, 5 for 22, 6 for 20, 7 for 17, 8 for 12, and 61 units have none up to
--     scale 8: 7, 28, 52, 58, 70, 97, 100, 109, 133, 139, 151, 163, 166, 178, 208, 220, 235, 238, 265, 271, 286, 298,
--     301, 313, 328, 346, 355, 367, 370, 376, 394, 397, 403, 406, 436, 457, 466, 514, 529, 541, 544, 556, 565, 568,
--     574, 583, 610, 613, 622, 625, 637, 649, 655, 664, 667, 670, 679, 691, 700, 706, 724 (the 61st is 724);
--   digit-free tree: `2^(s+1)` classes at scale `s` (`s ≤ 6`), lift law `(d + t) % 3 ≠ 2` (`s ≤ 5`), digit-free classes
--     are gate-free, class 1 at scale 1 is gate-free and not digit-free.
--
-- THE TARGET IS NOT PROVED HERE.  Residual termination (`GSTResidualOmegaTermination`, L7058) and the target stay
-- unproved; the gate socket `op114_n03a_gate_socket` (every unit leaves the gate-free tree) is an UNPROVED INPUT stated
-- as a `Prop` and never proved; the second block of the chart (the echo block, rows `s+1..2s+1`) and the rows beyond it
-- are not touched.  What is proved: the structure of the gate-free tree of the first block, and the reduction of the
-- first block of every uniform chart to it.
-- No sorry / admit / axiom / native_decide / set_option.  `decide` only on closed numerals (exponents at most 3).
import ErdosTernary2
import B2SpineLaw
import R6OdometerLocalityLaw

/-! ## §0 The vocabulary of the gate-free tree -/

/-- A GATE CELL of the number `N` at row `p`: digit two with carry zero (NULL) or three (GST+) — the cell form of
`gst_omega_gate_polynomial_zero_iff` (L6943), N4's `op114_n4_happy`. -/
-- LABEL: NEW (definitional)
def op114_n03a_gate (N p : Nat) : Prop :=
  gstDigit N p = 2 ∧ (gstCarry N p = 0 ∨ gstCarry N p = 3)

/-- A class `r` is GATE-FREE at scale `s` when its odometer `r * c s` has no gate cell at rows `0..s`. -/
-- LABEL: NEW (definitional)
def op114_n03a_gateFree (r s : Nat) : Prop := ∀ p ≤ s, ¬ op114_n03a_gate (r * c s) p

/-- The Boolean gate flag of a number at a row. -/
-- LABEL: NEW (definitional)
def op114_n03a_gateB (N p : Nat) : Bool :=
  decide (gstDigit N p = 2 ∧ (gstCarry N p = 0 ∨ gstCarry N p = 3))

/-- The Boolean gate-free flag of a class at a scale: no gate at rows `0..s`. -/
-- LABEL: NEW (definitional)
def op114_n03a_gateFreeB (r s : Nat) : Bool :=
  (List.range (s + 1)).all (fun p => op114_n03a_gateB (r * c s) p = false)

/-- The Boolean gate flag decides the gate cell. -/
-- LABEL: NEW (definitional)
theorem op114_n03a_gateB_iff (N p : Nat) : op114_n03a_gateB N p = true ↔ op114_n03a_gate N p := by
  unfold op114_n03a_gateB op114_n03a_gate
  exact decide_eq_true_iff

/-- The Boolean gate-free flag decides gate-freeness. -/
-- LABEL: NEW (List.all_eq_true + op114_n03a_gateB_iff)
theorem op114_n03a_gateFreeB_iff (r s : Nat) : op114_n03a_gateFreeB r s = true ↔ op114_n03a_gateFree r s := by
  constructor
  · intro h p hp
    have hall := (List.all_eq_true).1 h p (List.mem_range.2 (by omega))
    have hb : op114_n03a_gateB (r * c s) p = false := of_decide_eq_true hall
    intro hg
    have ht : op114_n03a_gateB (r * c s) p = true := (op114_n03a_gateB_iff _ _).2 hg
    rw [ht] at hb
    exact Bool.noConfusion hb
  · intro h
    unfold op114_n03a_gateFreeB
    rw [List.all_eq_true]
    intro p hp
    have hp' : p ≤ s := by
      have hx := List.mem_range.1 hp
      omega
    have hb : op114_n03a_gateB (r * c s) p = false :=
      Bool.eq_false_iff.2 (fun ht => h p hp' ((op114_n03a_gateB_iff _ _).1 ht))
    exact decide_eq_true hb

/-- The gate-free classes at scale `s`: the classes `r < 3^(s+1)` that are gate-free. -/
-- LABEL: NEW (definitional)
def op114_n03a_classes (s : Nat) : Finset Nat :=
  (Finset.range (3 ^ (s + 1))).filter (fun r => op114_n03a_gateFreeB r s = true)

/-- Membership in the class list of a scale. -/
-- LABEL: NEW (op114_n03a_gateFreeB_iff)
theorem op114_n03a_mem_classes (s r : Nat) :
    r ∈ op114_n03a_classes s ↔ r < 3 ^ (s + 1) ∧ op114_n03a_gateFree r s := by
  constructor
  · intro h
    have h' := Finset.mem_filter.1 h
    exact ⟨Finset.mem_range.1 h'.1, (op114_n03a_gateFreeB_iff r s).1 h'.2⟩
  · intro h
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h.1, (op114_n03a_gateFreeB_iff r s).2 h.2⟩

/-! ## §1 The tower is the spine unit; the first-block cell law of the world -/

/-- THE TOWER IS THE SPINE UNIT: `c (s + 1) = op114_b2_E s` (identity 1 of the chart: `c s = E (s - 1)` for
`s ≥ 1`; the monolith's tower and B2's unit are the same sequence).  Ingredients: the recursion of `c` (L255) and
B2 `op114_b2_E_rec`, `op114_b2_E_zero`, `op114_b2_pow_three`. -/
-- LABEL: NEW (bridge between the monolith's `c` and B2's `op114_b2_E`; no theorem of the branch states it)
theorem op114_n03a_tower_eq_spine (s : Nat) : c (s + 1) = op114_b2_E s := by
  induction s with
  | zero =>
      exact op114_b2_E_zero.symm
  | succ s ih =>
      have w : c (s + 2) = c (s + 1) + 3 ^ (s + 2) * (c (s + 1)) ^ 2 +
          3 ^ (2 * (s + 1) + 1) * (c (s + 1)) ^ 3 := rfl
      have e2 : (3 : Nat) ^ (2 * (s + 1) + 1) = 3 ^ (2 * s + 3) := by congr 1; try omega
      have sq : (c (s + 1)) ^ 2 = c (s + 1) * c (s + 1) := Nat.pow_two _
      have cb : (c (s + 1)) ^ 3 = c (s + 1) * c (s + 1) * c (s + 1) := (op114_b2_pow_three _).symm
      rw [w, op114_b2_E_rec s, sq, cb, ih, e2]
      ac_rfl

/-- THE UNIT LAW OF THE NEXT TOWER VALUE: `c (s + 1) ≡ 1 (mod 3)` (the multiplier of the lift digit). -/
-- LABEL: RESTATEMENT of `c_mod3` (L435) at the index `s + 1`, through the spine unit and B2
-- `op114_b2_E_mod_three` (necessary bridge of the lift law).
theorem op114_n03a_c_succ_unit (s : Nat) : c (s + 1) % 3 = 1 := by
  rw [op114_n03a_tower_eq_spine, op114_b2_E_mod_three]

/-- ONE-STEP STABILITY OF THE TOWER: `c (s + 1) ≡ c s (mod 3^(s+1))` for `s ≥ 1`: the odometers of two consecutive
scales agree below row `s + 1` (the one-step form of R6 `op114_r6_c_tower_residue`, from `c_recursion` L293; the B2
form of the same law is `op114_b2_E_stable` through `op114_n03a_tower_eq_spine`). -/
-- LABEL: RESTATEMENT (one step) of R6 `op114_r6_c_tower_residue` (necessary bridge of the lift law).
theorem op114_n03a_c_succ_stable (s : Nat) (hs : 1 ≤ s) : c (s + 1) % 3 ^ (s + 1) = c s % 3 ^ (s + 1) := by
  rw [c_recursion s hs]
  have hA : (3 ^ (s + 1) * (c s) ^ 2) % 3 ^ (s + 1) = 0 := Nat.mul_mod_right _ _
  have hB : (3 ^ (2 * s + 1) * (c s) ^ 3) % 3 ^ (s + 1) = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (by omega : s + 1 ≤ 2 * s + 1)) _
  exact add_mod_drop2 _ _ _ _ hA hB

/-- Equal prefix residues through row `p + 1` give the same digit and the same carry at row `p` — the causality law
of the exotic space (`gst_state_eq_of_prefix_residueS`, L9256; the field `causality` of N6) for the graph coordinates. -/
-- LABEL: RESTATEMENT of `gst_state_eq_of_prefix_residueS` (L9256) for `gstDigit` / `gstCarry` (necessary bridge).
theorem op114_n03a_cell_congr (R S p : Nat) (h : R % 3 ^ (p + 1) = S % 3 ^ (p + 1)) :
    gstDigit R p = gstDigit S p ∧ gstCarry R p = gstCarry S p :=
  gst_state_eq_of_prefix_residueS R S p h

/-- A residue congruence is lowered from modulus `3^(s+1)` to `3^(p+1)`. -/
-- LABEL: NEW (arithmetic)
theorem op114_n03a_aux_residue_lower (X Y s p : Nat) (hp : p ≤ s)
    (h : X % 3 ^ (s + 1) = Y % 3 ^ (s + 1)) : X % 3 ^ (p + 1) = Y % 3 ^ (p + 1) := by
  have hdvd : 3 ^ (p + 1) ∣ 3 ^ (s + 1) := Nat.pow_dvd_pow 3 (by omega : p + 1 ≤ s + 1)
  rw [← Nat.mod_mod_of_dvd X hdvd, ← Nat.mod_mod_of_dvd Y hdvd, h]

/-- THE FIRST-BLOCK CELL LAW OF THE WORLD.  For every row `p ≤ s` the world `gstNavigationConstant s u` has the
digit AND the carry of the linear odometer `u * c s` (identity 5 of the chart, for the world itself).  Ingredients:
R6 `op114_r6_nav_const_linear_residue` (the linear residue of the Navigation Constant), the causality law. -/
-- LABEL: NEW (N4 `op114_n4_uniform_pair` reads this block through the Omega orbit; B4 `op114_b4_row_law` gives digits
-- of `Z`; here digit and carry of the world itself).
theorem op114_n03a_world_cell (s u p : Nat) (hs : 1 ≤ s) (hp : p ≤ s) :
    gstDigit (gstNavigationConstant s u) p = gstDigit (u * c s) p ∧
      gstCarry (gstNavigationConstant s u) p = gstCarry (u * c s) p := by
  have hres : gstNavigationConstant s u % 3 ^ (s + 1) = (u * c s) % 3 ^ (s + 1) :=
    op114_r6_nav_const_linear_residue s u (s + 1) hs (Nat.le_refl _)
  exact op114_n03a_cell_congr _ _ p (op114_n03a_aux_residue_lower _ _ s p hp hres)

/-- The gate cell of the world at a row of its first block is the gate cell of the odometer. -/
-- LABEL: NEW (op114_n03a_world_cell)
theorem op114_n03a_world_gate_iff (s u p : Nat) (hs : 1 ≤ s) (hp : p ≤ s) :
    op114_n03a_gate (gstNavigationConstant s u) p ↔ op114_n03a_gate (u * c s) p := by
  obtain ⟨hd, hC⟩ := op114_n03a_world_cell s u p hs hp
  simp only [op114_n03a_gate, hd, hC]

/-- GATE-FREENESS READ ON THE WORLD: the class `r` is gate-free at scale `s ≥ 1` exactly when the world
`gstNavigationConstant s r` has no gate cell at rows `0..s`. -/
-- LABEL: NEW (op114_n03a_world_gate_iff)
theorem op114_n03a_gateFree_iff_world (r s : Nat) (hs : 1 ≤ s) :
    op114_n03a_gateFree r s ↔ ∀ p ≤ s, ¬ op114_n03a_gate (gstNavigationConstant s r) p := by
  constructor
  · intro h p hp hg
    exact h p hp ((op114_n03a_world_gate_iff s r p hs hp).1 hg)
  · intro h p hp hg
    exact h p hp ((op114_n03a_world_gate_iff s r p hs hp).2 hg)

/-- The gate cell is a property of the prefix residue through the row. -/
-- LABEL: NEW (op114_n03a_cell_congr)
theorem op114_n03a_gate_congr (R S p : Nat) (h : R % 3 ^ (p + 1) = S % 3 ^ (p + 1)) :
    op114_n03a_gate R p ↔ op114_n03a_gate S p := by
  obtain ⟨hd, hC⟩ := op114_n03a_cell_congr R S p h
  simp only [op114_n03a_gate, hd, hC]

/-- The odometer of a class and the odometer of a representative agree below row `s + 1`. -/
-- LABEL: NEW (arithmetic)
theorem op114_n03a_aux_odom_mod (m s : Nat) :
    (m % 3 ^ (s + 1)) * c s % 3 ^ (s + 1) = m * c s % 3 ^ (s + 1) := by
  rw [Nat.mul_mod, Nat.mod_mod_of_dvd m dvd_rfl, ← Nat.mul_mod]

/-- A CLASS DEPENDS ON ITS RESIDUE ONLY: gate-freeness at scale `s` is a property of the class `r mod 3^(s+1)`. -/
-- LABEL: NEW (the cell congruence at modulus `3^(s+1)`)
theorem op114_n03a_gateFree_mod (r s : Nat) : op114_n03a_gateFree (r % 3 ^ (s + 1)) s ↔ op114_n03a_gateFree r s := by
  constructor
  · intro h p hp hg
    exact h p hp
      ((op114_n03a_gate_congr _ _ p
        (op114_n03a_aux_residue_lower _ _ s p hp (op114_n03a_aux_odom_mod r s))).2 hg)
  · intro h p hp hg
    exact h p hp
      ((op114_n03a_gate_congr _ _ p
        (op114_n03a_aux_residue_lower _ _ s p hp (op114_n03a_aux_odom_mod r s))).1 hg)

/-! ## §2 The lift law -/

/-- The head digit of the lifts of the class `r` from scale `s` to scale `s + 1`: row `s + 1` of the base
`r * c (s + 1)` of the lift odometers (the lift `t` has digit `(head + t) % 3` there). -/
-- LABEL: NEW (definitional)
def op114_n03a_head (r s : Nat) : Nat := gstDigit (r * c (s + 1)) (s + 1)

/-- The common carry of the lifts of the class `r` at row `s + 1`: the carry of the odometer `r * c s` there (the
carry at a row depends only on the rows below it, which the lifts share). -/
-- LABEL: NEW (definitional)
def op114_n03a_lcarry (r s : Nat) : Nat := gstCarry (r * c s) (s + 1)

/-- The lift odometers agree with the odometer of the class below row `s + 1`: for every `t`,
`(r + t * 3^(s+1)) * c (s + 1) ≡ r * c s (mod 3^(s+1))`. -/
-- LABEL: NEW (one-step stability of the tower)
theorem op114_n03a_lift_residue (s r t : Nat) (hs : 1 ≤ s) :
    (r + t * 3 ^ (s + 1)) * c (s + 1) % 3 ^ (s + 1) = r * c s % 3 ^ (s + 1) := by
  have h2 : t * 3 ^ (s + 1) * c (s + 1) = t * c (s + 1) * 3 ^ (s + 1) := by ring
  have h3 : r * c (s + 1) % 3 ^ (s + 1) = r * c s % 3 ^ (s + 1) := by
    rw [Nat.mul_mod r (c (s + 1)), Nat.mul_mod r (c s), op114_n03a_c_succ_stable s hs]
  rw [Nat.add_mul, h2, Nat.add_mul_mod_self_right, h3]

/-- The quotient of a lift odometer by `3^(s+1)`: the base quotient plus `t` copies of the next tower value. -/
-- LABEL: NEW (arithmetic)
theorem op114_n03a_aux_lift_div (s r t : Nat) :
    (r + t * 3 ^ (s + 1)) * c (s + 1) / 3 ^ (s + 1) = r * c (s + 1) / 3 ^ (s + 1) + t * c (s + 1) := by
  have h2 : t * 3 ^ (s + 1) * c (s + 1) = 3 ^ (s + 1) * (t * c (s + 1)) := by ring
  rw [Nat.add_mul, h2, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 3))]

/-- ROW `s + 1` OF A LIFT: the digit is the odometer `(head r s + t) % 3` of the lift index. -/
-- LABEL: NEW (the unit law of the tower + the quotient law of the lift)
theorem op114_n03a_lift_digit (s r t : Nat) :
    gstDigit ((r + t * 3 ^ (s + 1)) * c (s + 1)) (s + 1) = (op114_n03a_head r s + t) % 3 := by
  have hdiv := op114_n03a_aux_lift_div s r t
  unfold op114_n03a_head gstDigit
  rw [hdiv, Nat.add_mod, Nat.mul_mod, op114_n03a_c_succ_unit, Nat.mul_one]
  omega

/-- THE COMMON CARRY: every lift has the carry of `r * c s` at row `s + 1`. -/
-- LABEL: NEW (op114_n03a_lift_residue: the carry at a row depends only on the rows below it)
theorem op114_n03a_lift_carry (s r t : Nat) (hs : 1 ≤ s) :
    gstCarry ((r + t * 3 ^ (s + 1)) * c (s + 1)) (s + 1) = op114_n03a_lcarry r s := by
  unfold op114_n03a_lcarry
  unfold gstCarry
  rw [op114_n03a_lift_residue s r t hs]

/-- ROWS `0..s` OF A LIFT are the rows of the odometer `r * c s`: digit and carry. -/
-- LABEL: NEW (op114_n03a_lift_residue + the causality law)
theorem op114_n03a_lift_rows (s r t p : Nat) (hs : 1 ≤ s) (hp : p ≤ s) :
    gstDigit ((r + t * 3 ^ (s + 1)) * c (s + 1)) p = gstDigit (r * c s) p ∧
      gstCarry ((r + t * 3 ^ (s + 1)) * c (s + 1)) p = gstCarry (r * c s) p :=
  op114_n03a_cell_congr _ _ p
    (op114_n03a_aux_residue_lower _ _ s p hp (op114_n03a_lift_residue s r t hs))

/-- THE LIFT LAW OF THE GATE-FREE TREE.  Let `r` be gate-free at scale `s ≥ 1`.  The lift `r + t * 3^(s+1)` is
gate-free at scale `s + 1` exactly when its row `s + 1` is not a gate: the digit `(head r s + t) % 3` is not 2, or
the common carry `lcarry r s` is neither 0 nor 3.  Hence exactly one lift (the one with digit 2 at row `s + 1`) can
be lost, and it is lost exactly when the common carry is 0 or 3. -/
-- LABEL: NEW (the central law of the gate-free tree; the chart form of the mechanism MX4 proves for the power `4^a`).
theorem op114_n03a_lift_iff (s r t : Nat) (hs : 1 ≤ s) (hgf : op114_n03a_gateFree r s) :
    op114_n03a_gateFree (r + t * 3 ^ (s + 1)) (s + 1) ↔
      ¬ ((op114_n03a_head r s + t) % 3 = 2 ∧
        (op114_n03a_lcarry r s = 0 ∨ op114_n03a_lcarry r s = 3)) := by
  constructor
  · intro h hgate
    obtain ⟨hd, hC⟩ := hgate
    have hrow : op114_n03a_gate ((r + t * 3 ^ (s + 1)) * c (s + 1)) (s + 1) := by
      refine ⟨?_, ?_⟩
      · rw [op114_n03a_lift_digit s r t]
        exact hd
      · rw [op114_n03a_lift_carry s r t hs]
        exact hC
    exact h (s + 1) (Nat.le_refl _) hrow
  · intro hnew p hp hg
    rcases Nat.lt_or_ge p (s + 1) with hlt | hge
    · have hp' : p ≤ s := by omega
      obtain ⟨hd, hC⟩ := op114_n03a_lift_rows s r t p hs hp'
      apply hgf p hp'
      exact ⟨by rw [← hd]; exact hg.1, by rw [← hC]; exact hg.2⟩
    · have hpe : p = s + 1 := by omega
      subst hpe
      apply hnew
      obtain ⟨hd, hC⟩ := hg
      rw [op114_n03a_lift_digit s r t] at hd
      rw [op114_n03a_lift_carry s r t hs] at hC
      exact ⟨hd, hC⟩

/-- THE LIFTS OF A CLASS: TWO OR THREE.  For a gate-free class `r` at scale `s ≥ 1`, the number of gate-free lifts
`r + t * 3^(s+1)`, `t ∈ {0, 1, 2}`, is 2 when the common carry `lcarry r s` is 0 or 3 and 3 otherwise. -/
-- LABEL: NEW (op114_n03a_lift_iff + kernel numerals)
theorem op114_n03a_fiber_card (s r : Nat) (hs : 1 ≤ s) (hgf : op114_n03a_gateFree r s) :
    ((Finset.range 3).filter
        (fun t => op114_n03a_gateFreeB (r + t * 3 ^ (s + 1)) (s + 1) = true)).card =
      if op114_n03a_lcarry r s = 0 ∨ op114_n03a_lcarry r s = 3 then 2 else 3 := by
  have hset : (Finset.range 3).filter
        (fun t => op114_n03a_gateFreeB (r + t * 3 ^ (s + 1)) (s + 1) = true) =
      (Finset.range 3).filter
        (fun t => ¬ ((op114_n03a_head r s + t) % 3 = 2 ∧
          (op114_n03a_lcarry r s = 0 ∨ op114_n03a_lcarry r s = 3))) := by
    apply Finset.filter_congr
    intro t _
    exact (op114_n03a_gateFreeB_iff _ _).trans (op114_n03a_lift_iff s r t hs hgf)
  rw [hset]
  obtain ⟨d, hd⟩ : ∃ d, op114_n03a_head r s = d := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, op114_n03a_lcarry r s = C := ⟨_, rfl⟩
  have hd3 : d < 3 := by rw [← hd]; exact gstDigit_lt_three _ _
  have hC4 : C < 4 := by rw [← hC]; exact gstCarry_lt_four _ _ (by omega)
  rw [hd, hC]
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  have hC' : C = 0 ∨ C = 1 ∨ C = 2 ∨ C = 3 := by omega
  rcases hd' with h | h | h <;> subst h <;> rcases hC' with h | h | h | h <;> subst h <;> decide

/-- THE TREE NEVER DIES: a gate-free class has at least two gate-free lifts. -/
-- LABEL: NEW (op114_n03a_fiber_card)
theorem op114_n03a_two_lifts (s r : Nat) (hs : 1 ≤ s) (hgf : op114_n03a_gateFree r s) :
    2 ≤ ((Finset.range 3).filter
        (fun t => op114_n03a_gateFreeB (r + t * 3 ^ (s + 1)) (s + 1) = true)).card := by
  rw [op114_n03a_fiber_card s r hs hgf]
  split
  · omega
  · omega

/-- THE TREE NEVER DIES (witness form): every gate-free class has a gate-free lift. -/
-- LABEL: NEW (op114_n03a_two_lifts)
theorem op114_n03a_lift_exists (s r : Nat) (hs : 1 ≤ s) (hgf : op114_n03a_gateFree r s) :
    ∃ t : Nat, t < 3 ∧ op114_n03a_gateFree (r + t * 3 ^ (s + 1)) (s + 1) := by
  have h := op114_n03a_two_lifts s r hs hgf
  have hpos : 0 < ((Finset.range 3).filter
      (fun t => op114_n03a_gateFreeB (r + t * 3 ^ (s + 1)) (s + 1) = true)).card := by omega
  obtain ⟨t, ht⟩ := Finset.card_pos.1 hpos
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
  exact ⟨t, Finset.mem_range.1 ht1, (op114_n03a_gateFreeB_iff _ _).1 ht2⟩

/-! ## §3 The prefix law -/

/-- THE PREFIX LAW.  A gate-free class at scale `s + 1` reduces modulo `3^(s+1)` to a gate-free class at scale `s`. -/
-- LABEL: NEW (op114_n03a_lift_rows read backwards)
theorem op114_n03a_prefix (s r : Nat) (hs : 1 ≤ s) (h : op114_n03a_gateFree r (s + 1)) :
    op114_n03a_gateFree (r % 3 ^ (s + 1)) s := by
  have hm := Nat.div_add_mod r (3 ^ (s + 1))
  rw [Nat.mul_comm] at hm
  have hdecomp : r % 3 ^ (s + 1) + r / 3 ^ (s + 1) * 3 ^ (s + 1) = r := by omega
  intro p hp hg
  have hrows := op114_n03a_lift_rows s (r % 3 ^ (s + 1)) (r / 3 ^ (s + 1)) p hs hp
  rw [hdecomp] at hrows
  apply h p (by omega)
  exact ⟨by rw [hrows.1]; exact hg.1, by rw [hrows.2]; exact hg.2⟩

/-- THE LIFT DECOMPOSITION: every number below `3^(s+2)` is the lift `r + t * 3^(s+1)`, `t < 3`, of its prefix
`r = x mod 3^(s+1)`. -/
-- LABEL: NEW (arithmetic)
theorem op114_n03a_lift_decomp (s x : Nat) (hx : x < 3 ^ (s + 2)) :
    x = x % 3 ^ (s + 1) + x / 3 ^ (s + 1) * 3 ^ (s + 1) ∧ x / 3 ^ (s + 1) < 3 := by
  have hP : 0 < 3 ^ (s + 1) := Nat.pow_pos (by decide)
  have hm := Nat.div_add_mod x (3 ^ (s + 1))
  rw [Nat.mul_comm] at hm
  have hpow : 3 ^ (s + 2) = 3 * 3 ^ (s + 1) := by rw [Nat.mul_comm]; exact Nat.pow_succ 3 (s + 1)
  rw [hpow] at hx
  exact ⟨by omega, (Nat.div_lt_iff_lt_mul hP).2 hx⟩

/-! ## §4 The count law -/

/-- The number of gate-free classes at scale `s`. -/
-- LABEL: NEW (definitional)
def op114_n03a_N (s : Nat) : Nat := (op114_n03a_classes s).card

/-- The gate-free classes at scale `s` whose common carry at row `s + 1` is 0 or 3 (the classes that lose one lift). -/
-- LABEL: NEW (definitional)
def op114_n03a_A (s : Nat) : Nat :=
  ((op114_n03a_classes s).filter
    (fun r => op114_n03a_lcarry r s = 0 ∨ op114_n03a_lcarry r s = 3)).card

/-- The other gate-free classes at scale `s` (carry 1 or 2 at row `s + 1`: they keep all three lifts). -/
-- LABEL: NEW (definitional)
def op114_n03a_B (s : Nat) : Nat :=
  ((op114_n03a_classes s).filter
    (fun r => ¬ (op114_n03a_lcarry r s = 0 ∨ op114_n03a_lcarry r s = 3))).card

/-- The gate-free classes at scale 1 are `0, 1, 3, 4, 7` modulo 9. -/
-- LABEL: NEW (kernel numerals: `c 1 = 7`)
theorem op114_n03a_classes_one : op114_n03a_classes 1 = {0, 1, 3, 4, 7} := by decide

/-- The twelve gate-free classes at scale 2, modulo 27. -/
-- LABEL: NEW (kernel numerals: `c 2 = 9709`)
theorem op114_n03a_classes_two :
    op114_n03a_classes 2 = {0, 1, 3, 4, 7, 9, 12, 16, 19, 21, 22, 25} := by decide

/-- `N 1 = 5` (kernel-decided). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n03a_N_one : op114_n03a_N 1 = 5 := by decide

/-- `N 2 = 12` (kernel-decided). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n03a_N_two : op114_n03a_N 2 = 12 := by decide

/-- `A 1 = 3`: at scale 1 three classes have carry 0 or 3 at row 2 (kernel-decided). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n03a_A_one : op114_n03a_A 1 = 3 := by decide

/-- `B 1 = 2`: at scale 1 two classes have carry 1 or 2 at row 2 (kernel-decided). -/
-- LABEL: NEW (kernel numerals)
theorem op114_n03a_B_one : op114_n03a_B 1 = 2 := by decide

/-- `A s` as a sum of indicators over the classes. -/
-- LABEL: NEW (Finset.card_filter)
theorem op114_n03a_A_eq_sum (s : Nat) :
    op114_n03a_A s = ∑ r ∈ op114_n03a_classes s,
      if op114_n03a_lcarry r s = 0 ∨ op114_n03a_lcarry r s = 3 then 1 else 0 := by
  unfold op114_n03a_A
  exact Finset.card_filter
    (fun r => op114_n03a_lcarry r s = 0 ∨ op114_n03a_lcarry r s = 3) (op114_n03a_classes s)

/-- `B s` as a sum of indicators over the classes. -/
-- LABEL: NEW (Finset.card_filter)
theorem op114_n03a_B_eq_sum (s : Nat) :
    op114_n03a_B s = ∑ r ∈ op114_n03a_classes s,
      if op114_n03a_lcarry r s = 0 ∨ op114_n03a_lcarry r s = 3 then 0 else 1 := by
  unfold op114_n03a_B
  rw [Finset.card_filter (fun r => ¬ (op114_n03a_lcarry r s = 0 ∨ op114_n03a_lcarry r s = 3))]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  by_cases h : op114_n03a_lcarry r s = 0 ∨ op114_n03a_lcarry r s = 3 <;> simp [h]

/-- THE PARTITION: every gate-free class has carry 0 or 3 at row `s + 1`, or not. -/
-- LABEL: NEW (op114_n03a_A_eq_sum, op114_n03a_B_eq_sum)
theorem op114_n03a_partition (s : Nat) : op114_n03a_A s + op114_n03a_B s = op114_n03a_N s := by
  rw [op114_n03a_A_eq_sum, op114_n03a_B_eq_sum]
  unfold op114_n03a_N
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  by_cases h : op114_n03a_lcarry r s = 0 ∨ op114_n03a_lcarry r s = 3 <;> simp [h]

/-- THE COUNT LAW.  For `s ≥ 1`: `N (s + 1) = 2 * A s + 3 * B s` — the gate-free classes of scale `s + 1` are
exactly the gate-free lifts of the gate-free classes of scale `s`, and each class keeps two or three lifts. -/
-- LABEL: NEW (op114_n03a_prefix + op114_n03a_lift_decomp + op114_n03a_fiber_card)
theorem op114_n03a_count (s : Nat) (hs : 1 ≤ s) :
    op114_n03a_N (s + 1) = 2 * op114_n03a_A s + 3 * op114_n03a_B s := by
  have hmaps : ∀ x ∈ op114_n03a_classes (s + 1), x % 3 ^ (s + 1) ∈ op114_n03a_classes s := by
    intro x hx
    have hx' := (op114_n03a_mem_classes (s + 1) x).1 hx
    exact (op114_n03a_mem_classes s (x % 3 ^ (s + 1))).2
      ⟨Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3)), op114_n03a_prefix s x hs hx'.2⟩
  have hpow : 3 ^ (s + 1 + 1) = 3 * 3 ^ (s + 1) := by
    rw [Nat.mul_comm]
    exact Nat.pow_succ 3 (s + 1)
  have hfiber : ∀ b ∈ op114_n03a_classes s,
      (Finset.filter (fun x => x % 3 ^ (s + 1) = b) (op114_n03a_classes (s + 1))).card =
        ((Finset.range 3).filter
          (fun t => op114_n03a_gateFreeB (b + t * 3 ^ (s + 1)) (s + 1) = true)).card := by
    intro b hb
    have hb' : b < 3 ^ (s + 1) := ((op114_n03a_mem_classes s b).1 hb).1
    have hP : 0 < 3 ^ (s + 1) := Nat.pow_pos (by decide)
    symm
    apply Finset.card_bij (fun t _ => b + t * 3 ^ (s + 1))
    · intro t ht
      have ht' := Finset.mem_filter.1 ht
      have ht3 : t < 3 := Finset.mem_range.1 ht'.1
      refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · refine (op114_n03a_mem_classes (s + 1) _).2 ⟨?_, ?_⟩
        · rw [hpow]
          have hmul : t * 3 ^ (s + 1) ≤ 2 * 3 ^ (s + 1) := Nat.mul_le_mul_right _ (by omega : t ≤ 2)
          omega
        · exact (op114_n03a_gateFreeB_iff _ _).1 ht'.2
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb']
    · intro t₁ ht₁ t₂ ht₂ heq
      have h3 : t₁ * 3 ^ (s + 1) = t₂ * 3 ^ (s + 1) := Nat.add_left_cancel heq
      have h2 : 3 ^ (s + 1) * t₁ = 3 ^ (s + 1) * t₂ := by
        calc 3 ^ (s + 1) * t₁ = t₁ * 3 ^ (s + 1) := Nat.mul_comm _ _
          _ = t₂ * 3 ^ (s + 1) := h3
          _ = 3 ^ (s + 1) * t₂ := Nat.mul_comm _ _
      exact Nat.eq_of_mul_eq_mul_left hP h2
    · intro x hx
      have hx' := Finset.mem_filter.1 hx
      have hxm := (op114_n03a_mem_classes (s + 1) x).1 hx'.1
      rw [hpow] at hxm
      have hm := Nat.div_add_mod x (3 ^ (s + 1))
      rw [Nat.mul_comm] at hm
      have hxdecomp : b + x / 3 ^ (s + 1) * 3 ^ (s + 1) = x := by omega
      refine ⟨x / 3 ^ (s + 1),
        Finset.mem_filter.2 ⟨Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hP).2 hxm.1), ?_⟩, hxdecomp⟩
      show op114_n03a_gateFreeB (b + x / 3 ^ (s + 1) * 3 ^ (s + 1)) (s + 1) = true
      rw [hxdecomp]
      exact (op114_n03a_gateFreeB_iff x (s + 1)).2 hxm.2
  unfold op114_n03a_N
  rw [op114_n03a_A_eq_sum, op114_n03a_B_eq_sum, Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_congr rfl hfiber]
  rw [Finset.sum_congr rfl
    (fun b hb => op114_n03a_fiber_card s b hs ((op114_n03a_mem_classes s b).1 hb).2)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases h : op114_n03a_lcarry b s = 0 ∨ op114_n03a_lcarry b s = 3 <;> simp [h]

/-- THE COUNT BOUNDS: the number of gate-free classes at least doubles and at most triples at each scale. -/
-- LABEL: NEW (op114_n03a_count + op114_n03a_partition)
theorem op114_n03a_count_bounds (s : Nat) (hs : 1 ≤ s) :
    2 * op114_n03a_N s ≤ op114_n03a_N (s + 1) ∧ op114_n03a_N (s + 1) ≤ 3 * op114_n03a_N s := by
  rw [op114_n03a_count s hs]
  have hpart := op114_n03a_partition s
  omega

/-- The other form of the count law: `N (s + 1) = 3 * N s - A s` (exactly the `A` classes lose one lift). -/
-- LABEL: NEW (op114_n03a_count + op114_n03a_partition)
theorem op114_n03a_count_lost (s : Nat) (hs : 1 ≤ s) :
    op114_n03a_N (s + 1) = 3 * op114_n03a_N s - op114_n03a_A s := by
  rw [op114_n03a_count s hs]
  have hpart := op114_n03a_partition s
  omega

/-! ## §5 The link to the Omega vocabulary -/

/-- UNIFORM CHARTS: inside the first block the parent pair of the Omega orbit is the plain digit and the plain
carry of the linear odometer `m * c s` (the bridge seed vanishes once `4 * c s < 3^k`).  Ingredients: R6
`op114_r6_first_block_digit`, `op114_r6_first_block_carry`. -/
-- LABEL: RESTATEMENT of N4 `op114_n4_uniform_pair` (re-derived from R6; N4 is not imported)
theorem op114_n03a_aux_uniform_pair (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hk : 4 * c s < 3 ^ k) :
    (gstOmega s k m j).parentDigit = gstDigit (m * c s) j ∧
      (gstOmega s k m j).parentCarry = gstCarry (m * c s) j := by
  have hclt : c s < 3 ^ k := by omega
  rw [op114_r6_first_block_digit s k m j hs hj, op114_r6_first_block_carry s k m j hs hj,
    Nat.div_eq_of_lt hclt, Nat.mod_eq_of_lt hclt, Nat.div_eq_of_lt hk, Nat.zero_add]
  constructor
  · rfl
  · simp only [gstAffineMulCarry, gstCarry, Nat.zero_add]

/-- UNIFORM CHARTS READ THE GATE-FREE TREE.  For a chart `(s, k, m)` with `4 * c s < 3^k`, the first block of the
Omega parent orbit is bad at every index `0..s` exactly when the class `m mod 3^(s+1)` is gate-free at scale `s`.
Ingredients: the uniform pair above, `gst_omega_gate_polynomial_zero_iff` (L6943), R6 `op114_r6_badPrefix_iff`,
the class congruence. -/
-- LABEL: NEW (op114_n03a_aux_uniform_pair + the gate polynomial + `op114_n03a_gateFree_mod`)
theorem op114_n03a_uniform_bad_prefix_iff (s k m : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) :
    GSTOmegaBadPrefix s k m (s + 1) ↔ op114_n03a_gateFree (m % 3 ^ (s + 1)) s := by
  rw [op114_r6_badPrefix_iff]
  constructor
  · intro h p hp hg
    have hg' : op114_n03a_gate (m * c s) p :=
      (op114_n03a_gate_congr _ _ p
        (op114_n03a_aux_residue_lower _ _ s p hp (op114_n03a_aux_odom_mod m s))).1 hg
    have hzero : GSTOmegaGatePolynomial (gstOmega s k m p) = 0 := by
      rw [gst_omega_gate_polynomial_zero_iff]
      obtain ⟨hd, hC⟩ := op114_n03a_aux_uniform_pair s k m p hs hp hk
      rw [hd, hC]
      exact hg'
    exact h p (by omega) hzero
  · intro h j hj hzero
    have hj' : j ≤ s := by omega
    have hgate := (gst_omega_gate_polynomial_zero_iff (gstOmega s k m j)).1 hzero
    obtain ⟨hd, hC⟩ := op114_n03a_aux_uniform_pair s k m j hs hj' hk
    rw [hd, hC] at hgate
    exact h j hj'
      ((op114_n03a_gate_congr _ _ j
        (op114_n03a_aux_residue_lower _ _ s j hj' (op114_n03a_aux_odom_mod m s))).2 hgate)

/-- A CLASS THAT IS NOT GATE-FREE CLOSES ITS PARENT.  For a uniform chart `(s, k, m)` with `4 * c s < 3^k`: if the
class of `m` at scale `s` has a gate in its first block, the parent world `gstNavigationConstant s (1 + 3^k m)` has a
Navigation witness — a Happy Gate at an index `≤ s`.  Ingredients: the theorem above, `gst_omega_gate_zero_closes_parent`
(L6973). -/
-- LABEL: NEW (op114_n03a_uniform_bad_prefix_iff + gst_omega_gate_zero_closes_parent)
theorem op114_n03a_not_gateFree_closes_parent (s k m : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k)
    (h : ¬ op114_n03a_gateFree (m % 3 ^ (s + 1)) s) :
    GSTNavigationWitness (gstNavigationConstant s (1 + 3 ^ k * m)) := by
  have hbad : ¬ GSTOmegaBadPrefix s k m (s + 1) :=
    fun hb => h ((op114_n03a_uniform_bad_prefix_iff s k m hs hk).1 hb)
  apply gst_omega_gate_zero_closes_parent s k m hs
  by_contra hnone
  apply hbad
  rw [op114_r6_badPrefix_iff]
  intro j hj
  by_contra hzero
  exact hnone ⟨j, hzero⟩

/-! ## §6 The gate socket (unproved input) -/

/-- THE GATE SOCKET (unproved input, never proved here): every unit `u` (`1 ≤ u`, `3 ∤ u`) leaves the gate-free tree —
some scale `s ≥ 1` has a gate in the first block of the class of `u`.  Calculation: among the 486 units `u < 3^6` the
first such scale is 1 for 243 units, 2 for 54, 3 for 27, 4 for 30, 5 for 22, 6 for 20, 7 for 17, 8 for 12, and 61
units (7, 28, 52, 58, 70, 97, 100, 109, 133, 139, 151, 163, 166, 178, 208, 220, 235, 238, 265, 271, 286, 298, 301,
313, 328, 346, 355, 367, 370, 376, 394, 397, 403, 406, 436, 457, 466, 514, 529, 541, 544, 556, 565, 568, 574, 583,
610, 613, 622, 625, 637, 649, 655, 664, 667, 670, 679, 691, 700, 706, 724) have none up to scale 8. -/
-- LABEL: NEW (statement only; NOT proved)
def op114_n03a_gate_socket : Prop :=
  ∀ u : Nat, 1 ≤ u → u % 3 ≠ 0 → ∃ s : Nat, 1 ≤ s ∧ ¬ op114_n03a_gateFree (u % 3 ^ (s + 1)) s

/-- WHAT THE SOCKET WOULD GIVE: under the socket, for every unit `u` there is a scale at which every uniform chart of
origin `1 + 3^k u` closes (the parent world has a Navigation witness).  The socket is a hypothesis; nothing here
proves it. -/
-- LABEL: NEW (op114_n03a_not_gateFree_closes_parent under the hypothesis of the socket)
theorem op114_n03a_socket_closes_uniform (hsock : op114_n03a_gate_socket) (u : Nat) (h1 : 1 ≤ u) (h3 : u % 3 ≠ 0) :
    ∃ s : Nat, 1 ≤ s ∧
      ∀ k : Nat, 4 * c s < 3 ^ k → GSTNavigationWitness (gstNavigationConstant s (1 + 3 ^ k * u)) := by
  obtain ⟨s, hs1, hnot⟩ := hsock u h1 h3
  exact ⟨s, hs1, fun k hk => op114_n03a_not_gateFree_closes_parent s k u hs1 hk hnot⟩

/-! ## §7 The digit-free tree -/

/-- A class `r` is DIGIT-FREE at scale `s` when its odometer `r * c s` has no digit two at rows `0..s` (the digit
tree — a smaller tree than the gate-free tree). -/
-- LABEL: NEW (definitional)
def op114_n03a_digitFree (r s : Nat) : Prop := ∀ p ≤ s, gstDigit (r * c s) p ≠ 2

/-- Digit-free classes are gate-free classes. -/
-- LABEL: NEW (definitional)
theorem op114_n03a_digitFree_imp_gateFree (r s : Nat) (h : op114_n03a_digitFree r s) :
    op114_n03a_gateFree r s := by
  intro p hp hgd
  exact h p hp hgd.1

/-- THE LIFT LAW OF THE DIGIT TREE: exactly two lifts.  If `r` is digit-free at scale `s ≥ 1`, the lift
`r + t * 3^(s+1)` is digit-free at scale `s + 1` exactly when `(head r s + t) % 3 ≠ 2`. -/
-- LABEL: NEW (op114_n03a_lift_rows / op114_n03a_lift_digit read on digits)
theorem op114_n03a_digitFree_lift (s r t : Nat) (hs : 1 ≤ s) (h : op114_n03a_digitFree r s) :
    op114_n03a_digitFree (r + t * 3 ^ (s + 1)) (s + 1) ↔ (op114_n03a_head r s + t) % 3 ≠ 2 := by
  constructor
  · intro hd hcon
    exact hd (s + 1) (Nat.le_refl _) (by rw [op114_n03a_lift_digit s r t]; exact hcon)
  · intro hne p hp hd
    rcases Nat.lt_or_ge p (s + 1) with hlt | hge
    · obtain ⟨hdr, _⟩ := op114_n03a_lift_rows s r t p hs (by omega)
      exact h p (by omega) (by rw [← hdr]; exact hd)
    · have hpe : p = s + 1 := by omega
      subst hpe
      apply hne
      rw [op114_n03a_lift_digit s r t] at hd
      exact hd

/-- GATE-FREE DOES NOT IMPLY DIGIT-FREE: class 1 at scale 1 is gate-free (`7 = 21₃`: digit two at row 1 with carry
1, an ALT- cell, no gate at rows 0 and 1) and not digit-free (kernel numerals). -/
-- LABEL: NEW (kernel numerals: `c 1 = 7`)
theorem op114_n03a_gateFree_not_digitFree : op114_n03a_gateFree 1 1 ∧ ¬ op114_n03a_digitFree 1 1 := by
  refine ⟨?_, ?_⟩
  · exact (op114_n03a_gateFreeB_iff 1 1).1 (by decide)
  · intro h
    have h2 : gstDigit (1 * c 1) 1 = 2 := by decide
    exact h 1 (by omega) h2

#print axioms op114_n03a_gateB_iff
#print axioms op114_n03a_gateFreeB_iff
#print axioms op114_n03a_mem_classes
#print axioms op114_n03a_tower_eq_spine
#print axioms op114_n03a_c_succ_unit
#print axioms op114_n03a_c_succ_stable
#print axioms op114_n03a_cell_congr
#print axioms op114_n03a_aux_residue_lower
#print axioms op114_n03a_world_cell
#print axioms op114_n03a_world_gate_iff
#print axioms op114_n03a_gateFree_iff_world
#print axioms op114_n03a_gate_congr
#print axioms op114_n03a_aux_odom_mod
#print axioms op114_n03a_gateFree_mod
#print axioms op114_n03a_lift_residue
#print axioms op114_n03a_aux_lift_div
#print axioms op114_n03a_lift_digit
#print axioms op114_n03a_lift_carry
#print axioms op114_n03a_lift_rows
#print axioms op114_n03a_lift_iff
#print axioms op114_n03a_fiber_card
#print axioms op114_n03a_two_lifts
#print axioms op114_n03a_lift_exists
#print axioms op114_n03a_prefix
#print axioms op114_n03a_lift_decomp
#print axioms op114_n03a_classes_one
#print axioms op114_n03a_classes_two
#print axioms op114_n03a_N_one
#print axioms op114_n03a_N_two
#print axioms op114_n03a_A_one
#print axioms op114_n03a_B_one
#print axioms op114_n03a_A_eq_sum
#print axioms op114_n03a_B_eq_sum
#print axioms op114_n03a_partition
#print axioms op114_n03a_count
#print axioms op114_n03a_count_bounds
#print axioms op114_n03a_count_lost
#print axioms op114_n03a_aux_uniform_pair
#print axioms op114_n03a_uniform_bad_prefix_iff
#print axioms op114_n03a_not_gateFree_closes_parent
#print axioms op114_n03a_socket_closes_uniform
#print axioms op114_n03a_digitFree_imp_gateFree
#print axioms op114_n03a_digitFree_lift
#print axioms op114_n03a_gateFree_not_digitFree
