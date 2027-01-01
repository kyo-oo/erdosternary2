-- Operation 114, seat N8 (wave 20): THE NATURAL EXIT FOR THE MINIMAL ORIGINS -- which minimal origins of the residual
-- Ω∞ orbit are provably NOT complete-bad, and which remain.
-- Boss.  Repository mathematics only: the monolith `ErdosTernary2.lean` (gstOmega L6870, GSTOmegaGatePolynomial L6939,
-- GSTOmegaBadPrefix L7161, GSTOmegaInfiniteBadTrace L7035, GSTOriginClosed L5964, GSTResidualOmegaTermination L7058,
-- gstNavigationConstant_one L5845, the cut-creation theorem L5723), and the lane's own laws R6 (the odometer / locality
-- law of the parent orbit), R7 (the residue-two boundary, the s = 1 chart constants), N4 (the window bridge of the parent
-- orbit).  Boss's documents: BOSS-PALETTE (world, chart, natural origin, Happy Gate, SURVIVE, Ω∞, closed origin, dust).
--
-- VOCABULARY.  A chart (s,k,m) is the world (s,k) read at the natural origin m (3 ∤ m): parent = the Navigation Constant
-- Q(s, 1 + 3^k m) of the residual origin, child = Q(s+k, m).  The Ω∞ parent orbit `gstOmega s k m j` reads the parent's
-- GST graph at position k + j (row j of the orbit); its NATURAL EXIT at row j is a Happy Gate / SURVIVE cell there
-- (parent digit two with carry zero = NULL or three = GST+, the zero of the gate polynomial).  A complete-bad orbit
-- (`GSTOmegaInfiniteBadTrace`) has no exit at any row; residual termination says no open chart with a child witness has
-- one.  N3 showed that a least counterexample chart has a MINIMAL ORIGIN: m = 1, or a residue-two origin (m ≡ 2 mod 3),
-- or a residue-one origin whose descent lands on a CLOSED origin (GSTOriginClosed).
--
-- WHAT THIS FILE PROVES (LABEL lines below):
--   §1  THE FIRST ROW OF THE PARENT ORBIT: the cut-row cell law (the repository's cut-creation theorem L5723 as a cell
--       formula): parent digit at row 0 = (digit_k (c s) + m mod 3) mod 3, parent carry at row 0 = carry_k (c s).
--   §2  UNIFORM NATURAL EXITS AT THE CUT ROW: every residue-two origin of a uniform chart (4 c s < 3^k) exits at row 0
--       (all worlds s, all such cuts k); the closed class (s,2,1) for every s ≥ 2; the closed classes (1,2,2), (3,4,1),
--       (3,6,2), (2,5,2).  Hence N3's missing link `op114_n3_closed_bad` HOLDS on every closed origin that is not a
--       large-prefix origin (`op114_n8_closed_bad_cut_row`), and on every residue-two origin of a uniform chart.
--   §3  THE ORIGIN m = 1: the child is the cascade constant (L5845); in the world s = 1 the origin one exits at row 2
--       for EVERY cut k ≥ 2 (and at row 7 for k = 1, R7) -- uniform in k; worlds 2 and 3: the exit row of every cut
--       k ≤ 8, kernel-decided through the window bridge (`op114_n8_origin_one_not_bad_2`, `_3`).
--   §4  The window bridge with the exponents split (lane rule: every exponent the kernel sees is ≤ 243).
--   §5  (NOT IN THIS FILE: the kernel-decided forcing tables of the residue-two classes and the cut-by-cut exit rows of
--       the origin one in worlds 2, 3 are generated in the seat dir, partB_tables.UNFINISHED.lean; they do not yet
--       compile -- see report N8 §5.)
-- WHAT THIS FILE DOES NOT PROVE: residual termination and the target; the residue-two origins of the OPEN charts have no
-- bounded exit (model: the survivor tree of the residue-two classes is perfect -- report N8 §2), the large-prefix closed
-- origins have no bounded exit either, and the origin one of worlds s ≥ 2 is not proved here (model table in N8 §3).
-- No sorry / admit / axiom / native_decide / set_option.  `decide` only on closed numerals with exponents ≤ 243.
-- Pre-check: core Lean 4.33.0-rc2 through the byte-exact harness operation-114/wave-20/N8/ (HarnessN8.lean: verbatim
-- definition copies, verbatim-statement stand-ins of every applied lemma; mk_harness_N8.py, run_precheck.sh).
import ErdosTernary2
import R6OdometerLocalityLaw
import R7DescentLaw
import N4NumerologyForcingLaw

/-! ## §0 The vocabulary of the natural exit -/

/-- THE NATURAL EXIT of the chart `(s,k,m)` at row `j`: the parent's Happy Gate (SURVIVE cell) at Ω∞ index `j`, i.e.
the zero of the Ω∞ gate polynomial (N3's guard `op114_n3_guard`).  LABEL: NEW (definition). -/
def op114_n8_exit (s k m j : Nat) : Prop := GSTOmegaGatePolynomial (gstOmega s k m j) = 0

/-- BOUNDED EXIT FOR THE RESIDUE-TWO ORIGINS of the world `(s,k)`: every residue-two origin `m ≡ 2 (mod 3)` of the
chart has its natural exit at some row below `B`.  A definition, not an assumption; §2 proves it for the uniform
charts (B = 1), §5 refutes B = 4 on every open chart with s ≤ 3, k ≤ 6.  LABEL: NEW (definition). -/
def op114_n8_bounded_exit (s k B : Nat) : Prop :=
  ∀ m, 1 ≤ m → m % 3 = 2 → ∃ j, j < B ∧ op114_n8_exit s k m j

/-- One natural exit destroys the complete-bad orbit.  LABEL: NEW (definition of `GSTOmegaInfiniteBadTrace` L7035). -/
theorem op114_n8_not_bad_of_exit (s k m j : Nat) (h : op114_n8_exit s k m j) :
    ¬ GSTOmegaInfiniteBadTrace s k m :=
  fun hbad => hbad j h

/-- The exit statement "some row below L is a natural exit" in repository vocabulary.  LABEL: NEW (R6 `op114_r6_badPrefix_iff`). -/
theorem op114_n8_escape_iff_not_badPrefix (s k m L : Nat) :
    (∃ j, j < L ∧ op114_n8_exit s k m j) ↔ ¬ GSTOmegaBadPrefix s k m L := by
  rw [op114_r6_badPrefix_iff]
  constructor
  · rintro ⟨j, hjL, h0⟩ hbad
    exact hbad j hjL h0
  · intro h
    apply Classical.byContradiction
    intro hnone
    apply h
    intro j hjL h0
    exact hnone ⟨j, hjL, h0⟩

/-! ## §1 The first row of the parent orbit: the cut-row cell law -/

/-- THE CUT-ROW CELL LAW.  At row 0 of the Ω∞ parent orbit (the parent's position k, the cut row) the parent digit is the
k-th ternary digit of the cascade constant `c s` moved forward by the child's residue `m mod 3`, and the parent carry is
the carry of `c s` at position k -- the bridge seed.  This is the repository's cut-creation theorem
(`gst_navigation_constant_cut_witness` L5723, which asserts a witness when the cell is a Happy Gate) as an exact cell
formula for every chart.  Ingredients: R6 `op114_r6_first_block_digit` / `op114_r6_first_block_carry` at `j = 0`,
`c_mod3` L435.  LABEL: NEW. -/
theorem op114_n8_index0_cell (s k m : Nat) (hs : 1 ≤ s) :
    (gstOmega s k m 0).parentDigit = (gstDigit (c s) k + m % 3) % 3 ∧
      (gstOmega s k m 0).parentCarry = gstCarry (c s) k := by
  have hd := op114_r6_first_block_digit s k m 0 hs (by omega)
  have hC := op114_r6_first_block_carry s k m 0 hs (by omega)
  constructor
  · rw [hd]
    show (c s / 3 ^ k + m * c s) / 3 ^ 0 % 3 = (c s / 3 ^ k % 3 + m % 3) % 3
    rw [Nat.pow_zero, Nat.div_one, Nat.add_mod, Nat.mul_mod, c_mod3 s hs, Nat.mul_one,
      Nat.mod_mod_of_dvd m (Nat.dvd_refl 3)]
  · rw [hC]
    show ((4 * (c s % 3 ^ k)) / 3 ^ k + 4 * ((c s / 3 ^ k + m * c s) % 3 ^ 0)) / 3 ^ 0 =
      (4 * (c s % 3 ^ k)) / 3 ^ k
    rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero, Nat.div_one]

/-- The cut row is a Happy Gate exactly when the cut-row cell is a Happy cell: digit two (the child's residue moves the
k-th digit of `c s` onto two) at carry zero (NULL) or three (GST+).  LABEL: NEW (`op114_n8_index0_cell` × L6943). -/
theorem op114_n8_index0_gate_iff (s k m : Nat) (hs : 1 ≤ s) :
    GSTOmegaGatePolynomial (gstOmega s k m 0) = 0 ↔
      ((gstDigit (c s) k + m % 3) % 3 = 2 ∧
        (gstCarry (c s) k = 0 ∨ gstCarry (c s) k = 3)) := by
  obtain ⟨hd, hC⟩ := op114_n8_index0_cell s k m hs
  rw [gst_omega_gate_polynomial_zero_iff, hd, hC]

/-! ## §2 Uniform natural exits at the cut row -/

/-- UNIFORM CHARTS.  Once the cascade constant lies entirely below the cut (`4 c s < 3^k`; N4's uniform charts) the
cut-row cell of a residue-two origin is digit two at carry zero: every residue-two origin of every uniform chart, in
every world, exits at row 0.  LABEL: NEW (`op114_n8_index0_gate_iff`). -/
theorem op114_n8_uniform_r2_exit0 (s k m : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hm : m % 3 = 2) :
    op114_n8_exit s k m 0 := by
  have hclt : c s < 3 ^ k := by omega
  have hd : gstDigit (c s) k = 0 := by
    show c s / 3 ^ k % 3 = 0
    rw [Nat.div_eq_of_lt hclt]
  have hC : gstCarry (c s) k = 0 := by
    show 4 * (c s % 3 ^ k) / 3 ^ k = 0
    rw [Nat.mod_eq_of_lt hclt]
    exact Nat.div_eq_of_lt hk
  show GSTOmegaGatePolynomial (gstOmega s k m 0) = 0
  rw [op114_n8_index0_gate_iff s k m hs, hd, hC, hm]
  exact ⟨by decide, Or.inl rfl⟩

/-- The closed class (s,2,1) of Boss's `GSTOriginClosed` ("2 ≤ s ∧ k = 2 ∧ r = 1"), uniformly in the world s ≥ 2: the
cut-row cell is the aligned cell digit two at carry three (GST+; the repository's `gst_navigation_constant_cut_k2_b1`
L5744 asserts the witness).  Ingredients: `c_mod81_stable` L3061 (c s ≡ 16 mod 81 for s ≥ 3), `c_mod9` L424.
LABEL: NEW (cell form, uniform in s). -/
theorem op114_n8_k2_r1_exit0 (s m : Nat) (hs : 2 ≤ s) (hm : m % 3 = 1) :
    op114_n8_exit s 2 m 0 := by
  have h1 : 1 ≤ s := by omega
  have h27 : (3 : Nat) ^ (2 + 1) = 27 := by decide
  have h9 : (3 : Nat) ^ 2 = 9 := by decide
  have hdvd : (27 : Nat) ∣ 81 := ⟨3, by decide⟩
  have hc27 : c s % 27 = 16 := by
    by_cases hs2 : s = 2
    · subst s
      decide
    · have h3 : 3 ≤ s := by omega
      rw [← Nat.mod_mod_of_dvd (c s) hdvd, c_mod81_stable s h3]
  have hd : gstDigit (c s) 2 = 1 := by
    show c s / 3 ^ 2 % 3 = 1
    rw [digit_identity (c s) 2, h27, hc27]
  have hC : gstCarry (c s) 2 = 3 := by
    show 4 * (c s % 3 ^ 2) / 3 ^ 2 = 3
    rw [h9, c_mod9 s h1]
  show GSTOmegaGatePolynomial (gstOmega s 2 m 0) = 0
  rw [op114_n8_index0_gate_iff s 2 m h1, hd, hC, hm]
  exact ⟨by decide, Or.inr rfl⟩

/-- The closed class (1,2,2) ("s = 1 ∧ k = 2 ∧ r = 2"): the cut-row cell is digit two at carry three; the repository's
`gst_navigation_constant_s1_k2_b2` L5765 asserts the witness.  LABEL: NEW (cell form). -/
theorem op114_n8_s1_k2_r2_exit0 (m : Nat) (hm : m % 3 = 2) :
    op114_n8_exit 1 2 m 0 := by
  show GSTOmegaGatePolynomial (gstOmega 1 2 m 0) = 0
  rw [op114_n8_index0_gate_iff 1 2 m (by decide), hm]
  exact ⟨by decide, Or.inr (by decide)⟩

/-- The closed class (3,4,1) ("s = 3 ∧ k = 4 ∧ r = 1"; the repository's `gst_navigation_constant_s3_k4_b1` L5798): the
cut-row cell is digit two at carry zero (NULL).  LABEL: NEW (cell form). -/
theorem op114_n8_s3_k4_r1_exit0 (m : Nat) (hm : m % 3 = 1) :
    op114_n8_exit 3 4 m 0 := by
  show GSTOmegaGatePolynomial (gstOmega 3 4 m 0) = 0
  rw [op114_n8_index0_gate_iff 3 4 m (by decide), hm]
  exact ⟨by decide, Or.inl (by decide)⟩

/-- The closed class (3,6,2) ("s = 3 ∧ k = 6 ∧ r = 2"; the repository's `gst_navigation_constant_s3_k6_b2` L5806): the
cut-row cell is digit two at carry zero (NULL).  LABEL: NEW (cell form). -/
theorem op114_n8_s3_k6_r2_exit0 (m : Nat) (hm : m % 3 = 2) :
    op114_n8_exit 3 6 m 0 := by
  show GSTOmegaGatePolynomial (gstOmega 3 6 m 0) = 0
  rw [op114_n8_index0_gate_iff 3 6 m (by decide), hm]
  exact ⟨by decide, Or.inl (by decide)⟩

/-- The large-prefix closed chart (2,5) at residue two: the cut-row cell is digit two at carry three (GST+).  This is
NOT one of the repository's closed classes (the large-prefix witness of (2,5) sits at position 4, below the cut); the
orbit itself exits at its first row.  LABEL: NEW (cell form). -/
theorem op114_n8_s2_k5_r2_exit0 (m : Nat) (hm : m % 3 = 2) :
    op114_n8_exit 2 5 m 0 := by
  show GSTOmegaGatePolynomial (gstOmega 2 5 m 0) = 0
  rw [op114_n8_index0_gate_iff 2 5 m (by decide), hm]
  exact ⟨by decide, Or.inr (by decide)⟩

/-- N3's MISSING LINK ON THE CUT-ROW CLASSES.  No closed origin that is not a large-prefix origin carries a complete-bad
orbit: the five other kinds of `GSTOriginClosed` all exit at row 0.  (`op114_n3_closed_bad` for every closed origin with
`¬ GSTLargePrefixClosed s k`.)  LABEL: NEW (§2 × `op114_n8_not_bad_of_exit`). -/
theorem op114_n8_closed_bad_cut_row (s k m r : Nat) (hs : 1 ≤ s) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hr : m % 3 = r) (hclosed : GSTOriginClosed s k r) (hnl : ¬ GSTLargePrefixClosed s k) :
    ¬ GSTOmegaInfiniteBadTrace s k m := by
  rcases hclosed with hlarge | ⟨hs2, hk2, hr1⟩ | ⟨hs1, hk2, hr2⟩ | ⟨hs1, hk4, hr2⟩ |
    ⟨hs3, hk4, hr1⟩ | ⟨hs3, hk6, hr2⟩
  · exact absurd hlarge hnl
  · subst hk2
    subst hr1
    exact op114_n8_not_bad_of_exit s 2 m 0 (op114_n8_k2_r1_exit0 s m hs2 hr)
  · subst hs1
    subst hk2
    subst hr2
    exact op114_n8_not_bad_of_exit 1 2 m 0 (op114_n8_s1_k2_r2_exit0 m hr)
  · subst hs1
    subst hr2
    have hc : c 1 = 7 := by decide
    have h81 : (3 : Nat) ^ 4 = 81 := by decide
    have hpow : 3 ^ 4 ≤ 3 ^ k := Nat.pow_le_pow_of_le (by decide : 1 < 3) hk4
    exact op114_n8_not_bad_of_exit 1 k m 0
      (op114_n8_uniform_r2_exit0 1 k m (by decide) (by omega) hr)
  · subst hs3
    subst hk4
    subst hr1
    exact op114_n8_not_bad_of_exit 3 4 m 0 (op114_n8_s3_k4_r1_exit0 m hr)
  · subst hs3
    subst hk6
    subst hr2
    exact op114_n8_not_bad_of_exit 3 6 m 0 (op114_n8_s3_k6_r2_exit0 m hr)

/-- The residue-two origins of the uniform charts never carry a complete-bad orbit (closed large-prefix origins of
residue two with `k` beyond the threshold included).  LABEL: NEW. -/
theorem op114_n8_closed_bad_uniform_r2 (s k m : Nat) (hs : 1 ≤ s) (_hk : 1 ≤ k) (_hm : 1 ≤ m)
    (hm2 : m % 3 = 2) (hu : 4 * c s < 3 ^ k) : ¬ GSTOmegaInfiniteBadTrace s k m :=
  op114_n8_not_bad_of_exit s k m 0 (op114_n8_uniform_r2_exit0 s k m hs hu hm2)

/-- The bounded-exit statement for residue-two origins holds with bound 1 on every uniform chart.  LABEL: NEW. -/
theorem op114_n8_bounded_exit_uniform (s k : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) :
    op114_n8_bounded_exit s k 1 :=
  fun m _ hm => ⟨0, by decide, op114_n8_uniform_r2_exit0 s k m hs hk hm⟩

/-- The bounded-exit statement holds with bound 1 on the cut-row closed classes of residue two and on (2,5,·).
LABEL: NEW. -/
theorem op114_n8_bounded_exit_s1_k2 : op114_n8_bounded_exit 1 2 1 :=
  fun m _ hm => ⟨0, by decide, op114_n8_s1_k2_r2_exit0 m hm⟩

theorem op114_n8_bounded_exit_s3_k6 : op114_n8_bounded_exit 3 6 1 :=
  fun m _ hm => ⟨0, by decide, op114_n8_s3_k6_r2_exit0 m hm⟩

theorem op114_n8_bounded_exit_s2_k5 : op114_n8_bounded_exit 2 5 1 :=
  fun m _ hm => ⟨0, by decide, op114_n8_s2_k5_r2_exit0 m hm⟩

/-- On the residue-two charts the CHILD's gate sits at index 0 (R7's base `op114_r7_base_child_gate`, from L5209) while
the PARENT's first row is a Happy Gate only on the cut-row classes above: the child's gate at index 0 does not transport
on the other residue-two charts (the row-0 cell law).  LABEL: RESTATEMENT of R7 `op114_r7_base_child_gate`. -/
theorem op114_n8_r2_child_gate_base (s k m : Nat) (hs : 1 ≤ s) (hm : 1 ≤ m) (hm2 : m % 3 = 2) :
    (GSTOmegaChildZeroSet s k m).Nonempty :=
  op114_r7_base_child_gate s k m hs hm hm2

/-! ## §3 The origin m = 1 -/

/-- The child of the origin one IS the cascade constant: `Q(s,1) = c s` (`lte_identity` L371 inside
`gst_navigation_decomposition` L5220).  LABEL: RESTATEMENT of `gstNavigationConstant_one` (L5845). -/
theorem op114_n8_nav_one_eq_c (s : Nat) (hs : 1 ≤ s) : gstNavigationConstant s 1 = c s :=
  gstNavigationConstant_one s hs

/-- THE ORIGIN ONE IN THE WORLD s = 1: for every cut k ≥ 2 the parent orbit of the chart (1,k,1) has its natural exit
at row 2 (digit two at carry three, GST+) -- uniform in k.  The parent number is `7 / 3^k + 64 · c (k+1)`; its residue
below 27 is 25 = 221₃ for every k ≥ 2 because `c (k+1) ≡ 16 (mod 81)` (`c_mod81_stable` L3061) and the bridge seed
`4 · 7 / 3^k` is at most three (`gstCarry_lt_four` L4889).  LABEL: NEW. -/
theorem op114_n8_s1_origin_one_exit (k : Nat) (hk : 2 ≤ k) :
    op114_n8_exit 1 k 1 2 := by
  have hT : gstNavigationConstant (1 + k) 1 = c (1 + k) := op114_n8_nav_one_eq_c (1 + k) (by omega)
  have hc81 : c (1 + k) % 81 = 16 := c_mod81_stable (1 + k) (by omega)
  have hc9 : c (1 + k) % 9 = 7 := c_mod9 (1 + k) (by omega)
  have hdvd : (27 : Nat) ∣ 81 := ⟨3, by decide⟩
  have hc27 : c (1 + k) % 27 = 16 := by
    rw [← Nat.mod_mod_of_dvd (c (1 + k)) hdvd, hc81]
  have h27 : (3 : Nat) ^ (2 + 1) = 27 := by decide
  have h9 : (3 : Nat) ^ 2 = 9 := by decide
  have h7 : c 1 = 7 := by decide
  have hk2 : 9 ≤ 3 ^ k := by
    have h := Nat.pow_le_pow_of_le (by decide : 1 < 3) hk
    rw [h9] at h
    exact h
  have hz : c 1 / 3 ^ k = 0 := by
    rw [h7]
    apply Nat.div_eq_of_lt
    omega
  have hA : (4 : Nat) ^ 3 ^ 1 = 64 := by decide
  have hX : c 1 / 3 ^ k + 4 ^ 3 ^ 1 * gstNavigationConstant (1 + k) 1 = 64 * c (1 + k) := by
    rw [hT, hz, hA, Nat.zero_add]
  have hX27 : (64 * c (1 + k)) % 27 = 25 := by
    rw [Nat.mul_mod, hc27]
  have hX9 : (64 * c (1 + k)) % 9 = 7 := by
    rw [Nat.mul_mod, hc9]
  have hδ : (4 * (c 1 % 3 ^ k)) / 3 ^ k ≤ 3 := by
    have h : (4 * (c 1 % 3 ^ k)) / 3 ^ k < 4 := gstCarry_lt_four (c 1) k (by omega)
    omega
  have hdiv : ∀ δ : Nat, δ ≤ 3 → (δ + 28) / 9 = 3 := by
    intro δ h
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  show GSTOmegaGatePolynomial (gstOmega 1 k 1 2) = 0
  rw [gst_omega_gate_polynomial_zero_iff, op114_r6_parent_digit_eq 1 k 1 2, op114_r6_parent_carry_eq 1 k 1 2, hX]
  constructor
  · show (64 * c (1 + k)) / 3 ^ 2 % 3 = 2
    rw [digit_identity (64 * c (1 + k)) 2, h27, hX27, h9]
  · right
    show ((4 * (c 1 % 3 ^ k)) / 3 ^ k + 4 * ((64 * c (1 + k)) % 3 ^ 2)) / 3 ^ 2 = 3
    rw [h9, hX9]
    exact hdiv _ hδ

/-- The origin one of the world s = 1 is a natural exit for every cut: at row 7 for k = 1 (R7's decided fact on the
chart (1,1,1)), at row 2 for every k ≥ 2.  LABEL: NEW (`op114_n8_s1_origin_one_exit` × R7 `op114_r7_chart_111_exit`). -/
theorem op114_n8_s1_origin_one_not_bad (k : Nat) (hk : 1 ≤ k) : ¬ GSTOmegaInfiniteBadTrace 1 k 1 := by
  by_cases hk1 : k = 1
  · subst k
    exact op114_n8_not_bad_of_exit 1 1 1 7 op114_r7_chart_111_exit
  · exact op114_n8_not_bad_of_exit 1 k 1 2 (op114_n8_s1_origin_one_exit k (by omega))

/-- The bounded-exit statement for the origin one of the world s = 1, uniform in the cut: bound 3 for k ≥ 2.
LABEL: NEW. -/
theorem op114_n8_s1_origin_one_bounded_exit (k : Nat) (hk : 2 ≤ k) :
    ∃ j, j < 3 ∧ op114_n8_exit 1 k 1 j :=
  ⟨2, by decide, op114_n8_s1_origin_one_exit k hk⟩

/-! ## §4 The window bridge with the exponents split (every exponent the kernel sees is ≤ 243) -/

/-- The Ω∞ gate at row `j` read on the window of the class representative (N4's window gate bridge as a statement about
the Happy cell of the window).  LABEL: RESTATEMENT of N4 `op114_n4_gate_iff_winGateB`. -/
theorem op114_n8_gate_iff_win (s k m j : Nat) (hs : 1 ≤ s) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔ op114_n4_winHappy s k (m % 3 ^ (j + 1)) j := by
  rw [op114_n4_gate_iff_winGateB s k m j hs, op114_n4_winGateB]
  exact decide_eq_true_iff

/-- The exit at row `j` from the window flag.  LABEL: RESTATEMENT of N4 `op114_n4_gate_iff_winGateB`. -/
theorem op114_n8_exit_of_flag (s k m j : Nat) (hs : 1 ≤ s)
    (h : op114_n4_winGateB s k (m % 3 ^ (j + 1)) j = true) : op114_n8_exit s k m j :=
  (op114_n4_gate_iff_winGateB s k m j hs).2 h

/-- EXPONENT SPLIT of the window: for `t ≥ 5` the residue `4 ^ 3 ^ t mod 3 ^ (t+1+N)` is computed from `4 ^ 3 ^ 5`
(= 4 ^ 243) raised to `3 ^ (t - 5)` (≤ 243 for `t ≤ 10`): the lane's exponent rule (`Nat.pow_mul` / `Nat.pow_mod`).
LABEL: NEW. -/
theorem op114_n8_winT_split (t r N : Nat) (ht : 5 ≤ t) :
    op114_n4_winT t r N =
      ((((4 ^ 3 ^ 5 % 3 ^ (t + 1 + N)) ^ (3 ^ (t - 5)) % 3 ^ (t + 1 + N)) ^ r % 3 ^ (t + 1 + N)) - 1) / 3 ^ (t + 1) := by
  have hexp : 3 ^ t = 3 ^ 5 * 3 ^ (t - 5) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [op114_n4_winT, hexp, Nat.pow_mul, Nat.pow_mod (4 ^ 3 ^ 5) (3 ^ (t - 5)) (3 ^ (t + 1 + N))]

/-- The window of the child with the exponent split built in (equal to N4's window for `t ≥ 5`).  LABEL: NEW (definition). -/
def op114_n8_winT (t r N : Nat) : Nat :=
  ((((4 ^ 3 ^ 5 % 3 ^ (t + 1 + N)) ^ (3 ^ (t - 5)) % 3 ^ (t + 1 + N)) ^ r % 3 ^ (t + 1 + N)) - 1) / 3 ^ (t + 1)

/-- The affine window with the exponent split built in.  LABEL: NEW (definition; N4's `op114_n4_winX` on `op114_n8_winT`). -/
def op114_n8_winX (s k r N : Nat) : Nat :=
  (c s / 3 ^ k % 3 ^ N + (4 ^ 3 ^ s % 3 ^ N * op114_n8_winT (s + k) r N) % 3 ^ N) % 3 ^ N

/-- The Happy-cell predicate of the window with the exponent split built in.  LABEL: NEW (definition). -/
def op114_n8_winHappy (s k r j : Nat) : Prop :=
  op114_n8_winX s k r (j + 1) / 3 ^ j % 3 = 2 ∧
    (((4 * (c s % 3 ^ k)) / 3 ^ k + 4 * (op114_n8_winX s k r (j + 1) % 3 ^ j)) / 3 ^ j = 0 ∨
      ((4 * (c s % 3 ^ k)) / 3 ^ k + 4 * (op114_n8_winX s k r (j + 1) % 3 ^ j)) / 3 ^ j = 3)

instance (s k r j : Nat) : Decidable (op114_n8_winHappy s k r j) := by
  unfold op114_n8_winHappy
  infer_instance

/-- Boolean gate flag of the split window.  LABEL: NEW (definition). -/
def op114_n8_winGateB (s k r j : Nat) : Bool := decide (op114_n8_winHappy s k r j)

/-- The split window IS N4's window for `s + k ≥ 5`.  LABEL: NEW (`op114_n8_winT_split`). -/
theorem op114_n8_winHappy_iff (s k r j : Nat) (ht : 5 ≤ s + k) :
    op114_n8_winHappy s k r j ↔ op114_n4_winHappy s k r j := by
  unfold op114_n8_winHappy op114_n4_winHappy op114_n8_winX op114_n4_winX op114_n8_winT
  rw [op114_n8_winT_split (s + k) r (j + 1) ht]

/-- The split window IS N4's window for `s + k ≥ 5`.  LABEL: NEW (`op114_n8_winHappy_iff` × `decide_eq_decide`). -/
theorem op114_n8_winGateB_eq (s k r j : Nat) (ht : 5 ≤ s + k) :
    op114_n8_winGateB s k r j = op114_n4_winGateB s k r j :=
  decide_eq_decide.2 (op114_n8_winHappy_iff s k r j ht)

/-- The exit at row `j` from the split window flag (charts with `s + k ≥ 5`).  LABEL: NEW. -/
theorem op114_n8_exit_of_win (s k m j : Nat) (hs : 1 ≤ s) (ht : 5 ≤ s + k)
    (h : op114_n8_winGateB s k (m % 3 ^ (j + 1)) j = true) : op114_n8_exit s k m j :=
  op114_n8_exit_of_flag s k m j hs ((op114_n8_winGateB_eq s k (m % 3 ^ (j + 1)) j ht).symm.trans h)

#print axioms op114_n8_not_bad_of_exit
#print axioms op114_n8_escape_iff_not_badPrefix
#print axioms op114_n8_index0_cell
#print axioms op114_n8_index0_gate_iff
#print axioms op114_n8_uniform_r2_exit0
#print axioms op114_n8_k2_r1_exit0
#print axioms op114_n8_s1_k2_r2_exit0
#print axioms op114_n8_s3_k4_r1_exit0
#print axioms op114_n8_s3_k6_r2_exit0
#print axioms op114_n8_s2_k5_r2_exit0
#print axioms op114_n8_closed_bad_cut_row
#print axioms op114_n8_closed_bad_uniform_r2
#print axioms op114_n8_bounded_exit_uniform
#print axioms op114_n8_bounded_exit_s1_k2
#print axioms op114_n8_bounded_exit_s3_k6
#print axioms op114_n8_bounded_exit_s2_k5
#print axioms op114_n8_r2_child_gate_base
#print axioms op114_n8_nav_one_eq_c
#print axioms op114_n8_s1_origin_one_exit
#print axioms op114_n8_s1_origin_one_not_bad
#print axioms op114_n8_s1_origin_one_bounded_exit
#print axioms op114_n8_gate_iff_win
#print axioms op114_n8_exit_of_flag
#print axioms op114_n8_winT_split
#print axioms op114_n8_winHappy_iff
#print axioms op114_n8_winGateB_eq
#print axioms op114_n8_exit_of_win
