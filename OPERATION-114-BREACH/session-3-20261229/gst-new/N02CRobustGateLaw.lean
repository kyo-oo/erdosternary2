/-
N02CRobustGateLaw.lean — seat N02C (round 2), OPERATION 114.
THEME: the seed-shift law of cells and the robust (GST+) gates of the chart.

Repository mathematics only.  Objects: the monolith `ErdosTernary2.lean` (`gstCarry` L4766, `gstDigit` L4769,
`gstSpaceAt` L4778, `gstNavigationConstant` L5102, `gstAffineMulCarry` L6777, `gstOmega` L6870,
`gst_omega_parent_projection` L6925, `GSTOmegaGatePolynomial` L6939, `c` L255, `lte_identity` L371), the lane's
R6 (`op114_r6_parent_digit_eq`, `op114_r6_parent_carry_eq`, `op114_r6_nav_const_linear_residue`) and R2 §6
(`op114_r2_seeded_gate`, `op114_r2_seeded_reflection`, `op114_r2_carry_zero_at_zero`).  Mathlib is used inside
proofs only (`omega`, `Nat.*` arithmetic lemmas, `decide` on closed numerals).

VOCABULARY.  A CELL of a number `X` at index `j` is the pair (digit, carry) `gstDigit X j`, `gstCarry X j`; a GST+ cell
is digit two with carry three, a NULL cell digit two with carry zero.  The SEEDED carry of a chart `(s, k, m)` is
`gstAffineMulCarry 4 δ X j` with the seed `δ = (4 * (c s % 3^k)) / 3^k = gstCarry (c s) k` and the affine product
`X = c s / 3^k + 4^(3^s) * Q(s+k, m)`; it is the parent carry of the Ω∞ orbit (`gstOmega` L6882).  A WEAK chart is a
chart with `c s < 3^k` (then `c s / 3^k = 0` and `X = 4^(3^s) * Q(s+k, m)`); N4 / N8's uniform charts
(`4 * c s < 3^k`) are the weak charts with seed zero.

DUPLICATE CHECK (searches run with dupcheck.sh on the newest branch `9ec33a27`; nearest statements):
  * `gstAffineMulCarry`        → `mx3_seed_zero_carry` (MX3: seed ZERO only), `my7_seed_carry_eq` (MY7, same),
                                 `gst_seeded_affine_carry_semigroup`, `gst_affine_mul_carry_forward` (L6812),
                                 `op114_pz_affine_carry_eq` (PZ, `S`-copy).  No theorem of the branch relates a NONZERO
                                 seed to the plain carry: the seed-shift law (§1) is new.
  * `seed`                     → `GSTSeededAffineBadTrace` L7271, `GSTSeedOneAffineWitness` L7600 (seed ONE only),
                                 `gst_prefix_one_product_state` L7604.  The bound `δ ≤ 3` is used inline by N8
                                 (`hδ` in `op114_n8_s1_origin_one_exit`); no statement for every chart and every seed.
  * `carry_three|robust`       → `gstNavigationWitness_of_digit_carry_three` L5160 (unseeded witness),
                                 `op114_pf_carry_three_entry/_exit` (PF), `op114_n8_k2_r1_exit0` (one closed class).
                                 No theorem says that a GST+ cell is a seeded gate for EVERY seed (§2, §3).
  * `c s < 3|4 * c s < 3 ^ k`  → N4 `op114_n4_uniform_pair`, N8 `op114_n8_uniform_r2_exit0` (uniform charts, seed zero);
                                 the monolith's `gst_navigation_block_graph_transport` L5665 (margin + zero block).
                                 No theorem covers the weak charts with a nonzero seed (§4).
  * `m % 27|c s % 27`          → N4 `op114_n4_first_block_2_*` (decided class lists of the FIXED charts (2,k)),
                                 S3 `op114_s3_c_mod27`, `c_mod81_stable`.  No theorem gives the GST+ classes of row 2
                                 for every `s ≥ 2` (§5).
  * `[Rr]eflection`            → R2 `op114_r2_seeded_reflection` (the DEFINITION of the remaining statement),
                                 `GSTPrefixOneBadReflection`.  No instance of R2's reflection is proved on the branch;
                                 §6 proves it for every weak chart of the classes 5 and 10.
  * `parentCarry = 3`          → `op114_ph_mirror_survive_mass_eleven` (PH: mass of a state; different object).

CALCULATION (`scripts/swarm/calc/N02CRobustGateLaw.py`, `python3 -I`, ALL CHECKS PASSED):
  * SEED-SHIFT LAW, 71688 instances (random `X < 3^12`, `j < 12`, `ε ≤ 3`; all `X < 3^7`, `j < 7`, `ε ≤ 3`):
    `gstAffineMulCarry 4 ε X j = gstCarry X j + d`, `d = 1` iff `4 * X % 3^j + ε ≥ 3^j` (`j ≥ 1`), `d ∈ {0, 1}`;
    at `j = 0` the affine carry is `ε`.  Example `X = 9709 = c 2 = 111022121₃`: carries `0,1,3,2,3,3,1` at
    `j = 0..6`; seeds `ε = 0..3` give `0,1,2,3 | 1,1,2,2 | 3,3,3,3 | 2,2,2,2 | 3,3,3,3 | 3,3,3,3 | 1,1,1,1`.
  * ROBUST GATES: 3626 GST+ cells, every seed `ε ≤ 3` keeps the carry three; 4845 NULL cells, the seeded carry is
    `0` iff `4 * X % 3^j + ε < 3^j`, else `1` (never three).  Carry three is impossible at `j = 0` and `j = 1`.
  * THE CHART SEED `(4 * (c s % 3^k)) / 3^k = gstCarry (c s) k ≤ 3`; for `s = 1..6`, `k = 1..10`:
    s=1: 1,3,1,0,0,0,0,0,0,0 ; s=2: 1,3,2,3,3,1,1,1,1,0 ; s=3: 1,3,2,0,1,0,0,2,3,3 ; s=4: 1,3,2,0,2,2,2,0,2,2.
    Uniform from `k =` 4, 10, 32, 99, 302 and weak from `k =` 2, 9, 31, 98, 301 for `s = 1..5`.
  * GST+ GATES OF THE FIRST BLOCK of the world `Q s u` (rows `p ≤ s`, `s ≤ 5`, `u < 82`; the cell of `Q s u` at row
    `p ≤ s` is the cell of the odometer `u * c s`): row 2 (`s ≥ 2`): `u ≡ 5, 10 (mod 27)` (u = 5, 10, 32, 37, 59, 64),
    and these are the only classes (all `u < 3^6`, `s = 2..5`); row 3 (`s ≥ 3`): `u ≡ 5, 10, 15, 20, 25, 30 (mod 81)`
    (the classes are modulo 81, not 27: u = 32 ≡ 5 (mod 27) has no gate at row 3); row 4 (`s ≥ 4`): twenty classes
    mod 243 (4, 15, 19, 30, 45, 60, 75, 86, 90, 101, 116, 131, 146, 161, 172, 176, 187, 202, 217, 232); row 0 and
    row 1 carry no GST+ cell (the digit-twos there are NULL: `u ≡ 2 (mod 3)` at row 0, `u ≡ 6 (mod 9)` at row 1).
    `c s % 27 = 16` for `s ≥ 2`, `c s % 81 = 16` for `s ≥ 3`, `c s % 243 = 178` for `s ≥ 4`.
  * ROBUST REFLECTION, `s ≤ 4`, `k ≤ 12`, `m < 81`, `j ≤ s`: the Ω∞ parent cell equals the parent world's cell at
    row `k + j` in 13440 cases; in the 2720 weak cases the parent digit is the child digit; the parent carry is the
    child carry plus `d` in all 1520 cases with `j ≥ 1`; the 2160 uniform cases have identical cells; all 24 child
    GST+ cells reflect (parent cell `(2, 3)`); the NULL criterion decides 171 cases (159 reflect).  Outside the weak
    charts 392 of 420 child GST+ cells at index `j ≤ s` do NOT reflect (e.g. `(s,k,m,j) = (2,1,5,2)`: child `(2,3)`,
    parent `(2,1)`).  EXIT LAW of the weak charts (1520 cases): the parent has a gate at `j ≥ 1` iff the child digit
    is two and (child carry 3, or child carry 2 with `4 T % 3^j + δ ≥ 3^j`, or child carry 0 with `4 T % 3^j + δ < 3^j`);
    27 child ALT- cells (carry two) become parent GST+ gates through the seed shift.
  * EXIT AT INDEX 2: 720 charts (`s = 2..5`, every weak `k ≤ 39`, `m < 3^5`, `m ≡ 5, 10 (mod 27)`) have the parent
    cell `(2, 3)` at index 2; at the first non-weak cut the class 5 has no gate at index 2 (cell `(0,0)`).
    EXIT AT INDEX 3: 162 charts with `m ≡ 5, 10, 15, 20, 25, 30 (mod 81)`, `s ≥ 3`, weak, have the parent cell `(2, 3)`.
  * N8's origin-one chart `(1, k, 1)`, `k ≥ 2`, is NOT covered by the reflection `j ≤ s = 1`: its child cell at index 2
    is `(1, 3)` and its parent cell `(2, 3)` (the echo block, seat N02A).

THE TARGET IS NOT PROVED HERE.  Residual termination (`GSTResidualOmegaTermination` L7058) and the target remain
unproved inputs.  What remains unproved by this file: (i) NULL (carry-zero) gates under a nonzero seed outside the
criterion of §2 / §4 (the low block of `4 * X` must stay `ε` below the top); (ii) every index `j > s` (the echo
block of the parent orbit, including the second-block exits of N8); (iii) the non-weak charts `c s ≥ 3^k`, where
the offset `c s / 3^k` enters the affine product and the child's GST+ cell does not reflect (392 failures above);
(iv) the GST+ classes of rows ≥ 4 in Lean (calculated above, not stated); (v) R2's seeded reflection for the
other classes and charts.
-/
-- LABELS: every theorem is preceded by a `-- LABEL: NEW` line; the auxiliary lemmas carry `aux` in their name.
-- No sorry / admit / axiom / native_decide / set_option.  `decide` only on closed numerals with exponents ≤ 4.
import ErdosTernary2
import R6OdometerLocalityLaw
import R2TerminationExplicitLaw

/-! ## §0 Auxiliary facts: residues, quotients, seeds -/

/-- The cell of `X` at `j` and its residue modulo `3^j` depend only on the residue of `X` through `3^(j+1)`.
LABEL: NEW (auxiliary: `digit_identity` L3958 and the definitions L4766 / L4769). -/
-- LABEL: NEW (auxiliary)
theorem op114_n02c_aux_residue_cell (X Y j : Nat) (h : X % 3^(j+1) = Y % 3^(j+1)) :
    X % 3^j = Y % 3^j ∧ gstDigit X j = gstDigit Y j ∧ gstCarry X j = gstCarry Y j := by
  have hdvd : 3^j ∣ 3^(j+1) := Nat.pow_dvd_pow 3 (by omega : j ≤ j + 1)
  have hl : X % 3^j = Y % 3^j := by
    calc X % 3^j = X % 3^(j+1) % 3^j := (Nat.mod_mod_of_dvd X hdvd).symm
      _ = Y % 3^(j+1) % 3^j := by rw [h]
      _ = Y % 3^j := Nat.mod_mod_of_dvd Y hdvd
  refine ⟨hl, ?_, ?_⟩
  · show X / 3^j % 3 = Y / 3^j % 3
    rw [digit_identity X j, digit_identity Y j, h]
  · show (4 * (X % 3^j)) / 3^j = (4 * (Y % 3^j)) / 3^j
    rw [hl]

/-- The shift of a quotient by an addend at most the divisor: `(ε + a) / n = a / n + [a % n + ε ≥ n]` for `ε ≤ n`.
LABEL: NEW (auxiliary: `Nat.div_add_mod`, `Nat.add_mul_div_left`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n02c_aux_seed_div (a ε n : Nat) (hn : 0 < n) (hε : ε ≤ n) :
    (ε + a) / n = a / n + if a % n + ε < n then 0 else 1 := by
  have hdm : n * (a / n) + a % n = a := Nat.div_add_mod a n
  have hlt : a % n < n := Nat.mod_lt a hn
  have hsplit : (ε + a) / n = (a % n + ε) / n + a / n := by
    rw [show ε + a = (a % n + ε) + n * (a / n) by omega, Nat.add_mul_div_left _ _ hn]
  rw [hsplit]
  by_cases hc : a % n + ε < n
  · rw [if_pos hc, Nat.div_eq_of_lt hc, Nat.zero_add, Nat.add_zero]
  · have hsub : a % n + ε - n < n := by omega
    have hval : (a % n + ε) / n = 1 := by
      rw [show a % n + ε = n + (a % n + ε - n) by omega, Nat.add_comm n (a % n + ε - n),
        show (a % n + ε - n) + n = (a % n + ε - n) + n * 1 by rw [Nat.mul_one],
        Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hsub, Nat.zero_add]
    rw [if_neg hc, hval, Nat.add_comm 1 (a / n)]

/-- The seed of a residual chart is at most three: `(4 * (c s % 3^k)) / 3^k = gstCarry (c s) k ≤ 3`.
LABEL: NEW (auxiliary: `gstCarry_lt_four` L4889; N8 uses the bound inline). -/
-- LABEL: NEW (auxiliary)
theorem op114_n02c_aux_chart_seed (s k : Nat) : (4 * (c s % 3^k)) / 3^k ≤ 3 := by
  by_cases hk : 1 ≤ k
  · have h : (4 * (c s % 3^k)) / 3^k < 4 := gstCarry_lt_four (c s) k hk
    omega
  · have hk0 : k = 0 := by omega
    subst hk0
    have e : c s % 3^0 = 0 := by rw [Nat.pow_zero, Nat.mod_one]
    rw [e, Nat.mul_zero, Nat.zero_div]
    decide

/-- Carry three needs an index of at least one (the carry at index zero is zero).
LABEL: NEW (auxiliary: R2 `op114_r2_carry_zero_at_zero`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n02c_aux_carry_three_pos (T j : Nat) (h : gstCarry T j = 3) : 1 ≤ j := by
  cases j with
  | zero =>
      rw [op114_r2_carry_zero_at_zero] at h
      exact absurd h (by decide)
  | succ j => omega

/-- A number whose residue modulo 27 is 25 or 26 has the GST+ cell at index two (digit two, carry three).
LABEL: NEW (auxiliary: `digit_identity`, `Nat.mod_mod_of_dvd`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n02c_aux_cell_two (R r : Nat) (h : R % 27 = r) (h1 : 25 ≤ r) (_h2 : r ≤ 26) :
    gstDigit R 2 = 2 ∧ gstCarry R 2 = 3 := by
  have h27 : (3 : Nat) ^ (2 + 1) = 27 := by decide
  have h9 : (3 : Nat) ^ 2 = 9 := by decide
  constructor
  · show R / 3^2 % 3 = 2
    rw [digit_identity R 2, h27, h, h9]
    omega
  · show 4 * (R % 3^2) / 3^2 = 3
    rw [h9, ← Nat.mod_mod_of_dvd R (by decide : (9 : Nat) ∣ 27), h]
    omega

/-- A number whose residue modulo 81 is between 75 and 80 has the GST+ cell at index three.
LABEL: NEW (auxiliary: `digit_identity`, `Nat.mod_mod_of_dvd`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n02c_aux_cell_three (R r : Nat) (h : R % 81 = r) (h1 : 75 ≤ r) (_h2 : r ≤ 80) :
    gstDigit R 3 = 2 ∧ gstCarry R 3 = 3 := by
  have h81 : (3 : Nat) ^ (3 + 1) = 81 := by decide
  have h27 : (3 : Nat) ^ 3 = 27 := by decide
  constructor
  · show R / 3^3 % 3 = 2
    rw [digit_identity R 3, h81, h, h27]
    omega
  · show 4 * (R % 3^3) / 3^3 = 3
    rw [h27, ← Nat.mod_mod_of_dvd R (by decide : (27 : Nat) ∣ 81), h]
    omega

/-- In a weak chart (`c s < 3^k`) the affine product and the child agree modulo `3^(j+1)` for every `j ≤ s`:
the multiplier is `1 + 3^(s+1) * c s` (`lte_identity` L371).  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n02c_aux_affine_residue (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hk : c s < 3^k) :
    (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^(j+1) =
      gstNavigationConstant (s+k) m % 3^(j+1) := by
  have hz : c s / 3^k = 0 := Nat.div_eq_of_lt hk
  have hA : 4^(3^s) = 1 + 3^(s+1) * c s := lte_identity s hs
  have hdvd : 3^(j+1) ∣ 3^(s+1) := Nat.pow_dvd_pow 3 (by omega : j + 1 ≤ s + 1)
  have hzero : (3^(s+1) * c s * gstNavigationConstant (s+k) m) % 3^(j+1) = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd (c s)) (gstNavigationConstant (s+k) m)
  rw [hA, Nat.add_mul, hz, Nat.zero_add, Nat.add_mod, hzero, Nat.add_zero, Nat.one_mul, Nat.mod_mod]

/-! ## §1 The seed-shift law -/

/-- THE SEED-SHIFT LAW.  For every `X`, every index `j ≥ 1` and every seed `ε ≤ 3` the seeded carry is the plain
carry plus a shift of zero or one, and the shift is one exactly when the low block `4 * X % 3^j` of `4 * X` comes
within `ε` of the top `3^j`:
`gstAffineMulCarry 4 ε X j = gstCarry X j + (if 4 * X % 3^j + ε < 3^j then 0 else 1)`.
(The affine carry at index zero is the seed itself: `mx3_affine_carry_zero`.)
LABEL: NEW (no theorem of the branch relates a nonzero seed to the plain carry). -/
-- LABEL: NEW (the seeded carry L6777 against the plain carry L4766; `four_mul_mod_eq` L4033)
theorem op114_n02c_seed_shift (X ε j : Nat) (hj : 1 ≤ j) (hε : ε ≤ 3) :
    gstAffineMulCarry 4 ε X j = gstCarry X j + if 4 * X % 3^j + ε < 3^j then 0 else 1 := by
  have hn : 0 < 3^j := Nat.pow_pos (by decide)
  have hn3 : 3 ≤ 3^j := by
    have h := Nat.pow_le_pow_of_le (by decide : 1 < 3) (show 1 ≤ j by omega)
    rw [Nat.pow_one] at h
    exact h
  have hfm : 4 * X % 3^j = 4 * (X % 3^j) % 3^j := four_mul_mod_eq X j hj
  have h := op114_n02c_aux_seed_div (4 * (X % 3^j)) ε (3^j) hn (by omega)
  show (ε + 4 * (X % 3^j)) / 3^j = 4 * (X % 3^j) / 3^j + if 4 * X % 3^j + ε < 3^j then 0 else 1
  rw [h, ← hfm]

/-! ## §2 Robust gates: GST+ cells are gates for every seed -/

/-- ROBUST GATES.  A GST+ cell of `X` (digit two, carry three) has seeded carry three for EVERY seed `ε ≤ 3`:
the low block of `4 * X` sits at least four below the top, so no seed can push it over.
LABEL: NEW (seed-shift law × `Nat.div_add_mod`). -/
-- LABEL: NEW
theorem op114_n02c_robust_plus (X ε j : Nat) (hj : 1 ≤ j) (hε : ε ≤ 3) (hc : gstCarry X j = 3) :
    gstAffineMulCarry 4 ε X j = 3 := by
  have hn : 0 < 3^j := Nat.pow_pos (by decide)
  have hmod : X % 3^j < 3^j := Nat.mod_lt X hn
  have hc' : 4 * (X % 3^j) / 3^j = 3 := hc
  have hdm : 3^j * (4 * (X % 3^j) / 3^j) + 4 * (X % 3^j) % 3^j = 4 * (X % 3^j) :=
    Nat.div_add_mod (4 * (X % 3^j)) (3^j)
  rw [hc'] at hdm
  have hlt : 4 * (X % 3^j) % 3^j + ε < 3^j := by omega
  have hpos : 4 * X % 3^j + ε < 3^j := by
    rw [four_mul_mod_eq X j hj]
    exact hlt
  rw [op114_n02c_seed_shift X ε j hj hε, hc, if_pos hpos, Nat.add_zero]

/-- THE NULL CRITERION.  A NULL cell of `X` (digit two, carry zero) keeps its gate exactly when the low block of
`4 * X` stays `ε` below the top: `gstAffineMulCarry 4 ε X j = 0 ↔ 4 * X % 3^j + ε < 3^j` (otherwise the seeded
carry is one, never three).  LABEL: NEW (seed-shift law). -/
-- LABEL: NEW
theorem op114_n02c_null_criterion (X ε j : Nat) (hj : 1 ≤ j) (hε : ε ≤ 3) (hc : gstCarry X j = 0) :
    gstAffineMulCarry 4 ε X j = 0 ↔ 4 * X % 3^j + ε < 3^j := by
  rw [op114_n02c_seed_shift X ε j hj hε, hc]
  by_cases h : 4 * X % 3^j + ε < 3^j
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨fun heq => absurd heq (by decide), fun hcon => absurd hcon h⟩

/-- The seeded carry of a NULL cell is at most one.  LABEL: NEW (seed-shift law). -/
-- LABEL: NEW
theorem op114_n02c_null_seeded_bound (X ε j : Nat) (hj : 1 ≤ j) (hε : ε ≤ 3) (hc : gstCarry X j = 0) :
    gstAffineMulCarry 4 ε X j ≤ 1 := by
  rw [op114_n02c_seed_shift X ε j hj hε, hc]
  split
  · decide
  · decide

/-- R2's seeded gate of a GST+ cell, for every seed ≤ 3 (R2 §6 `op114_r2_seeded_gate`): a carry-three digit-two
cell of `X` is a seeded gate whatever the bridge prefix injects.  LABEL: NEW (`op114_n02c_robust_plus`). -/
-- LABEL: NEW
theorem op114_n02c_seeded_gate_every_seed (X j : Nat) (hj : 1 ≤ j)
    (h : gstDigit X j = 2 ∧ gstCarry X j = 3) : ∀ ε ≤ 3, op114_r2_seeded_gate ε X j :=
  fun ε hε => ⟨h.1, Or.inr (op114_n02c_robust_plus X ε j hj hε h.2)⟩

/-- R2's seeded gate of a NULL cell, exactly: it is a seeded gate iff the low block of `4 * X` stays `ε` below
the top.  LABEL: NEW (`op114_n02c_null_criterion`, `op114_n02c_null_seeded_bound`). -/
-- LABEL: NEW
theorem op114_n02c_seeded_gate_null_iff (X ε j : Nat) (hj : 1 ≤ j) (hε : ε ≤ 3)
    (h : gstDigit X j = 2 ∧ gstCarry X j = 0) :
    op114_r2_seeded_gate ε X j ↔ 4 * X % 3^j + ε < 3^j := by
  constructor
  · intro hgate
    obtain ⟨-, h0 | h3⟩ := hgate
    · exact (op114_n02c_null_criterion X ε j hj hε h.2).1 h0
    · have hbound : gstAffineMulCarry 4 ε X j ≤ 1 := op114_n02c_null_seeded_bound X ε j hj hε h.2
      rw [h3] at hbound
      exact absurd hbound (by decide)
  · intro hc
    exact ⟨h.1, Or.inl ((op114_n02c_null_criterion X ε j hj hε h.2).2 hc)⟩

/-! ## §3 A GST+ cell of the affine product is a parent gate in every chart -/

/-- ROBUST PARENT GATE.  In EVERY chart `(s, k, m)` and at EVERY index `j`: a GST+ cell (digit two, carry three)
of the affine product `X = c s / 3^k + 4^(3^s) * Q(s+k, m)` is a Happy Gate of the Ω∞ parent orbit at the same
index, with parent carry three, whatever the seed `gstCarry (c s) k` of the chart.  LABEL: NEW (R6 parent fields ×
`op114_n02c_robust_plus` × L6943). -/
-- LABEL: NEW
theorem op114_n02c_parent_gate_of_plus_cell (s k m j : Nat)
    (hd : gstDigit (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j = 2)
    (hc : gstCarry (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j = 3) :
    (gstOmega s k m j).parentDigit = 2 ∧ (gstOmega s k m j).parentCarry = 3 ∧
      GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := by
  have hj : 1 ≤ j := op114_n02c_aux_carry_three_pos _ _ hc
  have hcarry : (gstOmega s k m j).parentCarry = 3 := by
    rw [op114_r6_parent_carry_eq s k m j]
    exact op114_n02c_robust_plus _ _ j hj (op114_n02c_aux_chart_seed s k) hc
  refine ⟨?_, hcarry, ?_⟩
  · rw [op114_r6_parent_digit_eq s k m j]
    exact hd
  · exact (gst_omega_gate_polynomial_zero_iff _).2
      ⟨by rw [op114_r6_parent_digit_eq s k m j]; exact hd, Or.inr hcarry⟩

/-! ## §4 The robust reflection on the weak charts `c s < 3^k` -/

/-- In a weak chart (`c s < 3^k`) the affine product `X` and the child `Q(s+k, m)` have the same cell at every
index `j ≤ s`: the Ω∞ parent digit is the child digit and the plain carry of `X` is the child carry.
LABEL: NEW (`op114_n02c_aux_affine_residue` × R6 parent fields). -/
-- LABEL: NEW
theorem op114_n02c_reflection_cell (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hk : c s < 3^k) :
    (gstOmega s k m j).parentDigit = gstDigit (gstNavigationConstant (s+k) m) j ∧
      gstCarry (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j =
        gstCarry (gstNavigationConstant (s+k) m) j := by
  have h := op114_n02c_aux_residue_cell
    (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) (gstNavigationConstant (s+k) m) j
    (op114_n02c_aux_affine_residue s k m j hs hj hk)
  rw [op114_r6_parent_digit_eq s k m j]
  exact ⟨h.2.1, h.2.2⟩

/-- THE SEEDED CARRY OF A WEAK CHART.  For `1 ≤ j ≤ s` and `c s < 3^k` the parent carry is the child carry plus
the shift of the seed: `(gstOmega s k m j).parentCarry = gstCarry T j + [4 * T % 3^j + δ < 3^j ? 0 : 1]`, where
`T = Q(s+k, m)` and `δ = (4 * (c s % 3^k)) / 3^k`.  LABEL: NEW (seed-shift law × `op114_n02c_reflection_cell`). -/
-- LABEL: NEW
theorem op114_n02c_reflection_carry (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hk : c s < 3^k)
    (hj1 : 1 ≤ j) :
    (gstOmega s k m j).parentCarry =
      gstCarry (gstNavigationConstant (s+k) m) j +
        (if 4 * gstNavigationConstant (s+k) m % 3^j + (4 * (c s % 3^k)) / 3^k < 3^j then 0 else 1) := by
  have hcell := op114_n02c_reflection_cell s k m j hs hj hk
  have hres := op114_n02c_aux_affine_residue s k m j hs hj hk
  have hlow : (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) % 3^j =
      gstNavigationConstant (s+k) m % 3^j :=
    (op114_n02c_aux_residue_cell _ _ j hres).1
  rw [op114_r6_parent_carry_eq s k m j,
    op114_n02c_seed_shift _ ((4 * (c s % 3^k)) / 3^k) j hj1 (op114_n02c_aux_chart_seed s k), hcell.2,
    four_mul_mod_eq (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j hj1,
    four_mul_mod_eq (gstNavigationConstant (s+k) m) j hj1, hlow]

/-- ROBUST REFLECTION.  In a weak chart (`c s < 3^k`) a GST+ cell of the child `Q(s+k, m)` at an index `j ≤ s`
is a Happy Gate of the parent orbit at the SAME index, with parent carry three: no condition on the seed.
LABEL: NEW (N4 / N8 have the uniform charts `4 * c s < 3^k` only; the monolith's L5665 needs the margin). -/
-- LABEL: NEW
theorem op114_n02c_reflection_plus (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hk : c s < 3^k)
    (hcell : gstDigit (gstNavigationConstant (s+k) m) j = 2 ∧ gstCarry (gstNavigationConstant (s+k) m) j = 3) :
    (gstOmega s k m j).parentDigit = 2 ∧ (gstOmega s k m j).parentCarry = 3 ∧
      GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := by
  have h1 := op114_n02c_reflection_cell s k m j hs hj hk
  have hj1 : 1 ≤ j := op114_n02c_aux_carry_three_pos _ _ (h1.2.trans hcell.2)
  refine op114_n02c_parent_gate_of_plus_cell s k m j ?_ ?_
  · exact h1.1.trans hcell.1
  · exact h1.2.trans hcell.2

/-- ZERO SEED.  When the seed of the chart is zero (in particular every uniform chart `4 * c s < 3^k`, by
`op114_n02c_zero_seed_of_uniform` below) the parent cell at index `1 ≤ j ≤ s` IS the child cell: carry and digit.
LABEL: NEW (`op114_n02c_reflection_carry` with `4 * T % 3^j < 3^j`). -/
-- LABEL: NEW
theorem op114_n02c_zero_seed_cell (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hj1 : 1 ≤ j) (hk : c s < 3^k)
    (hseed : (4 * (c s % 3^k)) / 3^k = 0) :
    (gstOmega s k m j).parentDigit = gstDigit (gstNavigationConstant (s+k) m) j ∧
      (gstOmega s k m j).parentCarry = gstCarry (gstNavigationConstant (s+k) m) j := by
  have hpow : 0 < 3^j := Nat.pow_pos (by decide)
  rw [op114_n02c_reflection_carry s k m j hs hj hk hj1, hseed, Nat.add_zero,
    if_pos (Nat.mod_lt (4 * gstNavigationConstant (s+k) m) hpow), Nat.add_zero]
  exact ⟨(op114_n02c_reflection_cell s k m j hs hj hk).1, rfl⟩

/-- Every uniform chart `4 * c s < 3^k` is weak with seed zero.  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n02c_zero_seed_of_uniform (s k : Nat) (hk : 4 * c s < 3^k) :
    c s < 3^k ∧ (4 * (c s % 3^k)) / 3^k = 0 := by
  have hcs : c s < 3^k := by omega
  refine ⟨hcs, ?_⟩
  rw [Nat.mod_eq_of_lt hcs]
  exact Nat.div_eq_of_lt hk

/-- THE EXIT LAW OF THE WEAK CHARTS.  For `1 ≤ j ≤ s` and `c s < 3^k` the parent orbit has a Happy Gate at index
`j` exactly when the child's digit at `j` is two and the child's carry at `j` is
  three (GST+ cell: the gate is robust, no condition on the seed), or
  two (ALT- cell) with the shift `3^j ≤ 4 * T % 3^j + δ` (the seed lifts the carry two to three), or
  zero (NULL cell) without the shift `4 * T % 3^j + δ < 3^j` (the NULL criterion);
a child carry of one never gives a gate.  LABEL: NEW (seed-shift law × `op114_n02c_reflection_carry`). -/
-- LABEL: NEW
theorem op114_n02c_weak_gate_iff (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ s) (hj1 : 1 ≤ j) (hk : c s < 3^k) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔
      gstDigit (gstNavigationConstant (s+k) m) j = 2 ∧
        (gstCarry (gstNavigationConstant (s+k) m) j = 3 ∨
          (gstCarry (gstNavigationConstant (s+k) m) j = 2 ∧
            3^j ≤ 4 * gstNavigationConstant (s+k) m % 3^j + (4 * (c s % 3^k)) / 3^k) ∨
          (gstCarry (gstNavigationConstant (s+k) m) j = 0 ∧
            4 * gstNavigationConstant (s+k) m % 3^j + (4 * (c s % 3^k)) / 3^k < 3^j)) := by
  have hlt : gstCarry (gstNavigationConstant (s+k) m) j < 4 := gstCarry_lt_four _ j hj1
  have hcell := op114_n02c_reflection_cell s k m j hs hj hk
  have hcarry := op114_n02c_reflection_carry s k m j hs hj hk hj1
  -- the robust case: a child carry of three forces the shift to be zero
  have hrob : gstCarry (gstNavigationConstant (s+k) m) j = 3 →
      4 * gstNavigationConstant (s+k) m % 3^j + (4 * (c s % 3^k)) / 3^k < 3^j := by
    intro h3
    have hX : gstCarry (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j = 3 :=
      hcell.2.trans h3
    have hseeded : gstAffineMulCarry 4 ((4 * (c s % 3^k)) / 3^k)
        (c s / 3^k + 4^(3^s) * gstNavigationConstant (s+k) m) j = 3 :=
      op114_n02c_robust_plus _ _ j hj1 (op114_n02c_aux_chart_seed s k) hX
    have h1 : gstCarry (gstNavigationConstant (s+k) m) j +
        (if 4 * gstNavigationConstant (s+k) m % 3^j + (4 * (c s % 3^k)) / 3^k < 3^j then 0 else 1) = 3 := by
      rw [← hcarry, op114_r6_parent_carry_eq s k m j, hseeded]
    rw [h3] at h1
    by_cases hc : 4 * gstNavigationConstant (s+k) m % 3^j + (4 * (c s % 3^k)) / 3^k < 3^j
    · exact hc
    · rw [if_neg hc] at h1
      exact absurd h1 (by decide)
  rw [gst_omega_gate_polynomial_zero_iff, hcell.1, hcarry]
  by_cases hc : 4 * gstNavigationConstant (s+k) m % 3^j + (4 * (c s % 3^k)) / 3^k < 3^j
  · rw [if_pos hc]
    omega
  · rw [if_neg hc]
    omega

/-! ## §5 The GST+ gates of the chart: the classes of rows two and three -/

/-- ROW TWO OF THE FIRST BLOCK.  For every world `s ≥ 2` the Navigation Constant `Q s u` has the GST+ cell at
row two (digit two, carry three) for the classes `u ≡ 5` and `u ≡ 10 (mod 27)`: the first block is the odometer
`u * c s` (R6), `c s ≡ 16 (mod 27)`, and `16 · 5 ≡ 26`, `16 · 10 ≡ 25 (mod 27)` are the two residues of
`Q s u` with digit two and carry three at row two.  LABEL: NEW (R6 `op114_r6_nav_const_linear_residue` ×
`c_mod81_stable`; N4 has decided lists for the fixed charts (2, k) only). -/
-- LABEL: NEW
theorem op114_n02c_chart_row_two (s u : Nat) (hs : 2 ≤ s) (hu : u % 27 = 5 ∨ u % 27 = 10) :
    gstDigit (gstNavigationConstant s u) 2 = 2 ∧ gstCarry (gstNavigationConstant s u) 2 = 3 := by
  have h27 : (3 : Nat) ^ 3 = 27 := by decide
  have hc27 : c s % 27 = 16 := by
    by_cases hs2 : s = 2
    · subst hs2
      decide
    · have h3 : 3 ≤ s := by omega
      rw [← Nat.mod_mod_of_dvd (c s) (by decide : (27 : Nat) ∣ 81), c_mod81_stable s h3]
  have hlin : gstNavigationConstant s u % 3^3 = (u * c s) % 3^3 :=
    op114_r6_nav_const_linear_residue s u 3 (by omega : 1 ≤ s) (by omega : 3 ≤ s + 1)
  rw [h27, Nat.mul_mod, hc27] at hlin
  rcases hu with h5 | h10
  · rw [h5] at hlin
    exact op114_n02c_aux_cell_two _ _ hlin (by decide) (by decide)
  · rw [h10] at hlin
    exact op114_n02c_aux_cell_two _ _ hlin (by decide) (by decide)

/-- ROW THREE OF THE FIRST BLOCK.  For every world `s ≥ 3` the Navigation Constant `Q s u` has the GST+ cell at
row three for the classes `u ≡ 5, 10, 15, 20, 25, 30 (mod 81)` (`16 · u ≡ 75, …, 80 (mod 81)`).
LABEL: NEW (R6 `op114_r6_nav_const_linear_residue` × `c_mod81_stable`). -/
-- LABEL: NEW
theorem op114_n02c_chart_row_three (s u : Nat) (hs : 3 ≤ s)
    (hu : u % 81 = 5 ∨ u % 81 = 10 ∨ u % 81 = 15 ∨ u % 81 = 20 ∨ u % 81 = 25 ∨ u % 81 = 30) :
    gstDigit (gstNavigationConstant s u) 3 = 2 ∧ gstCarry (gstNavigationConstant s u) 3 = 3 := by
  have h81 : (3 : Nat) ^ 4 = 81 := by decide
  have hc81 : c s % 81 = 16 := c_mod81_stable s hs
  have hlin : gstNavigationConstant s u % 3^4 = (u * c s) % 3^4 :=
    op114_r6_nav_const_linear_residue s u 4 (by omega : 1 ≤ s) (by omega : 4 ≤ s + 1)
  rw [h81, Nat.mul_mod, hc81] at hlin
  have hrange : 75 ≤ (u % 81 * 16) % 81 ∧ (u % 81 * 16) % 81 ≤ 80 := by
    rcases hu with h | h | h | h | h | h <;> rw [h] <;> decide
  exact op114_n02c_aux_cell_three _ _ hlin hrange.1 hrange.2

/-! ## §6 The exits: the classes 5 and 10 leave the bad set at index two in every weak chart -/

/-- EXIT AT INDEX TWO.  In every weak chart (`c s < 3^k`) of a world `s ≥ 2` whose origin is in the class 5 or
10 modulo 27, the Ω∞ parent orbit has its Happy Gate at index two (the child's GST+ cell at row two reflects).
LABEL: NEW (`op114_n02c_reflection_plus` × `op114_n02c_chart_row_two`). -/
-- LABEL: NEW
theorem op114_n02c_exit_two (s k m : Nat) (hs : 2 ≤ s) (hk : c s < 3^k)
    (hm : m % 27 = 5 ∨ m % 27 = 10) : GSTOmegaGatePolynomial (gstOmega s k m 2) = 0 :=
  (op114_n02c_reflection_plus s k m 2 (by omega : 1 ≤ s) (by omega : 2 ≤ s) hk
    (op114_n02c_chart_row_two (s + k) m (by omega : 2 ≤ s + k) hm)).2.2

/-- EXIT AT INDEX THREE.  In every weak chart of a world `s ≥ 3` whose origin is in one of the classes
5, 10, 15, 20, 25, 30 modulo 81, the parent orbit has its Happy Gate at index three.
LABEL: NEW (`op114_n02c_reflection_plus` × `op114_n02c_chart_row_three`). -/
-- LABEL: NEW
theorem op114_n02c_exit_three (s k m : Nat) (hs : 3 ≤ s) (hk : c s < 3^k)
    (hm : m % 81 = 5 ∨ m % 81 = 10 ∨ m % 81 = 15 ∨ m % 81 = 20 ∨ m % 81 = 25 ∨ m % 81 = 30) :
    GSTOmegaGatePolynomial (gstOmega s k m 3) = 0 :=
  (op114_n02c_reflection_plus s k m 3 (by omega : 1 ≤ s) (by omega : 3 ≤ s) hk
    (op114_n02c_chart_row_three (s + k) m (by omega : 3 ≤ s + k) hm)).2.2

/-- No weak chart of the classes 5 and 10 carries a complete-bad orbit.  LABEL: NEW (`op114_n02c_exit_two`). -/
-- LABEL: NEW
theorem op114_n02c_not_bad_trace (s k m : Nat) (hs : 2 ≤ s) (hk : c s < 3^k)
    (hm : m % 27 = 5 ∨ m % 27 = 10) : ¬ GSTOmegaInfiniteBadTrace s k m :=
  fun hbad => hbad 2 (op114_n02c_exit_two s k m hs hk hm)

/-- The parent world of a weak chart of the classes 5 and 10 has a Navigation witness (at position `k + 2`).
LABEL: NEW (`gst_omega_gate_zero_closes_parent` L6973 × `op114_n02c_exit_two`). -/
-- LABEL: NEW
theorem op114_n02c_parent_witness (s k m : Nat) (hs : 2 ≤ s) (hk : c s < 3^k)
    (hm : m % 27 = 5 ∨ m % 27 = 10) :
    GSTNavigationWitness (gstNavigationConstant s (1 + 3^k * m)) :=
  gst_omega_gate_zero_closes_parent s k m (by omega : 1 ≤ s) ⟨2, op114_n02c_exit_two s k m hs hk hm⟩

/-- R2'S SEEDED REFLECTION IS PROVED for every weak chart of the classes 5 and 10 (world `s ≥ 2`): the child's
GST+ gate at index two is a seeded parent gate at index two for the chart's seed — an instance of the remaining
statement `op114_r2_seeded_reflection` (R2 §6).  LABEL: NEW (`op114_n02c_reflection_plus` in R2's vocabulary). -/
-- LABEL: NEW
theorem op114_n02c_seeded_reflection (s k m : Nat) (hs : 2 ≤ s) (hk : c s < 3^k)
    (hm : m % 27 = 5 ∨ m % 27 = 10) : op114_r2_seeded_reflection s k m := by
  have h := op114_n02c_reflection_plus s k m 2 (by omega : 1 ≤ s) (by omega : 2 ≤ s) hk
    (op114_n02c_chart_row_two (s + k) m (by omega : 2 ≤ s + k) hm)
  rw [op114_r6_parent_digit_eq s k m 2, op114_r6_parent_carry_eq s k m 2] at h
  exact fun _ => ⟨2, h.1, Or.inr h.2.1⟩

/-! ## §7 Axiom audit -/

#print axioms op114_n02c_aux_residue_cell
#print axioms op114_n02c_aux_seed_div
#print axioms op114_n02c_aux_chart_seed
#print axioms op114_n02c_aux_carry_three_pos
#print axioms op114_n02c_aux_cell_two
#print axioms op114_n02c_aux_cell_three
#print axioms op114_n02c_aux_affine_residue
#print axioms op114_n02c_seed_shift
#print axioms op114_n02c_robust_plus
#print axioms op114_n02c_null_criterion
#print axioms op114_n02c_null_seeded_bound
#print axioms op114_n02c_seeded_gate_every_seed
#print axioms op114_n02c_seeded_gate_null_iff
#print axioms op114_n02c_parent_gate_of_plus_cell
#print axioms op114_n02c_reflection_cell
#print axioms op114_n02c_reflection_carry
#print axioms op114_n02c_reflection_plus
#print axioms op114_n02c_zero_seed_cell
#print axioms op114_n02c_zero_seed_of_uniform
#print axioms op114_n02c_weak_gate_iff
#print axioms op114_n02c_chart_row_two
#print axioms op114_n02c_chart_row_three
#print axioms op114_n02c_exit_two
#print axioms op114_n02c_exit_three
#print axioms op114_n02c_not_bad_trace
#print axioms op114_n02c_parent_witness
#print axioms op114_n02c_seeded_reflection
