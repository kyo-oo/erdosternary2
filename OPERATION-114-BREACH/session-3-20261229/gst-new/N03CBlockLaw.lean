/-
N03CBlockLaw.lean — seat N03C (round 3), OPERATION 114.
THEME: THE BLOCK LAW OF THE PARENT ORBIT — EVERY CELL OF THE PARENT ORBIT IS A SEEDED CELL OF AN EXPLICIT CHART
NUMBER OF ORDER n.

Repository mathematics only.  Objects: the monolith `ErdosTernary2.lean` (`c` L255, `lte_identity` L371, `gstCarry` L4766,
`gstDigit` L4769, `gstNavigationConstant` L5102, `gstAffineMulCarry` L6777, `gstOmega` L6870,
`gst_omega_parent_projection` L6925, `gst_omega_gate_polynomial_zero_iff` L6943, `gst_omega_gate_zero_closes_parent`
L6973, `GSTOmegaInfiniteBadTrace` L7035, `GSTOmegaBadPrefix` L7161), the repunit chart of BX1 / A2 / B2 / B4
(`op114_a2_choose`, `op114_a2_sum`, `op114_b4_row_law`, `op114_b4_T`, `op114_b4_term`, `op114_b4_sum_mul`,
`op114_b4_sum_two`, `op114_b4_choose_one`), SZ2 `sz2_digit_add_pow`, R6 (`op114_r6_parent_digit_eq`,
`op114_r6_parent_carry_eq`, `op114_r6_residue_mod`, `op114_r6_badPrefix_iff`), N02A (the bridges
`op114_n02a_aux_c_E`, `op114_n02a_aux_Z_nav`, `op114_n02a_aux_cancel` and the echo number `op114_n02a_echo`), N02C
(`op114_n02c_aux_residue_cell`) and N03B (`op114_n3b_aux_affine_residue`).  Mathlib is used inside proofs only
(`omega`, `ring` on associative identities, `Nat.*` arithmetic lemmas, `List.*` lemmas, `decide` on closed numerals).

VOCABULARY.  A CHART `(s, k, m)` (`s ≥ 1`, `k ≥ 1`, `m ≥ 1`) has the parent world `Q s (1 + 3^k * m)` and the child
world `Q (s+k) m`, where `Q t n = gstNavigationConstant t n`.  The parent world splits as `c s % 3^k + 3^k * X` with the
affine product `X = c s / 3^k + 4^(3^s) * Q (s+k) m` (L5583); the rows `k + j` of the parent world are the rows `j` of `X`
with the bridge seed `D = (4 * (c s % 3^k)) / 3^k` (L5631, L6925): the Ω∞ parent cell at index `j` is
(`gstDigit X j`, `gstAffineMulCarry 4 D X j`).  A Happy Gate at index `j` is a zero of `GSTOmegaGatePolynomial
(gstOmega s k m j)`: parent digit two with parent carry zero or three.

THE BLOCK OF ORDER n of the world `t` (the child world `t = s + k`):
  `op114_n03c_block t m n = Σ_{i=1..n} C(m, i) * 3^((t+1) i − t − 1) * c t ^ i`
(the coefficient `C = op114_a2_choose` of A2; the term of order i enters at row `(t+1) i − t − 1 = (i−1)(t+1)`;
the block of order one is the linear odometer `m * c t`).  The block of order n is exact below the row
  `R n := (n+1)(t+1) − t − 1 = n * (t+1)`   (calculation [0]),
the entry row of the term of order n+1.  THE CHART NUMBER OF ORDER n of the chart `(s, k, m)` is
  `op114_n03c_chartNumber s k m n = c s / 3^k + (1 + 3^(s+1) * c s) * op114_n03c_block (s+k) m n`.

LAWS (every chart, weak or non-weak, every cut, every origin, every order):
  CHILD CONGRUENCE   `Q t m ≡ block t m n (mod 3^(n (t+1)))`                      (§1)
  BLOCK LAW          `X ≡ chartNumber s k m n (mod 3^(n (s+k+1)))`                 (§2)
  CELL LAW           for `j < n (s+k+1)`: parent cell at index j = seeded cell of the chart number at row j,
                     and the parent world's cell at row `k + j` is the same cell                    (§2)
  EXIT LAW           for `j < n (s+k+1)`: Happy Gate at j ↔ digit (chart number) j = 2 and seeded carry 0 or 3
  ORBIT LAW          every index j lies below `R (j+1) = (j+1)(s+k+1)`: every cell of the parent orbit is the seeded
                     cell of the chart number of order j+1; the complete-bad orbit is exactly the orbit on which no
                     chart number of any order has a gate cell                                          (§3)
  CONSEQUENCES       the child's own cells (the zone-cell law of the child world); orders n ≤ n' agree below
                     `R n`; the entry row of the term of order n+1 in the child world and in the parent world (the
                     first index where the order matters); order two against N02A's echo number               (§4)
  INSTANCE           the chart (1, 4): kernel-decided survivor tables of orders 1..4; every origin `1 ≤ m < 81`
                     leaves the bad set by index 23                                                     (§5)

DUPLICATE CHECK (searches run with dupcheck.sh on the newest branch `a37808be`; nearest statements):
  * `[Bb]lock.*(Navigation|gstNavigation)|ZoneCell|zone_cell|op114_n02b|op114_n03c` → nothing (no block display of
    a Navigation Constant on the branch; seat N02B has no law file on the branch).
  * `op114_b4_row_law|op114_b4_zone_rows|op114_n01b_zone|op114_n01d_zone` → B4 `op114_b4_row_law u j k` (the row law
    of the REPUNIT `Z_(u 3^j)` against B4's chart sum `T(u, j, k, E_j)`), `op114_b4_zone_rows`; N01B / N01D (zones of
    the Z-chart and of the sheet `4·Z`).  USED (divided by `3^(t−1)` through N02A's bridges), not restated: no theorem
    of the branch states a congruence of `gstNavigationConstant t m` for a general order.
  * `gstNavigationConstant [a-z]+ [a-z]+ % 3|gstNavigationConstant \(.*\) % 3` → MY47 `my47_nav_mod` and R6
    `op114_r6_nav_const_linear_residue` (`Q s u ≡ u * c s (mod 3^N)`, `N ≤ s+1`: the order ONE block), MY42
    `my42_nav_mod_three`, N13 `op114_n13_lifting_mod_three` (row zero), MY11 `op114_my11_Q_isometry`,
    MY19 `my19_class_mod` (residue classes of the origin), AX1 `ax1_nav_class`.  The child congruence (§1) is the
    statement at EVERY order n; its case `n = 1` is R6's law.
  * `op114_b2_E [a-z]+ = c|c \([a-z]+ \+ 1\) = op114_b2_E|op114_bx1_Z \(.*3 \^ [a-z]+\) = 3 \^|lteq` → N02A
    `op114_n02a_aux_c_E`, `op114_n02a_aux_Z_nav`, `op114_n02a_aux_cancel` (the bridges between the repunit chart and
    the Navigation Constant); BX1 `op114_bx1_Z_pow_three` (the lift `Z_(t 3^r) = 3^r · lteq (r+1) · gp …`).
    N02A's bridges are USED, not restated.
  * `GSTOmegaInfiniteBadTrace [a-z]+ [a-z]+ [a-z]+ ↔` → nothing; nearest: R2 `op114_r2_no_bad_trace_iff_seeded_gate`
    (`¬ bad trace ↔ ∃ i, seeded gate of X`), MX3 `mx3_omega_trace_decomposition`, D4 `d4_omega_zero_iff_seeded` (the
    world `s = 0`).  §3 reads the bad trace on the chart numbers of ALL orders — a different object.
  * `echo|Echo` → N02A `op114_n02a_echo_congr` (mod `3^(2s+2)`, rows `≤ 2s+1`), `op114_n02a_parent_cell`,
    `op114_n02a_uniform_cell`, `op114_n02a_echo_table_one_four`, `op114_n02a_chart_one_four` (30 survivor classes of
    the chart (1,4) at indices `< 4`).  The block law at order n = 2 is exact below `R 2 = 2 (s+k+1) ≥ 2s + 4`, beyond
    N02A's window; §4 proves that the chart number of order two IS the echo number on N02A's window (seeded form and
    uniform form) — the echo law is not restated.
  * `entry|first_nonlinear|row_two_j_two|row_three` → B4 `op114_b4_row_two_j_two` (the entry row `2j+2` of the term of
    order TWO of the repunit, with the correction `C(u,2)`), N01B `op114_n01b_row_three_j_four` (order three),
    N01D `op114_n01d_row_two_j_two`.  §4 states the entry row of the term of order n+1 for EVERY n, on the Navigation
    Constant and on the parent world.
  * `mono|agrees` → MY11 `op114_my11_mono` (monotonicity in the origin); nothing on the order of the block.
  * `gstOmega 1 4|two_block_4|one_four|S2 4` → N4 `op114_n4_two_block_4` (`GSTOmegaBadPrefix 1 4 m 4 ↔ m % 81 ∈
    op114_n4_S2 4`), `op114_n4_two_gate_4`; N02A `op114_n02a_chart_one_four` (the same dichotomy through the echo
    number).  §5 decides the chart (1,4) through index 23 (orders 1..4), which no table of the branch does.
  * `gateB|cellB` → N03B `op114_n3b_gateB` (first-block flag of the seeded odometer).  `op114_n03c_cellB` is the flag
    of a chart number at one row — a different object.
  Why every theorem below is new: the block of order n, the chart number of order n, the child congruence at every
  order, the block law on the affine product of the parent, the parent cell / exit law / orbit law / bad-trace law on
  the chart numbers, the order comparison, the entry rows at every order and the tables of §5 exist in no file of the
  branch.

CALCULATION (`scripts/swarm/calc/N03CBlockLaw.py`, `python3 -I`, ALL CHECKS PASSED; modular arithmetic
`Z m mod 3^L = (64^m mod (9·3^L) − 1) / 9`, `Q t n mod 3^L = (4^(3^t n) mod 3^(L+t+1) − 1) / 3^(t+1)`, `c t` by its
recursion; cells read from residues: `gstDigit N j = (N mod 3^(j+1)) / 3^j`, `gstCarry N j = 4 (N mod 3^j) / 3^j`,
`gstAffineMulCarry 4 D N j = (D + 4 (N mod 3^j)) / 3^j`):
  [0] `R n = (n+1)(t+1) − t − 1 = n (t+1)` and the entry row of the term of order n+1 is `n (t+1)`: 88 (t, n) pairs.
  [1] chart facts re-verified: fact 1 (`Q t n = Z (n 3^(t−1)) / 3^(t−1)`, `c t = Q t 1 = E (t−1)`, `t ≤ 6`, `L ≤ 10`:
      60 pairs); fact 8 (`4^(3^s) = 1 + 3^(s+1) c s`, `s ≤ 6`, exact); fact 2 (parent display, 1920 charts mod `3^12`).
  [2] CHILD CONGRUENCE `Q (s+k) m = B n (mod 3^(n (s+k+1)))`: `s ≤ 4`, `k ≤ 6`, `m < 3^4`, `n ≤ 4`: 7680 instances,
      0 failures.  Sharpness: at row `n (s+k+1)` (the entry row of the term of order n+1) the digits of `Q (s+k) m`
      and `B n` differ in 3240 of 7680 instances.  Order one `Q t m = m c t (mod 3^(t+1))`: 2420 instances.
      Instance `Q 5 7` (the child of the chart (1, 4, 7)), `C(7, i) = 7, 21, 35, 35`, entry rows `0, 6, 12, 18`,
      `c 5 mod 3^24 = 177347665933`: `Q 5 7 mod 3^6 = 274 = B 1`, `mod 3^12 = 84838 = B 2`, `mod 3^18 = 374750743 = B 3`,
      `mod 3^24 = 205707609913 = B 4`.
  [3] BLOCK LAW `X = c s / 3^k + (1 + 3^(s+1) c s) B n (mod 3^(n (s+k+1)))`: 7680 instances, 0 failures.
  [4] CELL LAW + EXIT LAW (parent world cell at row `k+j` = Ω∞ parent cell = seeded cell of the chart number at row j;
      gate iff digit two and seeded carry in {0, 3}): `s ≤ 4`, `k ≤ 6`, `m < 3^4`, `n ≤ 4`, `j < n (s+k+1)`:
      134400 cells (rows up to 43), 22289 gates, 0 failures.
  [5] ORBIT LAW (`n = j + 1` covers every index; the parent cell at j is the seeded cell of the chart number of order
      j+1 at row j): `s ≤ 4`, `k ≤ 6`, `j ≤ 60`: 8784 cells, 0 failures.
  [6] ORDER MONOTONICITY (`Y n = Y n' mod 3^(n (s+k+1))`, `n ≤ n' ≤ 5`): 26880 instances; ENTRY ROW
      `gstDigit (Q t m) (n (t+1)) = (gstDigit (B n) (n (t+1)) + C(m, n+1)) % 3`: 7680 instances; 0 failures.
  [7] ORDER TWO AGAINST THE ECHO NUMBER: `Y 2 = c s / 3^k + echo (mod 3^(2s+2))`: 1920 charts (`s ≤ 4`, `k ≤ 6`,
      `m < 81`); in the 240 uniform charts (`4 c s < 3^k`) `Y 2 = echo (mod 3^(2s+2))`; 0 failures.
  [8] CHART (1, 4): `c 1 = 7`, `c 1 / 3^4 = 0`, seed `D = 0` (uniform, `4 c 1 = 28 < 81`), multiplier `1 + 3^2 c 1 = 64`;
      `c 5 = 274062972867247603303734187526423379379849494006252611323711996455451016851117969393277902052213286905663818370054902421548244778428601179153047`
      (144 digits), `c 5 mod 3^24 = 177347665933`, `c 5 mod 3 = 1`; `Y 4 = 64 (C(r,1) c 5 + C(r,2) 3^6 c 5^2 +
      C(r,3) 3^12 c 5^3 + C(r,4) 3^18 c 5^4) mod 3^24`.  Orbit survivors among the origins `r < 81` (no gate at the
      indices of the order):
        order 1 (indices < 6):   0, 7, 13, 21, 22, 25, 30, 37, 39, 43, 46, 48, 49, 52, 63, 64, 66, 73, 75   (19)
        order 2 (indices < 12):  0, 13, 21, 22, 25, 66                                                          (6)
        order 3 (indices < 18):  0, 21, 66                                                                     (3)
        order 4 (indices < 24):  0                                                                              (1)
      Against the parent world `Q 1 (1 + 3^4 m)` itself at rows 4..27, `m < 81`: 80 orbits leave the bad set, one
      survives (`m = 0`, no chart).  First exit index of the class `r < 81` at order 4 (index: number of classes):
      0: 27, 1: 9, 2: 9, 3: 6, 4: 6, 5: 5, 6: 3, 7: 1, 8: 3, 9: 3, 10: 2, 11: 1, 14: 1, 15: 1, 17: 1, 18: 1, 19: 1,
      none: 1.  CORRECTION OF THE SEAT ORDER: the order names the survivors {1, 4} of the chart (1,4) up to order two;
      the calculation gives the six origins 0, 13, 21, 22, 25, 66 (`r < 81`) — the tables of §5 carry the computed lists.

THE TARGET IS NOT PROVED HERE.  Residual termination (`GSTResidualOmegaTermination` L7058) and the target remain
unproved inputs.  What remains unproved by this file: (i) the ORBIT SOCKET — for a chart `(s, k, m)` with a complete-bad
orbit, no chart number of any order has a gate cell (§3); whether such a chart exists at all (whether every chart
has an order n and an index `j < n (s+k+1)` with a gate cell of the chart number of order n) is the remaining
statement, and it is R2's seeded reflection `op114_r2_seeded_reflection s k m` read through the block law; (ii) the
trits of the chart numbers (they are the trits of `c (s+k)` and of its powers, the socket of the tower); (iii) every
origin `m ≥ 81` of the chart (1,4) and every other chart: §5 decides 80 origins of one chart; (iv) the uniform-in-the-cut
statements for the classes of N03B beyond the first block.
-/
-- LABELS: every theorem is preceded by a `-- LABEL: NEW` line; the auxiliary lemmas carry `aux` in their name.
-- No sorry / admit / axiom / native_decide / set_option.  `decide` only on closed numerals; the largest power the
-- kernel evaluates is `3 ^ 18` (and the tower value `c 5`, 144 digits, through its recursion).
import ErdosTernary2
import N02AEchoNumberLaw
import N02CRobustGateLaw
import N03BSeededOdometerLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## §0 The objects: the block of order n and the chart number of order n -/

/-- The term of order `i` of the world `t`: `C(m, i) · 3^((t+1) i − t − 1) · c t ^ i`; it enters at row
`(t+1) i − t − 1 = (i−1)(t+1)`.  LABEL: NEW (definitional). -/
-- LABEL: NEW (definitional)
def op114_n03c_term (t m i : Nat) : Nat :=
  op114_a2_choose m i * 3 ^ ((t + 1) * i - t - 1) * c t ^ i

/-- THE BLOCK OF ORDER n of the world `t`: `B n = Σ_{i=1..n} C(m, i) · 3^((t+1) i − t − 1) · c t ^ i` on A2's
coefficient and sum.  `B 1 = m * c t` is the linear odometer; the term of order `i` enters at row `(i−1)(t+1)`.
LABEL: NEW (definitional). -/
-- LABEL: NEW (definitional)
def op114_n03c_block (t m n : Nat) : Nat := op114_a2_sum (op114_n03c_term t m) n

/-- THE CHART NUMBER OF ORDER n of the chart `(s, k, m)`: the seed tail of the parent plus the block of order n of the
child world carried by the multiplier `4^(3^s) = 1 + 3^(s+1) c s`.  LABEL: NEW (definitional). -/
-- LABEL: NEW (definitional)
def op114_n03c_chartNumber (s k m n : Nat) : Nat :=
  c s / 3 ^ k + (1 + 3 ^ (s + 1) * c s) * op114_n03c_block (s + k) m n

/-- The gate flag of a seeded cell: digit two and seeded carry zero or three.  LABEL: NEW (definitional). -/
-- LABEL: NEW (definitional)
def op114_n03c_cellB (D Y j : Nat) : Bool :=
  decide (gstDigit Y j = 2 ∧ (gstAffineMulCarry 4 D Y j = 0 ∨ gstAffineMulCarry 4 D Y j = 3))

/-- The tower value of a world `t ≥ 1` is a unit modulo three: `c t % 3 = 1` (N02A's bridge `c (j+1) = E j` and
B2's `E j % 3 = 1`).  LABEL: NEW (auxiliary). -/
-- LABEL: NEW (auxiliary)
theorem op114_n03c_aux_c_mod_three (t : Nat) (ht : 1 ≤ t) : c t % 3 = 1 := by
  have h := op114_n02a_aux_c_E (t - 1)
  have ht' : t - 1 + 1 = t := by omega
  rw [ht'] at h
  rw [h, op114_b2_E_mod_three]

/-- The block of order n of the world `t ≥ 1` IS B4's chart sum of order n on the chart `t − 1`, divided by
`3^(t−1)`: `T(m, t−1, n, E (t−1)) = 3^(t−1) · B n` (B4's term `C(m,i) · 3^((t+1) i − 2) · E^i` against the block term
with the exponent `j` shorter).  LABEL: NEW (auxiliary: N02A's bridge `c (j+1) = E j` + `op114_b4_sum_mul`). -/
-- LABEL: NEW (auxiliary)
theorem op114_n03c_aux_block_T (t m n : Nat) (ht : 1 ≤ t) :
    op114_b4_T m (t - 1) n (op114_b2_E (t - 1)) = 3 ^ (t - 1) * op114_n03c_block t m n := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold op114_n03c_block op114_n03c_term
  rw [show j + 1 + 1 = j + 2 from rfl]
  have hmul := op114_b4_sum_mul (3 ^ j)
    (fun i => op114_a2_choose m i * 3 ^ ((j + 2) * i - (j + 1) - 1) * c (j + 1) ^ i) n
  rw [hmul]
  unfold op114_b4_T op114_b4_term
  apply op114_a2_sum_congr
  intro i hi _
  have hjX : j + 2 ≤ (j + 2) * i := by
    have hle := Nat.mul_le_mul_left (j + 2) (show 1 ≤ i from hi)
    rw [Nat.mul_one] at hle
    exact hle
  have hpow : 3 ^ ((j + 2) * i - 2) = 3 ^ j * 3 ^ ((j + 2) * i - (j + 1) - 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [← op114_n02a_aux_c_E j, hpow]
  ring

/-! ## §1 The child congruence: the zone law of the child world at every order -/

/-- THE CHILD CONGRUENCE (the zone law of the world `t` at every order).  For every world `t ≥ 1`, every origin `m`
and every order `n` the Navigation Constant `Q t m` is the block of order n below the row `n (t+1)`:
`Q t m ≡ B n (mod 3^(n (t+1)))`.  B4's row law `Z_(m 3^j) ≡ T(m, j, n, E j) (mod 3^((n+1)(j+2) − 2))` at `j = t − 1`
divided by `3^(t−1)`, through N02A's bridges.  Order one is R6's linear law `Q t m ≡ m · c t (mod 3^(t+1))`; the
term of order `i` enters at row `(i−1)(t+1)`.  LABEL: NEW (`op114_b4_row_law` × `op114_n03c_aux_block_T` ×
`op114_n02a_aux_Z_nav` × `op114_n02a_aux_cancel`). -/
-- LABEL: NEW
theorem op114_n03c_child_congr (t m n : Nat) (ht : 1 ≤ t) :
    gstNavigationConstant t m % 3 ^ (n * (t + 1)) = op114_n03c_block t m n % 3 ^ (n * (t + 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have hZ : op114_bx1_Z (m * 3 ^ j) = 3 ^ j * gstNavigationConstant (j + 1) m := op114_n02a_aux_Z_nav j m
  have hT : op114_b4_T m j n (op114_b2_E j) = 3 ^ j * op114_n03c_block (j + 1) m n :=
    op114_n03c_aux_block_T (j + 1) m n (by omega)
  have hrow := op114_b4_row_law m j n
  have hexp : (n + 1) * (j + 2) - 2 = j + n * (j + 2) := by
    rw [Nat.add_mul]
    omega
  have hpow : 3 ^ ((n + 1) * (j + 2) - 2) = 3 ^ j * 3 ^ (n * (j + 2)) := by
    rw [hexp, Nat.pow_add]
  rw [hZ, hT, hpow] at hrow
  have hc := op114_n02a_aux_cancel j (3 ^ (n * (j + 2))) (gstNavigationConstant (j + 1) m)
    (op114_n03c_block (j + 1) m n) (Nat.pow_pos (by decide : 0 < 3)) hrow
  rw [show j + 1 + 1 = j + 2 from rfl]
  exact hc

/-- THE ZONE-CELL LAW OF THE CHILD WORLD: below the row `n (t+1)` the digit and the carry of `Q t m` are those of the
block of order n.  LABEL: NEW (`op114_n03c_child_congr` × N02C `op114_n02c_aux_residue_cell`). -/
-- LABEL: NEW
theorem op114_n03c_child_cell (t m n j : Nat) (ht : 1 ≤ t) (hj : j < n * (t + 1)) :
    gstDigit (gstNavigationConstant t m) j = gstDigit (op114_n03c_block t m n) j ∧
      gstCarry (gstNavigationConstant t m) j = gstCarry (op114_n03c_block t m n) j := by
  have hres : gstNavigationConstant t m % 3 ^ (j + 1) = op114_n03c_block t m n % 3 ^ (j + 1) := by
    rw [op114_r6_residue_mod (gstNavigationConstant t m) (n * (t + 1)) (j + 1) (by omega),
      op114_n03c_child_congr t m n ht,
      ← op114_r6_residue_mod (op114_n03c_block t m n) (n * (t + 1)) (j + 1) (by omega)]
  obtain ⟨-, hd, hc⟩ := op114_n02c_aux_residue_cell (gstNavigationConstant t m) (op114_n03c_block t m n) j hres
  exact ⟨hd, hc⟩

/-- ORDERS AGREE BELOW THEIR ENTRY ROW.  For `n ≤ n'` the blocks of order n and n' coincide below the row `n (t+1)`
(the entry row of the term of order n+1).  LABEL: NEW (`op114_n03c_child_congr` at two orders × `op114_r6_residue_mod`). -/
-- LABEL: NEW
theorem op114_n03c_block_mono (t m n n' : Nat) (ht : 1 ≤ t) (h : n ≤ n') :
    op114_n03c_block t m n % 3 ^ (n * (t + 1)) = op114_n03c_block t m n' % 3 ^ (n * (t + 1)) := by
  rw [← op114_n03c_child_congr t m n ht,
    op114_r6_residue_mod (gstNavigationConstant t m) (n' * (t + 1)) (n * (t + 1)) (Nat.mul_le_mul_right (t + 1) h),
    op114_n03c_child_congr t m n' ht,
    ← op114_r6_residue_mod (op114_n03c_block t m n') (n' * (t + 1)) (n * (t + 1)) (Nat.mul_le_mul_right (t + 1) h)]

/-! ## §2 The block law on the parent orbit -/

/-- THE BLOCK LAW.  In every chart `(s, k, m)` and for every order n the affine product of the parent,
`X = c s / 3^k + 4^(3^s) · Q (s+k) m`, is the chart number of order n below the row `n (s+k+1)`: the multiplier
`4^(3^s) = 1 + 3^(s+1) c s` carries the child congruence.  LABEL: NEW (`lte_identity` × `op114_n03c_child_congr`). -/
-- LABEL: NEW
theorem op114_n03c_block_law (s k m n : Nat) (hs : 1 ≤ s) :
    (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) % 3 ^ (n * (s + k + 1)) =
      op114_n03c_chartNumber s k m n % 3 ^ (n * (s + k + 1)) := by
  unfold op114_n03c_chartNumber
  rw [Nat.add_mod (c s / 3 ^ k) (4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) (3 ^ (n * (s + k + 1))),
    Nat.add_mod (c s / 3 ^ k) ((1 + 3 ^ (s + 1) * c s) * op114_n03c_block (s + k) m n) (3 ^ (n * (s + k + 1))),
    lte_identity s hs,
    Nat.mul_mod (1 + 3 ^ (s + 1) * c s) (gstNavigationConstant (s + k) m) (3 ^ (n * (s + k + 1))),
    Nat.mul_mod (1 + 3 ^ (s + 1) * c s) (op114_n03c_block (s + k) m n) (3 ^ (n * (s + k + 1))),
    op114_n03c_child_congr (s + k) m n (by omega)]

/-- THE PARENT CELL IS A SEEDED CELL OF THE CHART NUMBER.  In every chart, for every order n and every index
`j < n (s+k+1)`: the Ω∞ parent digit at index j is the digit of the chart number of order n at row j, and the Ω∞
parent carry at index j is its seeded carry with the bridge seed of the chart.  LABEL: NEW (`op114_n03c_block_law` ×
R6 parent fields × N02C `op114_n02c_aux_residue_cell` × N03B `op114_n3b_aux_affine_residue`). -/
-- LABEL: NEW
theorem op114_n03c_parent_cell (s k m n j : Nat) (hs : 1 ≤ s) (hj : j < n * (s + k + 1)) :
    (gstOmega s k m j).parentDigit = gstDigit (op114_n03c_chartNumber s k m n) j ∧
      (gstOmega s k m j).parentCarry =
        gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j := by
  have hle : j + 1 ≤ n * (s + k + 1) := hj
  have hres : (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) % 3 ^ (j + 1) =
      op114_n03c_chartNumber s k m n % 3 ^ (j + 1) := by
    rw [op114_r6_residue_mod (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) (n * (s + k + 1)) (j + 1) hle,
      op114_n03c_block_law s k m n hs,
      ← op114_r6_residue_mod (op114_n03c_chartNumber s k m n) (n * (s + k + 1)) (j + 1) hle]
  obtain ⟨hl, hd, _⟩ := op114_n02c_aux_residue_cell
    (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) (op114_n03c_chartNumber s k m n) j hres
  refine ⟨?_, ?_⟩
  · rw [op114_r6_parent_digit_eq s k m j]
    exact hd
  · rw [op114_r6_parent_carry_eq s k m j]
    exact op114_n3b_aux_affine_residue _ _ _ j hl

/-- THE PARENT WORLD ROWS: for `j < n (s+k+1)` row `k + j` of the parent world `Q s (1 + 3^k m)` carries the digit
of the chart number of order n and its seeded carry.  LABEL: NEW (`gst_omega_parent_projection` ×
`op114_n03c_parent_cell`). -/
-- LABEL: NEW
theorem op114_n03c_parent_rows (s k m n j : Nat) (hs : 1 ≤ s) (hj : j < n * (s + k + 1)) :
    gstDigit (gstNavigationConstant s (1 + 3 ^ k * m)) (k + j) = gstDigit (op114_n03c_chartNumber s k m n) j ∧
      gstCarry (gstNavigationConstant s (1 + 3 ^ k * m)) (k + j) =
        gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j := by
  obtain ⟨h1, h2⟩ := gst_omega_parent_projection s k m j hs
  obtain ⟨h3, h4⟩ := op114_n03c_parent_cell s k m n j hs hj
  exact ⟨h1.trans h3, h2.trans h4⟩

/-- THE EXIT LAW OF ORDER n.  In every chart, for `j < n (s+k+1)`: the parent orbit has its Happy Gate at index j
exactly when the chart number of order n has digit two at row j and its seeded carry (with the bridge seed of the
chart) is zero or three.  LABEL: NEW (`op114_n03c_parent_cell` × L6943). -/
-- LABEL: NEW
theorem op114_n03c_exit_iff (s k m n j : Nat) (hs : 1 ≤ s) (hj : j < n * (s + k + 1)) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔
      gstDigit (op114_n03c_chartNumber s k m n) j = 2 ∧
        (gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j = 0 ∨
          gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j = 3) := by
  rw [gst_omega_gate_polynomial_zero_iff]
  obtain ⟨hd, hc⟩ := op114_n03c_parent_cell s k m n j hs hj
  rw [hd, hc]

/-- The exit law of order n as a decided flag.  LABEL: NEW (`op114_n03c_exit_iff`). -/
-- LABEL: NEW
theorem op114_n03c_gate_iff_cellB (s k m n j : Nat) (hs : 1 ≤ s) (hj : j < n * (s + k + 1)) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔
      op114_n03c_cellB ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j = true := by
  rw [op114_n03c_cellB, decide_eq_true_iff, op114_n03c_exit_iff s k m n j hs hj]

/-- THE BAD PREFIX OF AN ORDER: the parent orbit is bad at the indices `< n (s+k+1)` exactly when the chart number of
order n has no gate cell at the rows `< n (s+k+1)`.  LABEL: NEW (`op114_r6_badPrefix_iff` × `op114_n03c_exit_iff`). -/
-- LABEL: NEW
theorem op114_n03c_bad_prefix_iff (s k m n : Nat) (hs : 1 ≤ s) :
    GSTOmegaBadPrefix s k m (n * (s + k + 1)) ↔
      ∀ j, j < n * (s + k + 1) →
        ¬ (gstDigit (op114_n03c_chartNumber s k m n) j = 2 ∧
          (gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j = 0 ∨
            gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j = 3)) := by
  rw [op114_r6_badPrefix_iff]
  constructor
  · intro h j hj hcell
    exact h j hj ((op114_n03c_exit_iff s k m n j hs hj).2 hcell)
  · intro h j hj h0
    exact h j hj ((op114_n03c_exit_iff s k m n j hs hj).1 h0)

/-- The chart numbers of orders `n ≤ n'` have the same seeded cell at every index below `n (s+k+1)`: the first index
where the orders can differ is `n (s+k+1)`, the entry row of the term of order n+1.  LABEL: NEW
(`op114_n03c_block_mono` × N02C `op114_n02c_aux_residue_cell` × N03B `op114_n3b_aux_affine_residue`). -/
-- LABEL: NEW
theorem op114_n03c_order_agree (s k m n n' j : Nat) (hs : 1 ≤ s) (h : n ≤ n') (hj : j < n * (s + k + 1)) :
    gstDigit (op114_n03c_chartNumber s k m n) j = gstDigit (op114_n03c_chartNumber s k m n') j ∧
      gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j =
        gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n') j := by
  have hres : op114_n03c_chartNumber s k m n % 3 ^ (j + 1) = op114_n03c_chartNumber s k m n' % 3 ^ (j + 1) := by
    unfold op114_n03c_chartNumber
    rw [Nat.add_mod (c s / 3 ^ k) ((1 + 3 ^ (s + 1) * c s) * op114_n03c_block (s + k) m n) (3 ^ (j + 1)),
      Nat.add_mod (c s / 3 ^ k) ((1 + 3 ^ (s + 1) * c s) * op114_n03c_block (s + k) m n') (3 ^ (j + 1)),
      Nat.mul_mod (1 + 3 ^ (s + 1) * c s) (op114_n03c_block (s + k) m n) (3 ^ (j + 1)),
      Nat.mul_mod (1 + 3 ^ (s + 1) * c s) (op114_n03c_block (s + k) m n') (3 ^ (j + 1)),
      op114_r6_residue_mod (op114_n03c_block (s + k) m n) (n * (s + k + 1)) (j + 1) (by omega),
      op114_n03c_block_mono (s + k) m n n' (by omega) h,
      ← op114_r6_residue_mod (op114_n03c_block (s + k) m n') (n * (s + k + 1)) (j + 1) (by omega)]
  obtain ⟨hl, hd, _⟩ := op114_n02c_aux_residue_cell _ _ j hres
  exact ⟨hd, op114_n3b_aux_affine_residue _ _ _ j hl⟩

/-! ## §3 The orbit law: every cell of the parent orbit is a seeded cell of a chart number -/

/-- THE ORBIT LAW.  In every chart and for EVERY index j the Ω∞ parent cell at index j is the seeded cell of the chart
number of order `j + 1` at row j (the order `j + 1` covers the index j: `j < (j+1)(s+k+1)`).  Every cell of the
parent orbit is a seeded cell of an explicit chart number.  LABEL: NEW (`op114_n03c_parent_cell` at `n = j + 1`). -/
-- LABEL: NEW
theorem op114_n03c_orbit_cell (s k m j : Nat) (hs : 1 ≤ s) :
    (gstOmega s k m j).parentDigit = gstDigit (op114_n03c_chartNumber s k m (j + 1)) j ∧
      (gstOmega s k m j).parentCarry =
        gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m (j + 1)) j :=
  op114_n03c_parent_cell s k m (j + 1) j hs (Nat.le_mul_of_pos_right (j + 1) (by omega : 0 < s + k + 1))

/-- THE COMPLETE-BAD ORBIT IS THE ORBIT SOCKET OF THE CHART NUMBERS.  In every chart the parent orbit is bad at every
index exactly when NO chart number of ANY order has a gate cell below its entry row: for every order n and every index
`j < n (s+k+1)` the chart number of order n is not a gate cell at row j.  This is the remaining statement read through
the block law (R2's seeded reflection `op114_r2_seeded_reflection` says that a bad orbit cannot exist).  LABEL: NEW
(`op114_n03c_exit_iff` at every order; `op114_n03c_orbit_cell`). -/
-- LABEL: NEW
theorem op114_n03c_bad_trace_iff (s k m : Nat) (hs : 1 ≤ s) :
    GSTOmegaInfiniteBadTrace s k m ↔
      ∀ n j, j < n * (s + k + 1) →
        ¬ (gstDigit (op114_n03c_chartNumber s k m n) j = 2 ∧
          (gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j = 0 ∨
            gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j = 3)) := by
  constructor
  · intro hbad n j hj hcell
    exact hbad j ((op114_n03c_exit_iff s k m n j hs hj).2 hcell)
  · intro h j
    show GSTOmegaGatePolynomial (gstOmega s k m j) ≠ 0
    intro h0
    exact h (j + 1) j (Nat.le_mul_of_pos_right (j + 1) (by omega : 0 < s + k + 1))
      ((op114_n03c_exit_iff s k m (j + 1) j hs (Nat.le_mul_of_pos_right (j + 1) (by omega : 0 < s + k + 1))).1 h0)

/-- A gate cell of a chart number at an index below its entry row closes the chart: no complete-bad orbit, and a
Navigation witness for the parent world.  LABEL: NEW (`op114_n03c_exit_iff` × L6973). -/
-- LABEL: NEW
theorem op114_n03c_exit_of_cell (s k m n j : Nat) (hs : 1 ≤ s) (hj : j < n * (s + k + 1))
    (h : gstDigit (op114_n03c_chartNumber s k m n) j = 2 ∧
      (gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j = 0 ∨
        gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (op114_n03c_chartNumber s k m n) j = 3)) :
    ¬ GSTOmegaInfiniteBadTrace s k m ∧ GSTNavigationWitness (gstNavigationConstant s (1 + 3 ^ k * m)) := by
  have h0 : GSTOmegaGatePolynomial (gstOmega s k m j) = 0 := (op114_n03c_exit_iff s k m n j hs hj).2 h
  exact ⟨fun hbad => hbad j h0, gst_omega_gate_zero_closes_parent s k m hs ⟨j, h0⟩⟩

/-! ## §4 Consequences: the entry rows and the echo number of order two -/

/-- THE ENTRY ROW OF THE TERM OF ORDER n+1 in the child world: at the row `n (t+1)`, where the block of order n stops
being exact, the digit of `Q t m` is the digit of the block of order n plus the next coefficient `C(m, n+1)` modulo
three (the tower value is a unit).  The case `n = 1` is B4's `op114_b4_row_two_j_two` on the Navigation Constant.
LABEL: NEW (`op114_n03c_child_cell` at order n+1 × `sz2_digit_add_pow` × `op114_n03c_aux_c_mod_three`). -/
-- LABEL: NEW
theorem op114_n03c_entry_row (t m n : Nat) (ht : 1 ≤ t) :
    gstDigit (gstNavigationConstant t m) (n * (t + 1)) =
      (gstDigit (op114_n03c_block t m n) (n * (t + 1)) + op114_a2_choose m (n + 1)) % 3 := by
  have hrow : n * (t + 1) < (n + 1) * (t + 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega : n < n + 1) (by omega : 0 < t + 1)
  have hcell := op114_n03c_child_cell t m (n + 1) (n * (t + 1)) ht hrow
  have hc : c t % 3 = 1 := op114_n03c_aux_c_mod_three t ht
  have hcp : c t ^ (n + 1) % 3 = 1 := by
    rw [Nat.pow_mod, hc, Nat.one_pow]
  have hsum : op114_n03c_block t m (n + 1) = op114_n03c_block t m n + op114_n03c_term t m (n + 1) :=
    op114_a2_sum_succ (op114_n03c_term t m) n
  have hterm : op114_n03c_term t m (n + 1) = op114_a2_choose m (n + 1) * 3 ^ (n * (t + 1)) * c t ^ (n + 1) := by
    unfold op114_n03c_term
    have e : (t + 1) * (n + 1) = n * (t + 1) + (t + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (t + 1) n]
    have e' : n * (t + 1) + (t + 1) - t - 1 = n * (t + 1) := by omega
    rw [e, e']
  have hshape : op114_a2_choose m (n + 1) * 3 ^ (n * (t + 1)) * c t ^ (n + 1) =
      (op114_a2_choose m (n + 1) * c t ^ (n + 1)) * 3 ^ (n * (t + 1)) := by ring
  have hcm : op114_a2_choose m (n + 1) * c t ^ (n + 1) % 3 = op114_a2_choose m (n + 1) % 3 := by
    rw [Nat.mul_mod, hcp, Nat.mul_one, Nat.mod_mod]
  rw [hcell.1, hsum, hterm, hshape,
    sz1_gstDigit_eq_digit3 (op114_n03c_block t m n +
      op114_a2_choose m (n + 1) * c t ^ (n + 1) * 3 ^ (n * (t + 1))) (n * (t + 1)),
    sz1_gstDigit_eq_digit3 (op114_n03c_block t m n) (n * (t + 1)),
    sz2_digit_add_pow,
    Nat.add_mod (digit3 (op114_n03c_block t m n) (n * (t + 1))) (op114_a2_choose m (n + 1) * c t ^ (n + 1)) 3,
    hcm,
    Nat.add_mod (digit3 (op114_n03c_block t m n) (n * (t + 1))) (op114_a2_choose m (n + 1)) 3]

/-- THE ENTRY ROW OF THE PARENT WORLD: row `k + n (s+k+1)` of the parent world `Q s (1 + 3^k m)` — the first row
where the chart number of order n may fail — is the digit of the chart number of order n plus the next coefficient
`C(m, n+1)` modulo three.  LABEL: NEW (`op114_n03c_parent_rows` at order n+1 × the multiplier is a unit mod 3). -/
-- LABEL: NEW
theorem op114_n03c_parent_entry_row (s k m n : Nat) (hs : 1 ≤ s) :
    gstDigit (gstNavigationConstant s (1 + 3 ^ k * m)) (k + n * (s + k + 1)) =
      (gstDigit (op114_n03c_chartNumber s k m n) (n * (s + k + 1)) + op114_a2_choose m (n + 1)) % 3 := by
  have hrow : n * (s + k + 1) < (n + 1) * (s + k + 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega : n < n + 1) (by omega : 0 < s + k + 1)
  have hrows := op114_n03c_parent_rows s k m (n + 1) (n * (s + k + 1)) hs hrow
  have hc : c (s + k) % 3 = 1 := op114_n03c_aux_c_mod_three (s + k) (by omega)
  have hcp : c (s + k) ^ (n + 1) % 3 = 1 := by
    rw [Nat.pow_mod, hc, Nat.one_pow]
  have hA : (1 + 3 ^ (s + 1) * c s) % 3 = 1 := by
    have hz : 3 ^ (s + 1) % 3 = 0 := by
      rw [Nat.pow_succ, Nat.mul_mod, Nat.mod_self, Nat.mul_zero, Nat.zero_mod]
    rw [Nat.add_mod, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod, Nat.add_zero]
  have hcm : (1 + 3 ^ (s + 1) * c s) * (op114_a2_choose m (n + 1) * c (s + k) ^ (n + 1)) % 3 =
      op114_a2_choose m (n + 1) % 3 := by
    simp only [Nat.mul_mod, hA, Nat.one_mul, hcp, Nat.mul_one, Nat.mod_mod]
  have hsum : op114_n03c_block (s + k) m (n + 1) = op114_n03c_block (s + k) m n + op114_n03c_term (s + k) m (n + 1) :=
    op114_a2_sum_succ (op114_n03c_term (s + k) m) n
  have hterm : op114_n03c_term (s + k) m (n + 1) =
      op114_a2_choose m (n + 1) * 3 ^ (n * (s + k + 1)) * c (s + k) ^ (n + 1) := by
    unfold op114_n03c_term
    have e : (s + k + 1) * (n + 1) = n * (s + k + 1) + (s + k + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (s + k + 1) n]
    have e' : n * (s + k + 1) + (s + k + 1) - (s + k) - 1 = n * (s + k + 1) := by omega
    rw [e, e']
  have hsplit : op114_n03c_chartNumber s k m (n + 1) =
      op114_n03c_chartNumber s k m n +
        (1 + 3 ^ (s + 1) * c s) * (op114_a2_choose m (n + 1) * c (s + k) ^ (n + 1)) * 3 ^ (n * (s + k + 1)) := by
    unfold op114_n03c_chartNumber
    rw [hsum, hterm]
    ring
  rw [hrows.1, hsplit,
    sz1_gstDigit_eq_digit3 (op114_n03c_chartNumber s k m n +
      (1 + 3 ^ (s + 1) * c s) * (op114_a2_choose m (n + 1) * c (s + k) ^ (n + 1)) * 3 ^ (n * (s + k + 1)))
      (n * (s + k + 1)),
    sz1_gstDigit_eq_digit3 (op114_n03c_chartNumber s k m n) (n * (s + k + 1)),
    sz2_digit_add_pow,
    Nat.add_mod (digit3 (op114_n03c_chartNumber s k m n) (n * (s + k + 1)))
      ((1 + 3 ^ (s + 1) * c s) * (op114_a2_choose m (n + 1) * c (s + k) ^ (n + 1))) 3,
    hcm,
    Nat.add_mod (digit3 (op114_n03c_chartNumber s k m n) (n * (s + k + 1))) (op114_a2_choose m (n + 1)) 3]

/-- ORDER TWO IS THE ECHO NUMBER OF N02A (seeded form): on the rows `≤ 2s+1` the chart number of order two is the
seed tail plus N02A's echo number; the block law at order two reaches the row `2 (s+k+1) ≥ 2s + 4`, beyond the echo
window.  LABEL: NEW (`op114_b4_sum_two` × `op114_b4_choose_one` × N02A's `op114_n02a_echo`; the echo congruence is not
restated). -/
-- LABEL: NEW
theorem op114_n03c_echo_two (s k m : Nat) (hs : 1 ≤ s) :
    op114_n03c_chartNumber s k m 2 % 3 ^ (2 * s + 2) =
      (c s / 3 ^ k + op114_n02a_echo s k m) % 3 ^ (2 * s + 2) := by
  have hblock2 : op114_n03c_block (s + k) m 2 =
      m * c (s + k) + op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2 := by
    unfold op114_n03c_block
    rw [op114_b4_sum_two]
    unfold op114_n03c_term
    rw [op114_b4_choose_one]
    have e1 : (s + k + 1) * 1 - (s + k) - 1 = 0 := by
      rw [Nat.mul_one]
      omega
    have e2 : (s + k + 1) * 2 - (s + k) - 1 = s + k + 1 := by
      rw [Nat.mul_two]
      omega
    rw [e1, e2, Nat.pow_zero, Nat.mul_one, Nat.pow_one]
  have hprod : 3 ^ (s + 1) * 3 ^ (s + k + 1) = 3 ^ (2 * s + k + 2) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hd : 3 ^ (2 * s + 2) ∣ 3 ^ (s + 1) * 3 ^ (s + k + 1) := by
    rw [hprod]
    exact Nat.pow_dvd_pow 3 (by omega : 2 * s + 2 ≤ 2 * s + k + 2)
  have hzero : (3 ^ (s + 1) * c s * (op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2)) % 3 ^ (2 * s + 2) = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    have heq : 3 ^ (s + 1) * c s * (op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2) =
        (3 ^ (s + 1) * 3 ^ (s + k + 1)) * (c s * (op114_a2_choose m 2 * c (s + k) ^ 2)) := by ring
    rw [heq]
    exact dvd_mul_of_dvd_left hd _
  have hA : (1 + 3 ^ (s + 1) * c s) * (op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2) % 3 ^ (2 * s + 2) =
      (op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2) % 3 ^ (2 * s + 2) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mod, hzero, Nat.add_zero, Nat.mod_mod]
  unfold op114_n03c_chartNumber op114_n02a_echo
  rw [hblock2,
    Nat.add_mod (c s / 3 ^ k) ((1 + 3 ^ (s + 1) * c s) * (m * c (s + k) +
      op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2)) (3 ^ (2 * s + 2)),
    Nat.add_mod (c s / 3 ^ k) (m * c (s + k) * (1 + 3 ^ (s + 1) * c s) +
      op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2) (3 ^ (2 * s + 2)),
    Nat.mul_add (1 + 3 ^ (s + 1) * c s) (m * c (s + k)) (op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2),
    Nat.add_mod ((1 + 3 ^ (s + 1) * c s) * (m * c (s + k)))
      ((1 + 3 ^ (s + 1) * c s) * (op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2)) (3 ^ (2 * s + 2)),
    Nat.add_mod (m * c (s + k) * (1 + 3 ^ (s + 1) * c s))
      (op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2) (3 ^ (2 * s + 2)),
    hA,
    Nat.mul_comm (1 + 3 ^ (s + 1) * c s) (m * c (s + k))]

/-- ORDER TWO IS THE ECHO NUMBER OF N02A (uniform form): in a uniform chart (`4 c s < 3^k`, seed tail and seed zero)
the chart number of order two is N02A's echo number on the rows `≤ 2s+1`.  LABEL: NEW (`op114_n03c_echo_two`). -/
-- LABEL: NEW
theorem op114_n03c_echo_two_uniform (s k m : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) :
    op114_n03c_chartNumber s k m 2 % 3 ^ (2 * s + 2) = op114_n02a_echo s k m % 3 ^ (2 * s + 2) := by
  rw [op114_n03c_echo_two s k m hs, Nat.div_eq_of_lt (by omega : c s < 3 ^ k), Nat.zero_add]

/-! ## §5 The chart (1, 4): the orbit survivors of orders 1..4, kernel-decided -/

/-- THE ORBIT SURVIVORS of the chart (1, 4) among the origins `r < 81` at the orders 1, 2, 3 (calculation [8];
order 4 has the single survivor `r = 0`).  LABEL: NEW (definitional; data). -/
-- LABEL: NEW (definitional; data)
def op114_n03c_F_one_four : Nat → List Nat
  | 1 => [0, 7, 13, 21, 22, 25, 30, 37, 39, 43, 46, 48, 49, 52, 63, 64, 66, 73, 75]
  | 2 => [0, 13, 21, 22, 25, 66]
  | 3 => [0, 21, 66]
  | _ => []

/-- KERNEL-DECIDED TABLE of the chart (1, 4) at order 4: for every origin `r < 81` the chart number of order 4
`Y 4 = 64 · (C(r,1) c 5 + C(r,2) 3^6 c 5^2 + C(r,3) 3^12 c 5^3 + C(r,4) 3^18 c 5^4)` (seed tail and seed vanish:
`c 1 = 7`, `1 + 3^2 c 1 = 64`) has a gate cell at a row `< 24` exactly when `r ≠ 0`.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided table on 81 origins, 24 rows)
theorem op114_n03c_table_one_four :
    (List.range 81).all (fun r =>
      decide (((List.range 24).any (fun j =>
        op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r 4) j)) = decide (r ≠ 0))) = true := by
  decide

/-- KERNEL-DECIDED TABLES of the chart (1, 4) at orders 1, 2, 3: the origins `r < 81` whose orbit survives the
indices `< 6 n` are the listed ones.  LABEL: NEW (kernel-decided). -/
-- LABEL: NEW (kernel-decided tables on 81 origins, 6 / 12 / 18 rows)
theorem op114_n03c_table_one_four_orders :
    (List.range 81).all (fun r =>
      decide (((List.range 6).any (fun j =>
          op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r 1) j)) = decide (r ∉ op114_n03c_F_one_four 1) ∧
        ((List.range 12).any (fun j =>
          op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r 2) j)) = decide (r ∉ op114_n03c_F_one_four 2) ∧
        ((List.range 18).any (fun j =>
          op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 r 3) j)) = decide (r ∉ op114_n03c_F_one_four 3))) = true := by
  decide

/-- EVERY ORIGIN OF THE CHART (1, 4) BELOW 81 LEAVES THE BAD SET BY INDEX 23: for `1 ≤ m < 81` the parent orbit of
the chart `(1, 4, m)` has a Happy Gate at an index `< 24`.  LABEL: NEW (`op114_n03c_table_one_four` ×
`op114_n03c_gate_iff_cellB`). -/
-- LABEL: NEW
theorem op114_n03c_exit_one_four (m : Nat) (hm1 : 1 ≤ m) (hm : m < 81) :
    ∃ j, j < 24 ∧ GSTOmegaGatePolynomial (gstOmega 1 4 m j) = 0 := by
  have hall := (List.all_eq_true).1 op114_n03c_table_one_four
  have hr : ((List.range 24).any (fun j =>
      op114_n03c_cellB ((4 * (c 1 % 3 ^ 4)) / 3 ^ 4) (op114_n03c_chartNumber 1 4 m 4) j)) = decide (m ≠ 0) :=
    decide_eq_true_iff.1 (hall m (List.mem_range.2 hm))
  have htrue : decide (m ≠ 0) = true := decide_eq_true_iff.2 (by omega)
  obtain ⟨j, hjmem, hj⟩ := List.any_eq_true.1 (hr.trans htrue)
  have hj24 : j < 24 := (List.mem_range.1 hjmem)
  exact ⟨j, hj24, (op114_n03c_gate_iff_cellB 1 4 m 4 j (by decide) (by omega)).2 hj⟩

/-- No origin `1 ≤ m < 81` of the chart (1, 4) carries a complete-bad orbit, and the parent world of each such chart
has a Navigation witness.  LABEL: NEW (`op114_n03c_exit_one_four` × L6973). -/
-- LABEL: NEW
theorem op114_n03c_not_bad_one_four (m : Nat) (hm1 : 1 ≤ m) (hm : m < 81) :
    ¬ GSTOmegaInfiniteBadTrace 1 4 m ∧ GSTNavigationWitness (gstNavigationConstant 1 (1 + 3 ^ 4 * m)) := by
  obtain ⟨j, -, h0⟩ := op114_n03c_exit_one_four m hm1 hm
  exact ⟨fun hbad => hbad j h0, gst_omega_gate_zero_closes_parent 1 4 m (by decide) ⟨j, h0⟩⟩

/-! ## §6 Axiom audit -/

#print axioms op114_n03c_aux_c_mod_three
#print axioms op114_n03c_aux_block_T
#print axioms op114_n03c_child_congr
#print axioms op114_n03c_child_cell
#print axioms op114_n03c_block_mono
#print axioms op114_n03c_block_law
#print axioms op114_n03c_parent_cell
#print axioms op114_n03c_parent_rows
#print axioms op114_n03c_exit_iff
#print axioms op114_n03c_gate_iff_cellB
#print axioms op114_n03c_bad_prefix_iff
#print axioms op114_n03c_order_agree
#print axioms op114_n03c_orbit_cell
#print axioms op114_n03c_bad_trace_iff
#print axioms op114_n03c_exit_of_cell
#print axioms op114_n03c_entry_row
#print axioms op114_n03c_parent_entry_row
#print axioms op114_n03c_echo_two
#print axioms op114_n03c_echo_two_uniform
#print axioms op114_n03c_table_one_four
#print axioms op114_n03c_table_one_four_orders
#print axioms op114_n03c_exit_one_four
#print axioms op114_n03c_not_bad_one_four
