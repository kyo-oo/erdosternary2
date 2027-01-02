-- Operation 114, seat N02A (round 2: the parent orbit on the chart): THE ECHO NUMBER OF THE PARENT ORBIT.
-- Repository mathematics only (GST framework): the monolith `ErdosTernary2.lean` (`c` L255, `gstCarry` L4766,
-- `gstDigit` L4769, `gstNavigationConstant` L5102, `lte_identity` L371, `gstNavigationConstant_one` L5845,
-- `gst_navigation_decomposition` L5220, `gstNavigationConstant` parent recurrence L5378, `gstAffineMulCarry` L6777,
-- `gstOmega` L6870, `gst_omega_parent_projection` L6925, `gst_omega_gate_polynomial_zero_iff` L6943,
-- `c_mod81_stable` L3061); the repunit chart of BX1 / A2 / B2 / B4 (`op114_bx1_display_zero`, `op114_a2_choose`,
-- `op114_b2_E_limit`, `op114_b4_row_law`, `op114_b4_T_two`); QW3 `op114_qw3_mul_mod_mul_right`; R2 (the parent-gate
-- shape `op114_r2_parent_gate`, the seeded gate `op114_r2_seeded_gate`, the residue lemmas); R6 (the parent fields of
-- the Ω∞ state, the bad-prefix form, the c-tower residue).
-- N4NumerologyForcingLaw is NOT imported: on the lane with Mathlib it fails at its line 514 (pre-check run
-- 53230521994: 40 files of the closure PASS, N4 FAILS at a rewrite), so none of its names is available here.  The
-- gate shape below is R2's `op114_r2_parent_gate N p` (`gstDigit N p = 2 ∧ (gstCarry N p = 0 ∨ gstCarry N p = 3)`,
-- the same cell as N4's `op114_n4_happy`), and the survivor list of the chart (1,4) is given explicitly; by
-- calculation it is N4's list `op114_n4_S2 4`.
-- Tactics: exact, obtain, intro, rw, unfold, show, calc; Mathlib inside proofs only: omega, ring (three
-- associative-identity steps), ac_rfl, decide on closed numerals (one bounded table over 81 classes with
-- four rows; every exponent the kernel sees is at most 3 ^ 4).  No sorry / admit / axiom / native_decide / set_option.
-- Every theorem is preceded by a `-- LABEL: NEW (...)` line.
--
-- THE PARENT ORBIT ON THE CHART.  A chart (s, k, m) (s ≥ 1) has the parent `Q s (1 + 3^k m)` and the child
-- `T = Q (s+k) m`, where `Q t n = gstNavigationConstant t n`.  The Ω∞ orbit `gstOmega s k m j` reads the parent's
-- GST graph at position `k + j`; its parent cell is the cell of the seeded value `X = c s / 3^k + 4^(3^s) T` with the
-- bridge seed `ε = (4 * (c s % 3^k)) / 3^k`: digit `gstDigit X j`, carry `gstAffineMulCarry 4 ε X j`
-- (`op114_r6_parent_digit_eq`, `op114_r6_parent_carry_eq`; R2's `op114_r2_seeded_gate ε X j`).  The multiplier is
-- `4^(3^s) = 1 + 3^(s+1) c s` (`lte_identity`), so `X = c s / 3^k + T + 3^(s+1) c s T` (the echo split L7304): the
-- child plus its ECHO, shifted by one block.  This file evaluates the echo on rows `0 .. 2s+1`.
--
-- THE ECHO NUMBER of the chart:
--   `op114_n02a_echo s k m = m * c (s+k) * (1 + 3^(s+1) * c s) + C(m,2) * 3^(s+k+1) * c (s+k)^2`.
-- THE ECHO CONGRUENCE (every chart with `s ≥ 1`, uniform or not, every `k`, every `m`):
-- `4^(3^s) * Q (s+k) m ≡ echo (mod 3^(2s+2))`.
-- Hence at every index `j ≤ 2s+1` the parent cell is the cell of ONE number: in a uniform chart (`4 * c s < 3^k`, where
-- `c s / 3^k = 0` and the seed vanishes) it is the plain digit and carry of the echo number; in general it is the
-- digit of `c s / 3^k + echo` and its seeded carry.  So the parent has a Happy Gate at an index `j ≤ 2s+1` of a
-- uniform chart iff the echo number has digit two with carry zero or three at row `j`.
-- The first block `j ≤ s` is the linear odometer `m * c s` (N4 `op114_n4_uniform_pair`, not imported): the echo number
-- is `m * c s` modulo `3^(s+1)` (§1, last theorem) -- the consistency of the echo number with the first-block law,
-- which is not restated.  The echo block `s+1 ≤ j ≤ 2s+1` is the content of this file.
--
-- CALCULATION FIRST (scripts/swarm/calc/N02AEchoNumberLaw.py, `python3 -I`, ALL CHECKS PASS; modular arithmetic:
-- `Z m mod 3^L = (64^m mod (9·3^L) − 1) / 9`, `Q t n mod 3^L = (4^(3^t n) mod 3^(L+t+1) − 1) / 3^(t+1)`, the tower
-- `c t mod 3^L` by its recursion; `gstAffineMulCarry 4 ε X j = (ε + 4 * (X mod 3^j)) / 3^j` read off L6777):
--   uniform thresholds `4 * c s < 3^k` hold from k = 4 (s = 1), 10 (s = 2), 32 (s = 3), 99 (s = 4), 302 (s = 5), 915 (s = 6);
--   `Q t n = Z (3^(t−1) n) / 3^(t−1)`, `c t = Q t 1 = E_(t−1)`: verified for t ≤ 7, L ≤ 11, five n each;
--   `4^(3^s) = 1 + 3^(s+1) c s` (s ≤ 8);  the parent display `Q s (1 + 3^k m) = c s + 3^k 4^(3^s) Q (s+k) m`:
--     18876 charts (s ≤ 6, k ≤ 13, m < 3^5);
--   the parent rows: row `k+j` of the parent has the digit of `X` and the seeded carry of `X` (`j ≤ 2s+1`): 169884 cells;
--     the repository's `gstAffineMulCarry 4 ε X j` equals the chart form `(4 (X mod 3^j) + ε − (4X + ε) mod 3^j) / 3^j`
--     on every cell;  the seed `ε = (4 (c s mod 3^k)) / 3^k` for s = 1..4, k = 1..6:  s = 1: 1 3 1 0 0 0;  s = 2: 1 3 2 3 3 1;
--     s = 3: 1 3 2 0 1 0;  s = 4: 1 3 2 0 2 2;
--   THE ECHO CONGRUENCE `4^(3^s) Q (s+k) m ≡ echo (mod 3^(2s+2))`: 18876 charts, uniform or not; the two-term display
--     underneath, `Q t m ≡ m c t + C(m,2) 3^(t+1) c t^2 (mod 3^(2t+2))`: 1936 worlds (t ≤ 8, m < 3^5); the linear part
--     alone fails above row t (t = 3, m = 2: `Q 3 2 mod 3^8 = 3434`, `2 c 3 mod 3^8 = 2381`, the two terms give 3434);
--   UNIFORM CHARTS: the parent cell at row `k+j` equals the cell of the echo number at row `j` for `j ≤ 2s+1`:
--     15488 cells (s = 1 with k = 4..13, s = 2 with k = 10..13, m < 3^5);
--   the echo number is `m * c s` modulo `3^(s+1)`: 18876 charts;
--   THE ECHO TABLE of the world s = 1 (every uniform cut k ≥ 4): `c (1+k) ≡ 16 (mod 81)`, `1 + 9 c 1 = 64`,
--     `3^(k+2) ≡ 0 (mod 81)`, so `echo ≡ 16 · 64 · m = 52 m (mod 81)` (k = 4..13, m < 81).  The classes `r` mod 81
--     whose echo number `52 r` has no Happy Gate in rows 0..3 (digit two with carry 0 or 3) are the 30 classes
--       0, 7, 9, 10, 13, 16, 19, 21, 22, 25, 27, 30, 34, 36, 37, 39, 43, 46, 48, 49, 52, 57, 61, 63, 64, 66, 67, 73, 75, 76:
--     exactly N4's two-block survivor list `op114_n4_S2 4` (the same classes read on the parent `Q 1 (1 + 3^4 r)`
--     at rows 4..7; this is the list `op114_n02a_survivors_one_four` of §4).  First Happy Gate row of `52 r` over the
--     81 classes: row 0 for 27, row 1 for 9, row 2 for 9,
--     row 3 for 6, none for 30.  The first block alone (rows 0..1 of `7 m`, since `52 ≡ 7 (mod 9)`) keeps 45 classes
--     (`r mod 9` in {0, 1, 3, 4, 7} = `op114_n4_S1 1 4`); the echo block removes 15 of them (9 at row 2, 6 at row 3:
--     1, 3, 4, 12, 18, 28, 31, 40, 45, 54, 55, 58, 70, 72, 79).
--   THE ECHO TABLE of the world s = 2 (every uniform cut k ≥ 10): `echo ≡ 286 m (mod 729)`; 184 of the 729 classes have
--     no Happy Gate in rows 0..5 (the first block alone keeps 324; rows 0..3: 270; rows 0..4: 222); the survivors
--     reduce modulo 27 to `r mod 27` in {0, 1, 3, 4, 7, 9, 12, 16, 19, 21, 22, 25} = `op114_n4_S1 2 10`.
--
-- DUPLICATE CHECK (bash dupcheck.sh on "echo|Echo|uniform|seeded", "gstNavigationConstant s \(1|general_recurrence|
-- affine_split", "2 \* s \+ 2\) | % 3 \^ \(2 \*", "parentDigit = gstDigit|parentCarry = gstCarry|parentCarry =
-- gstAffineMulCarry", "op114_b2_E .* gstNavigationConstant|gstNavigationConstant .* op114_b2_E|op114_bx1_Z .*
-- gstNavigationConstant|gstNavigationConstant .* op114_bx1_Z", "= 52 \*|52 \* m|% 81 = |c_mod81_stable",
-- "gst_omega_parent_projection|op114_r6_parent_digit_eq|op114_r6_parent_carry_eq|mul_mod_mul_right"; the digests
-- digest-N2-N6-index.md and the headers of N4, N8, R2, R6, R7 read):
--   nearest existing statements --
--   `lte_identity` (L371): `4^(3^s) = 1 + 3^(s+1) c s` -- the multiplier identity; USED, not restated.
--   `gst_navigation_constant_general_recurrence` (L5378): `Q s (1 + 3^k m) = c s + 3^k 4^(3^s) Q (s+k) m` -- the parent
--     display; USED through the parent fields of R6, not restated.
--   `gst_omega_affine_tail_block_echo` (L7304): `z + 4^(3^s) T = z + T + 3^(s+1) c s T`, an exact identity on the
--     child `T` with no evaluation of `T` and no modulus; R7 `op114_r7_first_block_digit/_carry`: inside the first block
--     (`j ≤ s`) the echo term is silent.  This file evaluates the echo term on rows `0 .. 2s+1`.
--   `gst_navigation_affine_product_state` (L5628), `gst_omega_parent_projection` (L6925), R6 `op114_r6_parent_digit_eq` /
--   `op114_r6_parent_carry_eq`: the parent cell as the cell of `X = c s / 3^k + 4^(3^s) T` with the seed -- the form
--     with the child inside; this file replaces `X` by a closed number (the echo number) on rows `≤ 2s+1`.
--   R6 `op114_r6_first_block_residue/_digit/_carry` (rows `j ≤ s`, the linear odometer), N4 `op114_n4_uniform_pair`
--     (uniform charts, rows `j ≤ s`), N4 `op114_n4_two_block_4` (the chart (1,4) through the window bridge; N4 does
--     not compile on the lane), N8 `op114_n8_uniform_r2_exit0` (row 0 of residue-two origins): first block or single
--     row; R2 `op114_r2_parent_gate` (the parent-gate shape, used here as the cell of the echo number).
--   B4 `op114_b4_row_law` / `op114_b4_T_two`: the row law of the repunit `Z_(u 3^j)`; the only bridge between the
--     repunit and the Navigation constant on the branch is R8 `op114_r8_nav_one_eq_Z` (`Q 1 b = Z b`).  The bridges
--     `Q (j+1) n = Z (n 3^j) / 3^j` and `c (j+1) = E_j` and the two-term display of `Q t m` are proved here as
--     auxiliary lemmas (`op114_n02a_aux_*`; the public display of a chart world belongs to seat N02B).
--   QW3 `op114_qw3_mul_mod_mul_right`: `(a * b) % (a * n) = a * (b % n)` -- USED, not restated.
--   Why every theorem below is new: the echo number, the congruence modulo `3^(2s+2)` (rows `s+1 .. 2s+1`, every
--   chart), the parent cell as the cell of one closed number at every index `≤ 2s+1` (seeded form and uniform form),
--   the gate criterion (gate polynomial, R2's seeded gate, R2's parent-gate shape), the bad-prefix criterion, and the
--   tables `52 m` / `286 m` exist in no file of the branch that compiles on the lane; the `52 m` table is N4's survivor
--   list re-derived from the echo number, and `op114_n02a_chart_one_four` is N4's two-block dichotomy of the chart
--   (1,4) on the lane.
--
-- CONTENTS:
--   §0 auxiliary bridges (`c (j+1) = E_j`, `Z (n 3^j) = 3^j Q (j+1) n`, the two-term display of `Q t m`, two modular steps)
--   §1 THE ECHO CONGRUENCE and its first-block consistency
--   §2 THE PARENT CELL: the seeded form (every chart) and the uniform form; the parent rows; the `digit3` form
--   §3 GATES: the gate polynomial, R2's seeded gate, R2's parent-gate shape, the bad prefix through row `2s+1`
--   §4 THE WORLD s = 1: `echo ≡ 52 m (mod 81)`, the gate-free table of `52 m` (the kernel-decided survivor list,
--      equal to N4's `op114_n4_S2 4` by calculation), and the two-block dichotomy of the chart (1,4)
-- NOT IN THIS FILE: rows above `2s+1` (the modulus `3^(2s+2)` of the echo congruence decides exactly the rows
--   `0 .. 2s+1`; the higher rows need the higher-order terms of the child), the trits of `c (s+k)` (the echo number
--   contains them), and any statement about where a Happy Gate must occur.
-- THE TARGET IS NOT PROVED HERE.  Residual termination (`GSTResidualOmegaTermination`, L7058) is not proved; the
-- exact remaining statement is R2's seeded reflection `op114_r2_seeded_reflection s k m` (a child Happy Gate somewhere
-- in `Q (s+k) m` forces a seeded parent Happy Gate somewhere in `c s / 3^k + 4^(3^s) Q (s+k) m`) at the indices ABOVE
-- `2s+1` of the uniform charts and at every index of the non-uniform charts; this file decides the parent cell at the
-- indices `≤ 2s+1` of every chart and says nothing about the others.
import ErdosTernary2
import BX1RepunitReductionLaw
import A2BinomialLaw
import B2SpineLaw
import B4ZoneLaw
import QW3DualityCriterionLaw
import R2TerminationExplicitLaw
import R6OdometerLocalityLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 0. Auxiliary bridges between the repunit chart and the Navigation constant -/

/-- Bridge: `c (j + 1) = E_j`, the tower constant of level `j+1` is B2's chart unit `E_j = Z_(3^j) / 3^j`
(`c (j+1) = Q (j+1) 1 = (4^(3^(j+1)) − 1) / 3^(j+2)` and `op114_b2_E_limit`).
LABEL: NEW (auxiliary; `gstNavigationConstant_one` + `gst_navigation_decomposition` + `op114_b2_E_limit`). -/
-- LABEL: NEW (auxiliary bridge; gstNavigationConstant_one + gst_navigation_decomposition + op114_b2_E_limit)
theorem op114_n02a_aux_c_E (j : Nat) : c (j + 1) = op114_b2_E j := by
  have h1 : gstNavigationConstant (j + 1) 1 = c (j + 1) := gstNavigationConstant_one (j + 1) (by omega)
  have h2 : 4 ^ (3 ^ (j + 1) * 1) = 1 + 3 ^ (j + 1 + 1) * gstNavigationConstant (j + 1) 1 :=
    gst_navigation_decomposition (j + 1) 1 (by omega)
  have h3 : op114_b2_E j = (4 ^ (3 ^ (j + 1)) - 1) / 3 ^ (j + 2) := op114_b2_E_limit j
  have hp : 3 ^ (j + 1) * 1 = 3 ^ (j + 1) := Nat.mul_one _
  have hp2 : 3 ^ (j + 1 + 1) = 3 ^ (j + 2) := by
    rw [show j + 1 + 1 = j + 2 by omega]
  rw [hp, h1, hp2] at h2
  have hsub : 4 ^ (3 ^ (j + 1)) - 1 = 3 ^ (j + 2) * c (j + 1) := by
    rw [h2]
    omega
  rw [h3, hsub]
  have hpos : 0 < 3 ^ (j + 2) := Nat.pow_pos (by decide)
  have hdm := Nat.div_add_mod (3 ^ (j + 2) * c (j + 1)) (3 ^ (j + 2))
  have hz : (3 ^ (j + 2) * c (j + 1)) % 3 ^ (j + 2) = 0 := Nat.mod_eq_zero_of_dvd ⟨c (j + 1), rfl⟩
  rw [hz, Nat.add_zero] at hdm
  exact (Nat.eq_of_mul_eq_mul_left hpos hdm).symm

/-- Bridge: `Z_(n·3^j) = 3^j · Q (j+1) n`, the repunit of the shifted origin is the shifted Navigation constant
(`4^(3 (n 3^j)) = 1 + 9 Z_(n 3^j)` by `op114_bx1_display_zero`, `4^(3^(j+1) n) = 1 + 3^(j+2) Q (j+1) n` by
`gst_navigation_decomposition`, and `3 (n 3^j) = 3^(j+1) n`).
LABEL: NEW (auxiliary; generalises R8 `op114_r8_nav_one_eq_Z` from `j = 0` to every chart `j`). -/
-- LABEL: NEW (auxiliary bridge; op114_bx1_display_zero + gst_navigation_decomposition)
theorem op114_n02a_aux_Z_nav (j n : Nat) :
    op114_bx1_Z (n * 3 ^ j) = 3 ^ j * gstNavigationConstant (j + 1) n := by
  have hZ := op114_bx1_display_zero (n * 3 ^ j)
  have hQ := gst_navigation_decomposition (j + 1) n (by omega)
  have hp : 3 * (n * 3 ^ j) = 3 ^ (j + 1) * n := by
    rw [Nat.pow_succ]
    ring
  rw [hp] at hZ
  rw [hQ] at hZ
  have hpow : 3 ^ (j + 1 + 1) = 9 * 3 ^ j := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, show (3 : Nat) * 3 = 9 from rfl, Nat.mul_comm]
  rw [hpow] at hZ
  rw [Nat.mul_assoc] at hZ
  exact (Nat.eq_of_mul_eq_mul_left (show (0 : Nat) < 9 by decide) (Nat.add_left_cancel hZ)).symm

/-- Modular step: a common factor `3^p` of a congruence may be cancelled (`(3^p a) % (3^p N) = (3^p b) % (3^p N)`
implies `a % N = b % N`).  LABEL: NEW (auxiliary; QW3 `op114_qw3_mul_mod_mul_right`). -/
-- LABEL: NEW (auxiliary; QW3 op114_qw3_mul_mod_mul_right)
theorem op114_n02a_aux_cancel (p N a b : Nat) (hN : 0 < N)
    (h : (3 ^ p * a) % (3 ^ p * N) = (3 ^ p * b) % (3 ^ p * N)) : a % N = b % N := by
  have hp : 0 < 3 ^ p := Nat.pow_pos (by decide)
  rw [op114_qw3_mul_mod_mul_right (3 ^ p) a N hp hN,
    op114_qw3_mul_mod_mul_right (3 ^ p) b N hp hN] at h
  exact Nat.eq_of_mul_eq_mul_left hp h

/-- Modular step: a congruence `a ≡ b (mod 3^p)` may be multiplied by `3^p` (`u` any factor):
`(3^p u a) % 3^(p+p) = (3^p u b) % 3^(p+p)`.  LABEL: NEW (auxiliary; QW3 `op114_qw3_mul_mod_mul_right`). -/
-- LABEL: NEW (auxiliary; QW3 op114_qw3_mul_mod_mul_right)
theorem op114_n02a_aux_scale (p u a b : Nat) (h : a % 3 ^ p = b % 3 ^ p) :
    (3 ^ p * u * a) % 3 ^ (p + p) = (3 ^ p * u * b) % 3 ^ (p + p) := by
  have hp : 0 < 3 ^ p := Nat.pow_pos (by decide)
  have hpow : 3 ^ (p + p) = 3 ^ p * 3 ^ p := Nat.pow_add 3 p p
  have hprod : ∀ y : Nat, 3 ^ p * u * y % 3 ^ (p + p) = 3 ^ p * (u * y % 3 ^ p) := by
    intro y
    rw [hpow, Nat.mul_assoc, op114_qw3_mul_mod_mul_right (3 ^ p) (u * y) (3 ^ p) hp hp]
  have hmul : ∀ x : Nat, u * x % 3 ^ p = u * (x % 3 ^ p) % 3 ^ p := by
    intro x
    have hsrc : u * (3 ^ p * (x / 3 ^ p) + x % 3 ^ p) = u * x :=
      congrArg (fun t => u * t) (Nat.div_add_mod x (3 ^ p))
    rw [Nat.mul_add] at hsrc
    have hsrc' : u * (x % 3 ^ p) + 3 ^ p * (u * (x / 3 ^ p)) = u * x := by
      rw [Nat.mul_left_comm, Nat.add_comm]
      exact hsrc
    calc u * x % 3 ^ p = (u * (x % 3 ^ p) + 3 ^ p * (u * (x / 3 ^ p))) % 3 ^ p := by rw [← hsrc']
      _ = (u * (x % 3 ^ p)) % 3 ^ p := Nat.add_mul_mod_self_left _ _ _
  rw [hprod a, hmul a, h, ← hmul b, ← hprod b]

/-- The two-term display of a world below its own echo row: `Q t m ≡ m · c t + C(m,2) · 3^(t+1) · c t^2 (mod 3^(2t+2))`
for `t ≥ 1` (B4's row law `op114_b4_row_law` at order two on the chart `j = t−1`, divided by `3^j`).
LABEL: NEW (auxiliary; the public display of a chart world belongs to seat N02B). -/
-- LABEL: NEW (auxiliary; op114_b4_row_law + op114_b4_T_two + the two bridges)
theorem op114_n02a_aux_two_term (t m : Nat) (ht : 1 ≤ t) :
    gstNavigationConstant t m % 3 ^ (2 * t + 2) =
      (m * c t + op114_a2_choose m 2 * 3 ^ (t + 1) * c t ^ 2) % 3 ^ (2 * t + 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have hE : c (j + 1) = op114_b2_E j := op114_n02a_aux_c_E j
  have hZ : op114_bx1_Z (m * 3 ^ j) = 3 ^ j * gstNavigationConstant (j + 1) m := op114_n02a_aux_Z_nav j m
  have hrow := op114_b4_row_law m j 2
  have hmod : (2 + 1) * (j + 2) - 2 = j + (2 * (j + 1) + 2) := by omega
  have hpow : 3 ^ (j + (2 * (j + 1) + 2)) = 3 ^ j * 3 ^ (2 * (j + 1) + 2) := Nat.pow_add 3 _ _
  have hT : op114_b4_T m j 2 (op114_b2_E j) =
      3 ^ j * (m * c (j + 1) + op114_a2_choose m 2 * 3 ^ (j + 1 + 1) * c (j + 1) ^ 2) := by
    rw [op114_b4_T_two, hE]
    have hp2 : 3 ^ (2 * j + 2) = 3 ^ j * 3 ^ (j + 1 + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hp2]
    ring
  rw [hmod, hpow, hZ, hT] at hrow
  exact op114_n02a_aux_cancel j (3 ^ (2 * (j + 1) + 2)) (gstNavigationConstant (j + 1) m)
    (m * c (j + 1) + op114_a2_choose m 2 * 3 ^ (j + 1 + 1) * c (j + 1) ^ 2) (Nat.pow_pos (by decide)) hrow

/-! ## 1. The echo congruence -/

/-- THE ECHO NUMBER of the chart `(s, k, m)`: the child's linear part `m · c (s+k)` together with its echo
`3^(s+1) c s · m c (s+k)` (the multiplier `1 + 3^(s+1) c s`), plus the quadratic term of the child
`C(m,2) · 3^(s+k+1) · c (s+k)^2` on A2's coefficient.  LABEL: NEW (definitional). -/
-- LABEL: NEW (definitional)
def op114_n02a_echo (s k m : Nat) : Nat :=
  m * c (s + k) * (1 + 3 ^ (s + 1) * c s) + op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2

/-- THE ECHO CONGRUENCE: for every chart (`s ≥ 1`, every `k`, uniform or not, every `m`) the affine product of the child,
`4^(3^s) · Q (s+k) m`, is the echo number modulo `3^(2s+2)`.  Rows `0 .. 2s+1` of the product are the rows of the
echo number.  LABEL: NEW (`lte_identity` + `op114_n02a_aux_two_term` + `op114_n02a_aux_scale`). -/
-- LABEL: NEW (lte_identity + op114_n02a_aux_two_term + op114_n02a_aux_scale)
theorem op114_n02a_echo_congr (s k m : Nat) (hs : 1 ≤ s) :
    (4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) % 3 ^ (2 * s + 2) =
      op114_n02a_echo s k m % 3 ^ (2 * s + 2) := by
  have hA : 4 ^ (3 ^ s) = 1 + 3 ^ (s + 1) * c s := lte_identity s hs
  have hW := op114_n02a_aux_two_term (s + k) m (by omega)
  have hdvd1 : 3 ^ (s + 1) ∣ 3 ^ (2 * (s + k) + 2) := Nat.pow_dvd_pow 3 (by omega)
  have hdvd2 : 3 ^ (2 * s + 2) ∣ 3 ^ (2 * (s + k) + 2) := Nat.pow_dvd_pow 3 (by omega)
  have hdvd3 : 3 ^ (s + 1) ∣ 3 ^ (s + k + 1) := Nat.pow_dvd_pow 3 (by omega)
  have hW1 : gstNavigationConstant (s + k) m % 3 ^ (s + 1) = (m * c (s + k)) % 3 ^ (s + 1) := by
    rw [← Nat.mod_mod_of_dvd (gstNavigationConstant (s + k) m) hdvd1, hW, Nat.mod_mod_of_dvd _ hdvd1,
      Nat.add_mod]
    have hzero : (op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2) % 3 ^ (s + 1) = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      obtain ⟨d, hd⟩ := hdvd3
      exact ⟨d * (op114_a2_choose m 2 * c (s + k) ^ 2), by rw [hd]; ac_rfl⟩
    rw [hzero, Nat.add_zero, Nat.mod_mod]
  have hW2 : gstNavigationConstant (s + k) m % 3 ^ (2 * s + 2) =
      (m * c (s + k) + op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2) % 3 ^ (2 * s + 2) := by
    rw [← Nat.mod_mod_of_dvd (gstNavigationConstant (s + k) m) hdvd2, hW, Nat.mod_mod_of_dvd _ hdvd2]
  have hscale0 := op114_n02a_aux_scale (s + 1) (c s) (gstNavigationConstant (s + k) m) (m * c (s + k)) hW1
  have hN : (3 : Nat) ^ ((s + 1) + (s + 1)) = 3 ^ (2 * s + 2) := by
    congr 1
    omega
  rw [hN] at hscale0
  have hstep : (1 + 3 ^ (s + 1) * c s) * gstNavigationConstant (s + k) m =
      gstNavigationConstant (s + k) m + 3 ^ (s + 1) * c s * gstNavigationConstant (s + k) m := by
    rw [Nat.add_mul, Nat.one_mul]
  have hid : m * c (s + k) + op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2 +
        3 ^ (s + 1) * c s * (m * c (s + k)) = op114_n02a_echo s k m := by
    unfold op114_n02a_echo
    ring
  calc (4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) % 3 ^ (2 * s + 2)
      = ((1 + 3 ^ (s + 1) * c s) * gstNavigationConstant (s + k) m) % 3 ^ (2 * s + 2) := by rw [hA]
    _ = (gstNavigationConstant (s + k) m + 3 ^ (s + 1) * c s * gstNavigationConstant (s + k) m) % 3 ^ (2 * s + 2) := by
      rw [hstep]
    _ = (gstNavigationConstant (s + k) m % 3 ^ (2 * s + 2) +
          (3 ^ (s + 1) * c s * gstNavigationConstant (s + k) m) % 3 ^ (2 * s + 2)) % 3 ^ (2 * s + 2) :=
      Nat.add_mod _ _ _
    _ = ((m * c (s + k) + op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2) % 3 ^ (2 * s + 2) +
          (3 ^ (s + 1) * c s * (m * c (s + k))) % 3 ^ (2 * s + 2)) % 3 ^ (2 * s + 2) := by
      rw [hW2, hscale0]
    _ = (m * c (s + k) + op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2 +
          3 ^ (s + 1) * c s * (m * c (s + k))) % 3 ^ (2 * s + 2) :=
      (Nat.add_mod _ _ _).symm
    _ = op114_n02a_echo s k m % 3 ^ (2 * s + 2) := by rw [hid]

/-- The seeded value of R2 is the seed plus the echo number below `3^(2s+2)` rows (the congruence read on `X`).
LABEL: NEW (op114_n02a_echo_congr). -/
-- LABEL: NEW (op114_n02a_echo_congr)
theorem op114_n02a_seeded_congr (s k m : Nat) (hs : 1 ≤ s) :
    (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) % 3 ^ (2 * s + 2) =
      (c s / 3 ^ k + op114_n02a_echo s k m) % 3 ^ (2 * s + 2) := by
  rw [Nat.add_mod (c s / 3 ^ k) (4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) (3 ^ (2 * s + 2)),
    Nat.add_mod (c s / 3 ^ k) (op114_n02a_echo s k m) (3 ^ (2 * s + 2)), op114_n02a_echo_congr s k m hs]

/-- FIRST-BLOCK CONSISTENCY: the echo number is N4's linear odometer `m · c s` modulo `3^(s+1)`, so on rows `0 .. s`
it reads the odometer of `op114_n4_uniform_pair` (the quadratic term and the echo term are multiples of `3^(s+1)`,
and `c (s+k)` is `c s` below `3^(s+1)` by R6 `op114_r6_c_tower_residue`).  N4's law is not restated.
LABEL: NEW (op114_r6_c_tower_residue). -/
-- LABEL: NEW (op114_r6_c_tower_residue)
theorem op114_n02a_echo_first_block (s k m : Nat) (hs : 1 ≤ s) :
    op114_n02a_echo s k m % 3 ^ (s + 1) = (m * c s) % 3 ^ (s + 1) := by
  have hdvd1 : 3 ^ (s + 1) ∣ 3 ^ (s + k + 1) := Nat.pow_dvd_pow 3 (by omega)
  have hzero : (op114_a2_choose m 2 * 3 ^ (s + k + 1) * c (s + k) ^ 2) % 3 ^ (s + 1) = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    obtain ⟨d, hd⟩ := hdvd1
    exact ⟨d * (op114_a2_choose m 2 * c (s + k) ^ 2), by rw [hd]; ac_rfl⟩
  have hlt : 1 < 3 ^ (s + 1) := by
    have h := Nat.pow_le_pow_of_le (show 1 < 3 from by decide) (show 1 ≤ s + 1 from by omega)
    rw [Nat.pow_one] at h
    omega
  have hzeroB : (3 ^ (s + 1) * c s) % 3 ^ (s + 1) = 0 := Nat.mod_eq_zero_of_dvd ⟨c s, rfl⟩
  have hB : (1 + 3 ^ (s + 1) * c s) % 3 ^ (s + 1) = 1 := by
    rw [Nat.add_mod, hzeroB, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hlt
  have hct : c (s + k) % 3 ^ (s + 1) = c s % 3 ^ (s + 1) := op114_r6_c_tower_residue s k hs
  unfold op114_n02a_echo
  rw [Nat.add_mod, hzero, Nat.add_zero, Nat.mod_mod, Nat.mul_mod, hB, Nat.mul_one, Nat.mod_mod,
    Nat.mul_mod, hct, ← Nat.mul_mod]

/-! ## 2. The parent cell on rows `0 .. 2s+1` -/

/-- THE SEEDED PARENT CELL (every chart with `s ≥ 1`, every `k`): at every index `j ≤ 2s+1` the parent digit of `gstOmega s k m j`
is the digit of `c s / 3^k + echo` and the parent carry is its seeded carry with the bridge seed `(4 (c s mod 3^k)) / 3^k`.
LABEL: NEW (op114_r6_parent_digit_eq + op114_r6_parent_carry_eq + op114_n02a_echo_congr). -/
-- LABEL: NEW (op114_r6_parent_digit_eq + op114_r6_parent_carry_eq + op114_n02a_echo_congr)
theorem op114_n02a_parent_cell (s k m j : Nat) (hs : 1 ≤ s) (hj : j ≤ 2 * s + 1) :
    (gstOmega s k m j).parentDigit = gstDigit (c s / 3 ^ k + op114_n02a_echo s k m) j ∧
      (gstOmega s k m j).parentCarry =
        gstAffineMulCarry 4 ((4 * (c s % 3 ^ k)) / 3 ^ k) (c s / 3 ^ k + op114_n02a_echo s k m) j := by
  have hcongr := op114_n02a_echo_congr s k m hs
  have hlow : ∀ N : Nat, N ≤ 2 * s + 2 →
      (4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) % 3 ^ N = op114_n02a_echo s k m % 3 ^ N := by
    intro N hN
    rw [op114_r6_residue_mod (4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) (2 * s + 2) N hN, hcongr,
      ← op114_r6_residue_mod (op114_n02a_echo s k m) (2 * s + 2) N hN]
  have hres : ∀ N : Nat, N ≤ 2 * s + 2 →
      (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) % 3 ^ N =
        (c s / 3 ^ k + op114_n02a_echo s k m) % 3 ^ N := by
    intro N hN
    rw [Nat.add_mod (c s / 3 ^ k) (4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) (3 ^ N),
      Nat.add_mod (c s / 3 ^ k) (op114_n02a_echo s k m) (3 ^ N), hlow N hN]
  constructor
  · rw [op114_r6_parent_digit_eq s k m j,
      ← op114_r2_digit_residue (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) (j + 1) j (by omega),
      hres (j + 1) (by omega),
      op114_r2_digit_residue (c s / 3 ^ k + op114_n02a_echo s k m) (j + 1) j (by omega)]
  · rw [op114_r6_parent_carry_eq s k m j]
    show ((4 * (c s % 3 ^ k)) / 3 ^ k +
        4 * ((c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) % 3 ^ j)) / 3 ^ j = _
    rw [hres j (by omega)]
    rfl

/-- THE UNIFORM PARENT CELL: in a uniform chart (`4 c s < 3^k`, so `c s / 3^k = 0` and the seed is zero) the parent
cell of `gstOmega s k m j` is the plain digit and the plain carry of the echo number at row `j`, for every `j ≤ 2s+1`.
LABEL: NEW (op114_n02a_echo_congr + the vanishing of the seed). -/
-- LABEL: NEW (op114_n02a_echo_congr; the seed vanishes)
theorem op114_n02a_uniform_cell (s k m j : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hj : j ≤ 2 * s + 1) :
    (gstOmega s k m j).parentDigit = gstDigit (op114_n02a_echo s k m) j ∧
      (gstOmega s k m j).parentCarry = gstCarry (op114_n02a_echo s k m) j := by
  have hclt : c s < 3 ^ k := by omega
  have hdiv : c s / 3 ^ k = 0 := Nat.div_eq_of_lt hclt
  have hmod : c s % 3 ^ k = c s := Nat.mod_eq_of_lt hclt
  have hseed : (4 * (c s % 3 ^ k)) / 3 ^ k = 0 := by
    rw [hmod]
    exact Nat.div_eq_of_lt hk
  have hX : c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m =
      4 ^ (3 ^ s) * gstNavigationConstant (s + k) m := by rw [hdiv, Nat.zero_add]
  have hcongr := op114_n02a_echo_congr s k m hs
  constructor
  · rw [op114_r6_parent_digit_eq s k m j, hX,
      ← op114_r2_digit_residue (4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) (2 * s + 2) j (by omega), hcongr,
      op114_r2_digit_residue (op114_n02a_echo s k m) (2 * s + 2) j (by omega)]
  · rw [op114_r6_parent_carry_eq s k m j, hX, hseed]
    show (0 + 4 * ((4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) % 3 ^ j)) / 3 ^ j = _
    rw [Nat.zero_add]
    show gstCarry (4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) j = _
    rw [← op114_r2_carry_residue (4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) (2 * s + 2) j (by omega), hcongr,
      op114_r2_carry_residue (op114_n02a_echo s k m) (2 * s + 2) j (by omega)]

/-- THE PARENT ROWS of a uniform chart: row `k + j` of the parent `Q s (1 + 3^k m)` is row `j` of the echo number
(digit and carry) for every `j ≤ 2s+1` (`gst_omega_parent_projection` L6925).
LABEL: NEW (op114_n02a_uniform_cell + gst_omega_parent_projection). -/
-- LABEL: NEW (op114_n02a_uniform_cell + gst_omega_parent_projection)
theorem op114_n02a_uniform_parent_rows (s k m j : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hj : j ≤ 2 * s + 1) :
    gstDigit (gstNavigationConstant s (1 + 3 ^ k * m)) (k + j) = gstDigit (op114_n02a_echo s k m) j ∧
      gstCarry (gstNavigationConstant s (1 + 3 ^ k * m)) (k + j) = gstCarry (op114_n02a_echo s k m) j := by
  obtain ⟨hd, hC⟩ := gst_omega_parent_projection s k m j hs
  obtain ⟨hd', hC'⟩ := op114_n02a_uniform_cell s k m j hs hk hj
  exact ⟨hd.trans hd', hC.trans hC'⟩

/-- The parent rows in the `digit3` vocabulary (`gstDigit = digit3`, `sz1_gstDigit_eq_digit3`).
LABEL: NEW (op114_n02a_uniform_parent_rows). -/
-- LABEL: NEW (op114_n02a_uniform_parent_rows)
theorem op114_n02a_uniform_rows_digit3 (s k m j : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hj : j ≤ 2 * s + 1) :
    digit3 (gstNavigationConstant s (1 + 3 ^ k * m)) (k + j) = digit3 (op114_n02a_echo s k m) j := by
  rw [← sz1_gstDigit_eq_digit3, ← sz1_gstDigit_eq_digit3]
  exact (op114_n02a_uniform_parent_rows s k m j hs hk hj).1

/-! ## 3. Gates on rows `0 .. 2s+1` of a uniform chart -/

/-- THE GATE CRITERION (gate polynomial): on a uniform chart the Ω∞ gate polynomial of index `j ≤ 2s+1` vanishes
iff the echo number carries R2's parent-gate shape at row `j` (`op114_r2_parent_gate`: digit two with carry zero or
three).  LABEL: NEW (gst_omega_gate_polynomial_zero_iff + op114_n02a_uniform_cell). -/
-- LABEL: NEW (gst_omega_gate_polynomial_zero_iff + op114_n02a_uniform_cell)
theorem op114_n02a_uniform_gate_iff (s k m j : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hj : j ≤ 2 * s + 1) :
    GSTOmegaGatePolynomial (gstOmega s k m j) = 0 ↔ op114_r2_parent_gate (op114_n02a_echo s k m) j := by
  rw [gst_omega_gate_polynomial_zero_iff]
  obtain ⟨hd, hC⟩ := op114_n02a_uniform_cell s k m j hs hk hj
  rw [hd, hC]
  exact Iff.rfl

/-- THE GATE CRITERION (R2's seeded gate): on a uniform chart the seeded gate of R2 at index `j ≤ 2s+1` -- digit two
of `X = c s / 3^k + 4^(3^s) T` with seeded carry zero or three -- is the parent-gate shape of the echo number at row `j`.
LABEL: NEW (op114_r6_parent_digit_eq + op114_r6_parent_carry_eq + op114_n02a_uniform_gate_iff). -/
-- LABEL: NEW (op114_r6_parent_digit_eq + op114_r6_parent_carry_eq + op114_n02a_uniform_gate_iff)
theorem op114_n02a_uniform_seeded_gate_iff (s k m j : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) (hj : j ≤ 2 * s + 1) :
    op114_r2_seeded_gate ((4 * (c s % 3 ^ k)) / 3 ^ k)
        (c s / 3 ^ k + 4 ^ (3 ^ s) * gstNavigationConstant (s + k) m) j ↔
      op114_r2_parent_gate (op114_n02a_echo s k m) j := by
  unfold op114_r2_seeded_gate
  rw [← op114_r6_parent_digit_eq s k m j, ← op114_r6_parent_carry_eq s k m j]
  exact (gst_omega_gate_polynomial_zero_iff _).symm.trans (op114_n02a_uniform_gate_iff s k m j hs hk hj)

/-- THE BAD PREFIX THROUGH ROW `2s+1`: on a uniform chart the Ω∞ orbit is bad at every index `≤ 2s+1` iff the echo
number has no Happy cell at any row `≤ 2s+1`.  LABEL: NEW (op114_r6_badPrefix_iff + op114_n02a_uniform_gate_iff). -/
-- LABEL: NEW (op114_r6_badPrefix_iff + op114_n02a_uniform_gate_iff)
theorem op114_n02a_uniform_bad_prefix (s k m : Nat) (hs : 1 ≤ s) (hk : 4 * c s < 3 ^ k) :
    GSTOmegaBadPrefix s k m (2 * s + 2) ↔ ∀ j, j ≤ 2 * s + 1 → ¬ op114_r2_parent_gate (op114_n02a_echo s k m) j := by
  rw [op114_r6_badPrefix_iff s k m (2 * s + 2)]
  constructor
  · intro h j hj hh
    exact h j hj ((op114_n02a_uniform_gate_iff s k m j hs hk (by omega)).2 hh)
  · intro h j hj hzero
    exact h j (by omega) ((op114_n02a_uniform_gate_iff s k m j hs hk (by omega)).1 hzero)

/-! ## 4. The world `s = 1`: the echo number is `52 m` below `3^4` -/

/-- The echo number of the world `s = 1` at every uniform cut `k ≥ 4`: `c (1+k) ≡ 16 (mod 81)`, `c 1 = 7`, so the
multiplier is `1 + 9 · 7 = 64` and `16 · 64 = 52 (mod 81)`; the quadratic term carries `3^(k+2)`, a multiple of 81.
LABEL: NEW (c_mod81_stable). -/
-- LABEL: NEW (c_mod81_stable)
theorem op114_n02a_echo_mod_one (k m : Nat) (hk : 4 ≤ k) :
    op114_n02a_echo 1 k m % 81 = 52 * m % 81 := by
  have h81 : c (1 + k) % 81 = 16 := c_mod81_stable (1 + k) (by omega)
  have hdm := Nat.div_add_mod (c (1 + k)) 81
  obtain ⟨d, hd⟩ : ∃ d, c (1 + k) = 16 + 81 * d := ⟨c (1 + k) / 81, by omega⟩
  have hdvd : 81 ∣ 3 ^ (1 + k + 1) := by
    obtain ⟨e, he⟩ := Nat.pow_dvd_pow 3 (show 4 ≤ 1 + k + 1 by omega)
    rw [show (3 : Nat) ^ 4 = 81 from by decide] at he
    exact ⟨e, he⟩
  have hzero : (op114_a2_choose m 2 * 3 ^ (1 + k + 1) * c (1 + k) ^ 2) % 81 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    obtain ⟨e, he⟩ := hdvd
    exact ⟨e * (op114_a2_choose m 2 * c (1 + k) ^ 2), by rw [he]; ac_rfl⟩
  have hB : 1 + 3 ^ (1 + 1) * c 1 = 64 := by
    rw [show (3 : Nat) ^ (1 + 1) = 9 from by decide]
    decide
  have hsplit : m * c (1 + k) * 64 = 52 * m + 81 * (12 * m + 64 * (m * d)) := by
    rw [hd]
    ring
  unfold op114_n02a_echo
  rw [hB, Nat.add_mod, hzero, Nat.add_zero, Nat.mod_mod, hsplit, Nat.add_mul_mod_self_left]

/-- Below `3^4` the echo number of the chart `(1, 4, m)` and `52 m` have the same cells at rows `< 4`.
LABEL: NEW (op114_n02a_echo_mod_one + R2 `op114_r2_digit_residue` / `op114_r2_carry_residue`). -/
-- LABEL: NEW (op114_n02a_echo_mod_one + op114_r2_digit_residue + op114_r2_carry_residue)
theorem op114_n02a_gate_fifty_two (m j : Nat) (hj : j < 4) :
    op114_r2_parent_gate (op114_n02a_echo 1 4 m) j ↔ op114_r2_parent_gate (52 * m) j := by
  have hmod : op114_n02a_echo 1 4 m % 81 = 52 * m % 81 := op114_n02a_echo_mod_one 4 m (by decide)
  have h81 : (3 : Nat) ^ 4 = 81 := by decide
  rw [← h81] at hmod
  unfold op114_r2_parent_gate
  rw [← op114_r2_digit_residue (op114_n02a_echo 1 4 m) 4 j hj, hmod, op114_r2_digit_residue (52 * m) 4 j hj,
    ← op114_r2_carry_residue (op114_n02a_echo 1 4 m) 4 j (by omega), hmod,
    op114_r2_carry_residue (52 * m) 4 j (by omega)]

/-- THE SURVIVOR CLASSES of the echo table of the world `s = 1`: the 30 classes `r` mod 81 whose echo number `52 r`
has no gate (digit two with carry zero or three) at rows `0 .. 3`.  By calculation this is N4's two-block survivor
list `op114_n4_S2 4` of the uniform chart (1,4).  LABEL: NEW (definitional; data). -/
-- LABEL: NEW (definitional; the list of the kernel-decided table)
def op114_n02a_survivors_one_four : List Nat :=
  [0, 7, 9, 10, 13, 16, 19, 21, 22, 25, 27, 30, 34, 36, 37, 39, 43, 46, 48, 49, 52, 57, 61, 63, 64, 66, 67, 73, 75, 76]

/-- THE KERNEL-DECIDED ECHO TABLE of the world `s = 1`: for every class `r < 81`, the echo number `52 r` has no gate at
rows `0 .. 3` iff `r` is one of the 30 listed classes (every exponent the kernel sees is at most `3 ^ 4`).
LABEL: NEW (kernel-decided table). -/
-- LABEL: NEW (kernel-decided table on 52 r, rows 0..3, r < 81)
theorem op114_n02a_echo_table_one_four :
    ∀ r < 81, (∀ j < 4, ¬ op114_r2_parent_gate (52 * r) j) ↔ r ∈ op114_n02a_survivors_one_four := by
  unfold op114_r2_parent_gate
  decide

/-- THE GATE-FREE TABLE OF ONE NUMBER, for every origin: `52 m` has no gate at rows `0 .. 3` iff `m` mod 81 is a listed
class (the cells at rows `< 4` depend on the residue mod 81 only).  LABEL: NEW (op114_n02a_echo_table_one_four). -/
-- LABEL: NEW (op114_n02a_echo_table_one_four + op114_r2_digit_residue + op114_r2_carry_residue)
theorem op114_n02a_table_one_four (m : Nat) :
    (∀ j < 4, ¬ op114_r2_parent_gate (52 * m) j) ↔ m % 81 ∈ op114_n02a_survivors_one_four := by
  have hmod : 52 * m % 3 ^ 4 = 52 * (m % 3 ^ 4) % 3 ^ 4 := by
    calc 52 * m % 3 ^ 4 = (52 % 3 ^ 4 * (m % 3 ^ 4)) % 3 ^ 4 := Nat.mul_mod 52 m (3 ^ 4)
      _ = (52 % 3 ^ 4 * ((m % 3 ^ 4) % 3 ^ 4)) % 3 ^ 4 := by rw [Nat.mod_mod]
      _ = 52 * (m % 3 ^ 4) % 3 ^ 4 := (Nat.mul_mod 52 (m % 3 ^ 4) (3 ^ 4)).symm
  have key : ∀ j < 4, op114_r2_parent_gate (52 * m) j ↔ op114_r2_parent_gate (52 * (m % 3 ^ 4)) j := by
    intro j hj
    unfold op114_r2_parent_gate
    rw [← op114_r2_digit_residue (52 * m) 4 j hj, hmod, op114_r2_digit_residue (52 * (m % 3 ^ 4)) 4 j hj,
      ← op114_r2_carry_residue (52 * m) 4 j (by omega), hmod,
      op114_r2_carry_residue (52 * (m % 3 ^ 4)) 4 j (by omega)]
  have h81 : (3 : Nat) ^ 4 = 81 := by decide
  have hm : m % 81 = m % 3 ^ 4 := by rw [h81]
  have h := op114_n02a_echo_table_one_four (m % 81) (Nat.mod_lt m (show (0 : Nat) < 81 by decide))
  rw [hm] at h
  rw [hm, ← h]
  constructor
  · intro hall j hj hg
    exact hall j hj ((key j hj).2 hg)
  · intro hall j hj hg
    exact hall j hj ((key j hj).1 hg)

/-- The gate of the chart `(1, 4, m)` at an index `j < 4` read on the single number `52 m`.
LABEL: NEW (op114_n02a_uniform_gate_iff + op114_n02a_gate_fifty_two). -/
-- LABEL: NEW (op114_n02a_uniform_gate_iff + op114_n02a_gate_fifty_two)
theorem op114_n02a_chart_gate_one_four (m j : Nat) (hj : j < 4) :
    GSTOmegaGatePolynomial (gstOmega 1 4 m j) = 0 ↔ op114_r2_parent_gate (52 * m) j :=
  (op114_n02a_uniform_gate_iff 1 4 m j (by decide) (by decide) (by omega)).trans (op114_n02a_gate_fifty_two m j hj)

/-- THE TWO-BLOCK DICHOTOMY OF THE CHART (1,4) ON THE LANE: the parent orbit of `(1, 4, m)` is bad at the indices
`0 .. 3` iff `m` mod 81 is one of the 30 survivor classes (N4's `op114_n4_two_block_4` with its list written out;
here derived from the echo number, without the window bridge).
LABEL: NEW (op114_r6_badPrefix_iff + op114_n02a_chart_gate_one_four + op114_n02a_table_one_four). -/
-- LABEL: NEW (op114_r6_badPrefix_iff + op114_n02a_chart_gate_one_four + op114_n02a_table_one_four)
theorem op114_n02a_chart_one_four (m : Nat) :
    GSTOmegaBadPrefix 1 4 m 4 ↔ m % 81 ∈ op114_n02a_survivors_one_four := by
  rw [← op114_n02a_table_one_four m, op114_r6_badPrefix_iff 1 4 m 4]
  constructor
  · intro h j hj hg
    exact h j hj ((op114_n02a_chart_gate_one_four m j hj).2 hg)
  · intro h j hj hzero
    exact h j hj ((op114_n02a_chart_gate_one_four m j hj).1 hzero)

#print axioms op114_n02a_aux_c_E
#print axioms op114_n02a_aux_Z_nav
#print axioms op114_n02a_aux_cancel
#print axioms op114_n02a_aux_scale
#print axioms op114_n02a_aux_two_term
#print axioms op114_n02a_echo_congr
#print axioms op114_n02a_seeded_congr
#print axioms op114_n02a_echo_first_block
#print axioms op114_n02a_parent_cell
#print axioms op114_n02a_uniform_cell
#print axioms op114_n02a_uniform_parent_rows
#print axioms op114_n02a_uniform_rows_digit3
#print axioms op114_n02a_uniform_gate_iff
#print axioms op114_n02a_uniform_seeded_gate_iff
#print axioms op114_n02a_uniform_bad_prefix
#print axioms op114_n02a_echo_mod_one
#print axioms op114_n02a_gate_fifty_two
#print axioms op114_n02a_survivors_one_four
#print axioms op114_n02a_echo_table_one_four
#print axioms op114_n02a_table_one_four
#print axioms op114_n02a_chart_gate_one_four
#print axioms op114_n02a_chart_one_four
