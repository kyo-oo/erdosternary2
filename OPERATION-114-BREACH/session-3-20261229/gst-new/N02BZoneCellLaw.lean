-- Operation 114, seat N02B (round 2: the carry and gate law of the chart worlds): THE ZONE-CELL LAW OF THE CHART
-- WORLDS — DIGITS AND CARRIES OF `gstNavigationConstant` BELOW THE NEXT ENTRY ROW.
-- Repository mathematics only (GST framework): the Navigation constant `gstNavigationConstant s b =
-- 4^(3^s * b) / 3^(s+1)` and the tower `c` of ErdosTernary2.lean (`lte_identity`, `gst_navigation_decomposition`,
-- `c_mod3`, `c_mod9`, `c_mod81_stable`), its carry / digit / space coordinates (`gstCarry`, `gstDigit`,
-- `gstSpaceAt`, `gstAffineMulCarry`, the prefix-residue law `gst_state_eq_of_prefix_residueS`, the shift laws
-- `gst_affine_shift_digit_exact` / `gst_affine_shift_carry_exact`), the exotic space `N6ExoticSpace` and its
-- gate (N6ExoticSpaceLaw), the repunit state `Z_m` of BX1RepunitReductionLaw (`op114_bx1_Z_pow`,
-- `op114_bx1_pow_three_mul`, `op114_bx1_Z_dvd_iff`), the coefficient and sum of A2BinomialLaw, the unit
-- `E_j = Z_(3^j) / 3^j` of B2SpineLaw and the zone law of B4ZoneLaw (`op114_b4_T`, `op114_b4_row_law`,
-- `op114_b4_Z_eq_T`, `op114_b4_sum_mul`, `op114_b4_sum_one`, `op114_b4_sum_two`, `op114_b4_choose_one`),
-- `op114_my34_digit_zero` (MY34), `op114_r2_carry_zero_at_zero` (R2), `op114_s3_c_mod27` (S3), the closed form
-- `op114_a2_choose u 2 = u (u − 1) / 2` of N01BZoneThreeLaw and the unit bridge `c (j + 1) = E j` of
-- N02AEchoNumberLaw (`op114_n02a_aux_c_E`).
-- Tactics: exact, refine, obtain, intro, rintro, rw, simp only (permutative core lemmas), ac_rfl, omega, decide on
-- closed numerals (bounded quantifiers `∀ v < N` with N ≤ 243; every power the kernel sees has exponent ≤ 7).
-- No sorry / admit / axiom / native_decide / set_option.
-- Every theorem is preceded by a `-- LABEL: NEW (...)` line (one bridge is labelled RESTATEMENT).
--
-- CALCULATION FIRST (scripts/swarm/calc/N02BZoneCellLaw.py, `python3 -I`, ALL CHECKS PASSED; the repository's
-- carry `gstCarry R p = (4 * (R % 3^p)) / 3^p` was read off ErdosTernary2.lean L4766 and its recursion
-- `carry p+1 = (carry p + 4 * digit p) / 3` and `digit (4R) p = (carry p + digit p) % 3` confirmed on 300
-- random worlds `R < 3^12`, rows `p ≤ 9`):
--   §0 bridge: `c s = E (s-1) = Q s 1` for `s = 1..6` (`c 1..5 = 7, 9709, 222399981598543,
--      24057640120673299065081231814259802792690247621, 2740629728672476…9693277902052213286905663818370054902421548244778428601179153047`),
--      `3^(s-1) * Q s n = Z (3^(s-1) * n)` for `s ≤ 6`, `n < 41`, `Q s (u 3^j) = 3^j * Q (s+j) u`.
--   §1 display: `Q s (u 3^j) = Σ_{i=1..u} C(u,i) 3^((s+j+1) i − s − 1) c(s+j)^i` exactly (`u ≤ 6`), and the row law
--      `Q s (u 3^j) ≡ D_k (mod 3^((k+1)(s+j+1) − s − 1))` for `k ≤ 3`, `s ≤ 6`, `j ≤ 3`, `u < 81`.
--   §2 ZONE-CELL LAW: digit AND carry of the world `Q s (u 3^j)` equal those of `D_k` at every row
--      `r < (k+1)(s+j+1) − s − 1` (s ≤ 6, j ≤ 3, u < 81, k ≤ 3; 541 cases where the digit differs at the first row
--      outside the zone, so the bound is sharp).
--   §3 first block (rows ≤ s): cells of `Q s u` = cells of `u * c s`; gate at row r iff `digit3 (u c s) r = 2` and
--      `carry (u c s) r ∈ {0, 3}`.  Gate tables by residue class (gate at row r iff `u` modulo `3^(r+1)` is in the list):
--      row 0 (s ≥ 1): {2};  row 1 (s ≥ 1): {6};  row 2 (s ≥ 2): {5, 8, 10, 13, 18};
--      row 3 (s ≥ 3): {5, 10, 15, 20, 24, 25, 29, 30, 34, 39, 44, 49, 54};
--      row 4 (s ≥ 4, `c s ≡ 178 mod 243`): 41 classes modulo 243 (not formalised here).
--      REFUTATION RECORDED: a first draft of the script claimed the row-3 table {5, 10, 15, 20, 24, 25} modulo 81;
--      the calculation gives the 13 classes above (the carry at row 3 is `(4 * (x mod 27)) / 27`).
--      The first-block gate table of CHART-FACTS is completed by the calculation (s ≥ 3): `u = 24` → rows 1, 3
--      (not row 1 only); `u = 20` → rows 0, 3 (not row 3 only); `u = 15` → rows 1, 3 and row 4 for s ≥ 4;
--      `u = 13` → rows 2 and 6 at s = 6; `u = 5` → rows 0, 2, 3; `u = 2` → row 0.
--   §3' chart rows of the world `Q s (u 3^j)`: rows `j + q` (`q ≤ s + j`) are the cells of `u * c (s+j)` at row q.
--      REFUTATION RECORDED: a first draft claimed rows `< s + j` of `Q s (u 3^j)` are zero; the linear term enters
--      at row `j` (`Q 6 (67 · 27)` has digit 1 at row 3).
--   §4 second block (rows s+1 .. 2s+1): `digit3 (Q s u) (s+1+q) = digit3 (u c s / 3^(s+1) + C(u,2) c s^2) q` for
--      `q ≤ s`, and the carry is the seeded carry `(carry (u c s) (s+1) + 4 * (L mod 3^q)) / 3^q` of the same number
--      (`gstAffineMulCarry 4 (gstCarry (u c s) (s+1)) L q`); in particular `carry (Q s u) (s+1) = carry (u c s) (s+1)`
--      and `digit3 (Q s u) (s+1) = (digit3 (u c s) (s+1) + C(u,2)) % 3` (s ≤ 6, u < 81).
--   §5 origins with NO gate in rows 0..2s+1 (kernel-decided below through the two-term display):
--      s = 3, u < 81: 7, 16, 19, 21, 22, 31, 46, 52, 58, 61, 63, 76 (51 origins have a first-block gate, 17 a
--      second-block gate only: 1, 3, 4, 9, 12, 27, 28, 36, 43, 48, 55, 57, 66, 70, 73, 75, 79);
--      s = 4, u < 243: 7, 58, 70, 79, 82, 84, 85, 88, 97, 103, 124, 127, 133, 139, 156, 160, 174, 184, 189, 220, 223
--      (169 first-block, 52 second-block only).  First gate rows (calculation, not formalised): s = 3: 7 → 9,
--      16 → 13, 19 → 14, 21 → 17, 22 → 10, 31 → 8, 46 → 11, 52 → 10, 58 → 12, 61 → 12, 63 → 9, 76 → 8;
--      s = 4: 7 → 16, 58 → 10, 70 → 16, 79 → 13, 82 → 17, 84 → 10, 85 → 14, 88 → 12, 97 → 10, 103 → 14,
--      124 → 22, 127 → 13, 133 → 22, 139 → 16, 156 → 11, 160 → 15, 184 → 22, 189 → 11, 220 → 11;
--      `Q 4 174` and `Q 4 223` have no gate in rows 0..22; `Q 5 58` has its first gate at row 29.
--
-- DUPLICATE CHECK (bash dupcheck.sh on: `gstNavigationConstant.*op114_bx1_Z`, `gstNavigationConstant.*op114_b2_E`,
-- `op114_b2_E.*gstNavigationConstant`, `c s.*op114_b2_E|op114_b2_E.*c s`, `gstNavigationConstant.*op114_b4`,
-- `op114_b4.*gstNavigationConstant`, `gstCarry.*gstNavigationConstant`, `gstNavigationConstant.*gstCarry`,
-- `N6ExoticSpace.*gstNavigationConstant`, `gate.*gstNavigationConstant`, `gstNavigationConstant.*gate`,
-- `gstNavigationConstant s u`, `3 ^ j * gstNavigationConstant|gstNavigationConstant (s + j)`,
-- `gstCarry .* 0 = 0`, `gstDigit .* 0 = .* % 3`, `cut_witness|navigation_constant_two`, `op114_n02b`):
--   nearest statements on the branch: R8 `op114_r8_nav_one_eq_Z` (`gstNavigationConstant 1 b = Z b`, the s = 1
--   case of the bridge); R6 `op114_r6_nav_const_linear_residue` (`Q s b % 3^N = (b * c s) % 3^N` for `N ≤ s+1`,
--   the residues of the first block without carries or gates, for the index b itself); MY47 `my47_nav_mod`
--   (`Q s u % 3^(s+1) = (u * c s) % 3^(s+1)`); S3 `op114_s3_navigation_constant_two_mod9` and the residue classes
--   `b % 27` of `op114_s3_residue_navigation_law` (instances of the first block at rows ≤ 2); MX2 `mx2_exit_row`
--   (transport of a digit-two row between charts); B4 `op114_b4_row_law` / `op114_b4_zone_rows` /
--   `op114_b4_row_two_j_two` (the same zone law for the repunit state `Z_(u 3^j)`, digits only, no carry, no world
--   `Q`); N6 `causality` / `gst_state_eq_of_prefix_residueS` (equal prefix residues give equal cells);
--   N4 `op114_n4_happy` / `op114_n4_uniform_pair` (the Ω parent orbit through the first block, not restated);
--   R2 `op114_r2_carry_zero_at_zero`, MY34 `op114_my34_digit_zero` (used, not restated); N01B
--   `op114_n01b_choose_two` (`C(u,2) = u (u − 1) / 2`) and N02A `op114_n02a_aux_c_E` (`c (j + 1) = E j`, the unit
--   bridge of §0 in shifted variables; used, not restated).
--   Why every theorem below is new: no file of the branch relates `gstNavigationConstant s n` to `Z` beyond
--   `s = 1` (§0; the unit bridge `c (j + 1) = E j` is N02A's and is imported), states the display, the row law or
--   the zone cells (digit AND carry) of the chart
--   world `Q s (u 3^j)` (§1, §2), reads the gate `N6ExoticSpace.gate` of a chart world on the linear odometer
--   `u * c s` with its residue tables (§3), or gives the seeded-carry form of the second block and the row `s+1`
--   law on the worlds (§4); the kernel classification of §5 exists for no chart.
--
-- CONTENTS:
--   §0 THE BRIDGE: `Z (3^(s−1) n) = 3^(s−1) * Q s n`, `Q s n = Z (3^(s−1) n) / 3^(s−1)` (the unit bridge
--      `c s = E (s−1)` is N02A's `op114_n02a_aux_c_E`), the scale shift `Q s (u 3^j) = 3^j * Q (s+j) u`
--   §1 THE DISPLAY of the chart worlds `D u s j k E` and the row law at every order k
--   §2 THE ZONE-CELL LAW: same digit and same carry as the k-term display below the next entry row; the gate
--      and the cell (digit, carry) of the display decide the gate of the world in the zone
--   §3 THE FIRST BLOCK: cells of `Q s u` = cells of `u * c s` (rows ≤ s), the gate law, the residue tables of
--      rows 0, 1, 2, 3, the instances `u = 2` (gate at row 0, a Navigation witness), `u = 5`, `u = 6, 15, 24`;
--      the chart rows `j + q` of `Q s (u 3^j)`
--   §4 THE SECOND BLOCK: digit and seeded carry of rows `s+1 .. 2s+1`, the row `s+1` law (digit, carry, gate)
--      and the first nonlinear row `s + 2j + 1` of the world `Q s (u 3^j)`
--   §5 THE KERNEL CLASSIFICATION of the origins `u < 81` (s = 3) and `u < 243` (s = 4) with no gate in rows
--      `0 .. 2s+1`
-- NOT IN THIS FILE: the trits of `c s` above the rows decided by the residue tables (which of them are 2 is the
-- socket), the gate tables at rows ≥ 4, the first gate rows of the gate-free origins of §5, indices that are not
-- a multiple of `3^j`, and the parent orbit (seat N02A).
-- THE TARGET (every `4^K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE.  Residual termination
-- (`GSTResidualOmegaTermination`) is not proved here: the zone-cell law turns every statement about the digits
-- of a chart world below its next entry row into a statement about the cells (digit, carry) of a finite display,
-- and says nothing about the rows above.
import ErdosTernary2
import BX1RepunitReductionLaw
import A2BinomialLaw
import B2SpineLaw
import B4ZoneLaw
import R2TerminationExplicitLaw
import S3ResidueNavigationLaw
import N6ExoticSpaceLaw
import N01BZoneThreeLaw
import N02AEchoNumberLaw

/-! ## 0. The bridge between the two vocabularies -/

/-- `(q · d + 1) / d = q` when `1 < d`: the quotient of a multiple of `d` plus one. -/
-- LABEL: NEW (elementary: core `Nat.add_mul_mod_self_left`, `Nat.div_add_mod`, `Nat.mul_left_cancel`)
theorem op114_n02b_div_add_one (q d : Nat) (hd : 1 < d) : (q * d + 1) / d = q := by
  have heq : q * d + 1 = 1 + d * q := by
    rw [Nat.add_comm, Nat.mul_comm]
  have hmod : (q * d + 1) % d = 1 % d := by
    rw [heq]
    exact Nat.add_mul_mod_self_left 1 d q
  rw [Nat.mod_eq_of_lt hd] at hmod
  have h := Nat.div_add_mod (q * d + 1) d
  rw [hmod] at h
  have h' : d * ((q * d + 1) / d) = q * d := Nat.add_right_cancel h
  have h'' : d * ((q * d + 1) / d) = d * q := by
    rw [Nat.mul_comm d q]
    exact h'
  have hd0 : 0 < d := by omega
  exact Nat.mul_left_cancel hd0 h''

/-- THE BRIDGE (product form): the repunit state of `3^(s−1) · n` is `3^(s−1)` times the world of the
exponent `n` at scale `s`: `Z (3^(s−1) n) = 3^(s−1) · Q s n`.
LABEL: NEW (BX1 `op114_bx1_pow_three_mul` + `op114_bx1_Z_pow` + `op114_bx1_Z_dvd_iff`; R8 has `s = 1` only). -/
-- LABEL: NEW (op114_bx1_pow_three_mul + op114_bx1_Z_pow + op114_bx1_Z_dvd_iff)
theorem op114_n02b_Z_eq_nav_mul (s n : Nat) (hs : 1 ≤ s) :
    op114_bx1_Z (3 ^ (s - 1) * n) = 3 ^ (s - 1) * gstNavigationConstant s n := by
  have hs1 : (s - 1).succ = s := by omega
  have h3 : 3 ^ s = 3 * 3 ^ (s - 1) := by
    rw [Nat.mul_comm, ← Nat.pow_succ, hs1]
  have hexp : 3 ^ s * n = 3 * (3 ^ (s - 1) * n) := by
    rw [h3, Nat.mul_assoc]
  have h4 : 4 ^ (3 ^ s * n) = 64 ^ (3 ^ (s - 1) * n) := by
    rw [hexp, op114_bx1_pow_three_mul]
  have hZ : 9 * op114_bx1_Z (3 ^ (s - 1) * n) + 1 = 64 ^ (3 ^ (s - 1) * n) := op114_bx1_Z_pow _
  have hdvd : 3 ^ (s - 1) ∣ op114_bx1_Z (3 ^ (s - 1) * n) :=
    (op114_bx1_Z_dvd_iff (s - 1) (3 ^ (s - 1) * n)).2 (Nat.dvd_mul_right _ _)
  obtain ⟨q, hq⟩ := hdvd
  have hs2 : s + 1 = (s - 1) + 2 := by omega
  have h9 : (3 : Nat) ^ 2 = 9 := rfl
  have hden : 3 ^ (s + 1) = 9 * 3 ^ (s - 1) := by
    rw [hs2, Nat.pow_add, h9, Nat.mul_comm]
  have h1 : 1 ≤ 3 ^ (s - 1) := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hlt : 1 < 9 * 3 ^ (s - 1) := by
    have hmul := Nat.mul_le_mul_left 9 h1
    rw [Nat.mul_one] at hmul
    omega
  have heq : 9 * (3 ^ (s - 1) * q) + 1 = q * (9 * 3 ^ (s - 1)) + 1 := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hQ : gstNavigationConstant s n = q := by
    unfold gstNavigationConstant
    rw [h4, ← hZ, hq, hden, heq, op114_n02b_div_add_one q (9 * 3 ^ (s - 1)) hlt]
  rw [hQ, hq]

/-- THE BRIDGE (quotient form): `Q s n = Z (3^(s−1) n) / 3^(s−1)` — the world of scale `s` is the repunit state
of the index `3^(s−1) n` divided by `3^(s−1)`.
LABEL: NEW (op114_n02b_Z_eq_nav_mul + core `Nat.mul_div_cancel_left`). -/
-- LABEL: NEW (op114_n02b_Z_eq_nav_mul)
theorem op114_n02b_nav_eq_Z (s n : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s n = op114_bx1_Z (3 ^ (s - 1) * n) / 3 ^ (s - 1) := by
  rw [op114_n02b_Z_eq_nav_mul s n hs, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

/-- THE SCALE SHIFT: the world of the index `u · 3^j` at scale `s` is the world of `u` at the deeper scale
`s + j` shifted by `j` rows: `Q s (u 3^j) = 3^j · Q (s+j) u`.
LABEL: NEW (op114_n02b_Z_eq_nav_mul at the scales s and s + j). -/
-- LABEL: NEW (op114_n02b_Z_eq_nav_mul)
theorem op114_n02b_scale_shift (u s j : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (u * 3 ^ j) = 3 ^ j * gstNavigationConstant (s + j) u := by
  have h1 := op114_n02b_Z_eq_nav_mul s (u * 3 ^ j) hs
  have h2 := op114_n02b_Z_eq_nav_mul (s + j) u (by omega)
  have hidx : 3 ^ (s - 1) * (u * 3 ^ j) = u * 3 ^ (s - 1 + j) := by
    rw [Nat.pow_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hidx] at h1
  have hsj : s + j - 1 = s - 1 + j := by omega
  have hidx2 : 3 ^ (s + j - 1) * u = u * 3 ^ (s - 1 + j) := by
    rw [hsj, Nat.pow_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hidx2] at h2
  have h3 : 3 ^ (s + j - 1) * gstNavigationConstant (s + j) u =
      3 ^ (s - 1) * (3 ^ j * gstNavigationConstant (s + j) u) := by
    rw [hsj, Nat.pow_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [h3] at h2
  have hpos : 0 < 3 ^ (s - 1) := Nat.pow_pos (by decide)
  exact Nat.mul_left_cancel hpos (h1.symm.trans h2)

/-! ## 1. The display of the chart worlds and the row law -/

/-- The chart-world term of order i: `C(u,i) · 3^((s+j+1)·i − s − 1) · E^i`; the term of order i enters at row
`(s+j+1)·i − s − 1` (order one at row j, order two at row `s + 2j + 1`). -/
-- LABEL: NEW (definitional)
def op114_n02b_term (u s j E i : Nat) : Nat :=
  op114_a2_choose u i * 3 ^ ((s + j + 1) * i - s - 1) * E ^ i

/-- The k-term display of the world `Q s (u · 3^j)`: `D u s j k E = Σ_{i=1..k} term(i)`. -/
-- LABEL: NEW (definitional)
def op114_n02b_D (u s j k E : Nat) : Nat := op114_a2_sum (op114_n02b_term u s j E) k

/-- The B4 chart sum at chart `s−1+j` is `3^(s−1)` times the world display: `T(u, s−1+j, k, E) = 3^(s−1) · D`.
LABEL: NEW (op114_b4_sum_mul + op114_a2_sum_congr). -/
-- LABEL: NEW (op114_b4_sum_mul + op114_a2_sum_congr)
theorem op114_n02b_T_eq (u s j k E : Nat) (hs : 1 ≤ s) :
    op114_b4_T u (s - 1 + j) k E = 3 ^ (s - 1) * op114_n02b_D u s j k E := by
  unfold op114_b4_T op114_n02b_D op114_b4_term op114_n02b_term
  rw [op114_b4_sum_mul]
  apply op114_a2_sum_congr
  intro i hi hi'
  have he : s - 1 + j + 2 = s + j + 1 := by omega
  rw [he]
  have hge : s + 1 ≤ (s + j + 1) * i := by
    have hle := Nat.mul_le_mul_left (s + j + 1) (show 1 ≤ i from hi)
    rw [Nat.mul_one] at hle
    omega
  have hp : 3 ^ ((s + j + 1) * i - 2) = 3 ^ ((s + j + 1) * i - s - 1) * 3 ^ (s - 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hp]
  ac_rfl

/-- THE DISPLAY OF THE CHART WORLD (exact): `Q s (u · 3^j) = Σ_{i=1..u} C(u,i) · 3^((s+j+1)·i − s − 1) · c(s+j)^i`.
LABEL: NEW (op114_b4_Z_eq_T + op114_n02b_T_eq + op114_n02a_aux_c_E + op114_n02b_Z_eq_nav_mul). -/
-- LABEL: NEW (op114_b4_Z_eq_T + op114_n02b_T_eq + op114_n02a_aux_c_E + op114_n02b_Z_eq_nav_mul)
theorem op114_n02b_world_eq_D (u s j : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (u * 3 ^ j) = op114_n02b_D u s j u (c (s + j)) := by
  have hZ : op114_bx1_Z (3 ^ (s - 1) * (u * 3 ^ j)) = 3 ^ (s - 1) * gstNavigationConstant s (u * 3 ^ j) :=
    op114_n02b_Z_eq_nav_mul s (u * 3 ^ j) hs
  have hidx : 3 ^ (s - 1) * (u * 3 ^ j) = u * 3 ^ (s - 1 + j) := by
    rw [Nat.pow_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hidx] at hZ
  have hs1 : s - 1 + j + 1 = s + j := by omega
  have hE : op114_b2_E (s - 1 + j) = c (s + j) := by
    have h := op114_n02a_aux_c_E (s - 1 + j)
    rw [hs1] at h
    exact h.symm
  rw [op114_b4_Z_eq_T u (s - 1 + j), op114_n02b_T_eq u s j u (op114_b2_E (s - 1 + j)) hs, hE] at hZ
  have hpos : 0 < 3 ^ (s - 1) := Nat.pow_pos (by decide)
  exact Nat.mul_left_cancel hpos hZ.symm

/-- A constant factor leaves the residue: `(k m) mod (k n) = k · (m mod n)`. -/
-- LABEL: NEW (elementary: core `Nat.div_add_mod`, `Nat.add_mul_mod_self_left`)
theorem op114_n02b_mod_mul_left (k m n : Nat) : k * m % (k * n) = k * (m % n) := by
  cases Nat.eq_zero_or_pos n with
  | inl h0 =>
      subst h0
      simp only [Nat.mul_zero, Nat.mod_zero]
  | inr hn =>
      cases Nat.eq_zero_or_pos k with
      | inl hk0 =>
          subst hk0
          simp only [Nat.zero_mul, Nat.mod_zero, Nat.zero_mod]
      | inr hk =>
          have hsplit : k * m = k * (m % n) + k * n * (m / n) := by
            calc k * m = k * (m % n + n * (m / n)) := by rw [Nat.mod_add_div m n]
              _ = k * (m % n) + k * (n * (m / n)) := Nat.mul_add _ _ _
              _ = k * (m % n) + k * n * (m / n) := by rw [Nat.mul_assoc]
          have h1 : m % n + 1 ≤ n := Nat.succ_le_of_lt (Nat.mod_lt m hn)
          have h2 := Nat.mul_le_mul_left k h1
          rw [Nat.mul_add, Nat.mul_one] at h2
          have hlt : k * (m % n) < k * n := by omega
          rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Equal residues of `a · x` and `a · y` modulo `a · n` give equal residues of `x` and `y` modulo `n`. -/
-- LABEL: NEW (op114_n02b_mod_mul_left + core `Nat.mul_left_cancel`)
theorem op114_n02b_mod_mul_cancel (a x y n : Nat) (ha : 0 < a)
    (h : a * x % (a * n) = a * y % (a * n)) : x % n = y % n := by
  rw [op114_n02b_mod_mul_left a x n, op114_n02b_mod_mul_left a y n] at h
  exact Nat.mul_left_cancel ha h

/-- THE ROW LAW OF THE CHART WORLD AT EVERY ORDER k: for every k,
`Q s (u · 3^j) ≡ D_k (mod 3^((k+1)(s+j+1) − s − 1))`; the term of order i enters at row `(s+j+1)·i − s − 1`.
LABEL: NEW (op114_b4_row_law + op114_n02b_T_eq + op114_n02b_Z_eq_nav_mul + op114_n02b_mod_mul_cancel). -/
-- LABEL: NEW (op114_b4_row_law + op114_n02b_T_eq + op114_n02b_Z_eq_nav_mul + op114_n02b_mod_mul_cancel)
theorem op114_n02b_row_law (u s j k : Nat) (hs : 1 ≤ s) :
    gstNavigationConstant s (u * 3 ^ j) % 3 ^ ((k + 1) * (s + j + 1) - s - 1) =
      op114_n02b_D u s j k (c (s + j)) % 3 ^ ((k + 1) * (s + j + 1) - s - 1) := by
  have hs1 : s - 1 + j + 1 = s + j := by omega
  have hE : op114_b2_E (s - 1 + j) = c (s + j) := by
    have h := op114_n02a_aux_c_E (s - 1 + j)
    rw [hs1] at h
    exact h.symm
  have hB4 := op114_b4_row_law u (s - 1 + j) k
  have hj' : s - 1 + j + 2 = s + j + 1 := by omega
  rw [hj', hE] at hB4
  have hT := op114_n02b_T_eq u s j k (op114_b2_E (s - 1 + j)) hs
  rw [hE] at hT
  rw [hT] at hB4
  have hZ : op114_bx1_Z (3 ^ (s - 1) * (u * 3 ^ j)) = 3 ^ (s - 1) * gstNavigationConstant s (u * 3 ^ j) :=
    op114_n02b_Z_eq_nav_mul s (u * 3 ^ j) hs
  have hidx : 3 ^ (s - 1) * (u * 3 ^ j) = u * 3 ^ (s - 1 + j) := by
    rw [Nat.pow_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hidx] at hZ
  rw [hZ] at hB4
  have hge : s + 1 ≤ (k + 1) * (s + j + 1) := by
    have hle := Nat.mul_le_mul_left (s + j + 1) (show 1 ≤ k + 1 from Nat.succ_pos k)
    rw [Nat.mul_one, Nat.mul_comm (s + j + 1) (k + 1)] at hle
    omega
  have hmod : 3 ^ ((k + 1) * (s + j + 1) - 2) = 3 ^ (s - 1) * 3 ^ ((k + 1) * (s + j + 1) - s - 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hmod] at hB4
  exact op114_n02b_mod_mul_cancel _ _ _ _ (Nat.pow_pos (by decide)) hB4

/-! ## 2. The zone-cell law -/

/-- Equal residues modulo `3^n` give the same cell (digit and carry) at every row `r` with `r + 1 ≤ n`.
LABEL: RESTATEMENT of `gst_state_eq_of_prefix_residueS` (L9256) through `Nat.mod_mod_of_dvd` (bridge). -/
-- LABEL: RESTATEMENT of gst_state_eq_of_prefix_residueS (bridge)
theorem op114_n02b_cells_of_congr (x y n r : Nat) (h : x % 3 ^ n = y % 3 ^ n) (hr : r + 1 ≤ n) :
    gstDigit x r = gstDigit y r ∧ gstCarry x r = gstCarry y r := by
  have hdvd : 3 ^ (r + 1) ∣ 3 ^ n := Nat.pow_dvd_pow 3 hr
  have hres : x % 3 ^ (r + 1) = y % 3 ^ (r + 1) := by
    rw [← Nat.mod_mod_of_dvd x hdvd, h, Nat.mod_mod_of_dvd y hdvd]
  exact gst_state_eq_of_prefix_residueS x y r hres

/-- THE ZONE-CELL LAW OF THE CHART WORLDS: for every order k and every row `r` below the next entry row
`(k+1)(s+j+1) − s − 1`, the world `Q s (u · 3^j)` and its k-term display have the SAME digit and the SAME carry
at row `r`.  This turns every zone statement about the digits of a chart world into a statement about its cells.
LABEL: NEW (op114_n02b_row_law + gst_state_eq_of_prefix_residueS). -/
-- LABEL: NEW (op114_n02b_row_law + gst_state_eq_of_prefix_residueS)
theorem op114_n02b_zone_cells (u s j k r : Nat) (hs : 1 ≤ s) (h : r < (k + 1) * (s + j + 1) - s - 1) :
    gstDigit (gstNavigationConstant s (u * 3 ^ j)) r = gstDigit (op114_n02b_D u s j k (c (s + j))) r ∧
      gstCarry (gstNavigationConstant s (u * 3 ^ j)) r = gstCarry (op114_n02b_D u s j k (c (s + j))) r :=
  op114_n02b_cells_of_congr _ _ ((k + 1) * (s + j + 1) - s - 1) r (op114_n02b_row_law u s j k hs) (by omega)

/-- THE GATE OF THE WORLD IN THE ZONE: below the next entry row the world has a gate (digit two in GST+ or NULL)
at row r exactly when its k-term display has the cell (digit 2, carry 0 or 3) there.
LABEL: NEW (op114_n02b_zone_cells + op114_n6_space_carry). -/
-- LABEL: NEW (op114_n02b_zone_cells + op114_n6_space_carry)
theorem op114_n02b_zone_cell_iff (u s j k r : Nat) (hs : 1 ≤ s) (h : r < (k + 1) * (s + j + 1) - s - 1) :
    (N6ExoticSpace.instCanonical (gstNavigationConstant s (u * 3 ^ j))).gate r ↔
      (gstDigit (op114_n02b_D u s j k (c (s + j))) r = 2 ∧
        (gstCarry (op114_n02b_D u s j k (c (s + j))) r = 0 ∨
          gstCarry (op114_n02b_D u s j k (c (s + j))) r = 3)) := by
  have hc := op114_n02b_zone_cells u s j k r hs h
  have hspD := op114_n6_space_carry (op114_n02b_D u s j k (c (s + j))) (N6ExoticSpace.instCanonical _) r
  have hspeq : gstSpaceAt (gstNavigationConstant s (u * 3 ^ j)) r =
      gstSpaceAt (op114_n02b_D u s j k (c (s + j))) r := by
    unfold gstSpaceAt
    rw [hc.2]
  show gstDigit (gstNavigationConstant s (u * 3 ^ j)) r = 2 ∧
      (gstSpaceAt (gstNavigationConstant s (u * 3 ^ j)) r = GSTSpace.gstPlus ∨
        gstSpaceAt (gstNavigationConstant s (u * 3 ^ j)) r = GSTSpace.null) ↔
      (gstDigit (op114_n02b_D u s j k (c (s + j))) r = 2 ∧
        (gstCarry (op114_n02b_D u s j k (c (s + j))) r = 0 ∨
          gstCarry (op114_n02b_D u s j k (c (s + j))) r = 3))
  rw [hc.1, hspeq]
  constructor
  · rintro ⟨h2, hp | hn⟩
    · exact ⟨h2, Or.inr ((hspD.2.1).mp hp)⟩
    · exact ⟨h2, Or.inl ((hspD.1).mp hn)⟩
  · rintro ⟨h2, h0 | h3⟩
    · exact ⟨h2, Or.inr ((hspD.1).mpr h0)⟩
    · exact ⟨h2, Or.inl ((hspD.2.1).mpr h3)⟩

/-! ## 3. The first block: the linear odometer `u · c s` -/

/-- The display of order one: `D u s j 1 E = u · 3^j · E` (the term of order one enters at row j). -/
-- LABEL: NEW (op114_b4_sum_one + op114_b4_choose_one)
theorem op114_n02b_D_one (u s j E : Nat) : op114_n02b_D u s j 1 E = u * 3 ^ j * E := by
  unfold op114_n02b_D
  rw [op114_b4_sum_one]
  unfold op114_n02b_term
  rw [op114_b4_choose_one]
  have e1 : (s + j + 1) * 1 - s - 1 = j := by omega
  rw [e1, Nat.pow_one]

/-- THE FIRST BLOCK (cells): for `r ≤ s` the world `Q s u` and the linear odometer `u · c s` have the same
digit and the same carry at row r.
LABEL: NEW (op114_n02b_zone_cells at order one). -/
-- LABEL: NEW (op114_n02b_zone_cells)
theorem op114_n02b_first_block_cells (u s r : Nat) (hs : 1 ≤ s) (hr : r ≤ s) :
    gstDigit (gstNavigationConstant s u) r = gstDigit (u * c s) r ∧
      gstCarry (gstNavigationConstant s u) r = gstCarry (u * c s) r := by
  have h := op114_n02b_zone_cells u s 0 1 r hs (by omega)
  have he0 : s + 0 = s := rfl
  have hD : op114_n02b_D u s 0 1 (c (s + 0)) = u * c s := by
    rw [op114_n02b_D_one, Nat.pow_zero, Nat.mul_one, he0]
  have hq : u * 3 ^ 0 = u := by rw [Nat.pow_zero, Nat.mul_one]
  rw [hD, hq] at h
  exact h

/-- THE FIRST-BLOCK GATE LAW: for `r ≤ s`, the world `Q s u` has a gate at row r iff the linear odometer
`u · c s` has digit 2 and carry 0 or 3 there.
LABEL: NEW (op114_n02b_first_block_cells + op114_n6_space_carry). -/
-- LABEL: NEW (op114_n02b_first_block_cells + op114_n6_space_carry)
theorem op114_n02b_first_block_gate (u s r : Nat) (hs : 1 ≤ s) (hr : r ≤ s) :
    (N6ExoticSpace.instCanonical (gstNavigationConstant s u)).gate r ↔
      (gstDigit (u * c s) r = 2 ∧ (gstCarry (u * c s) r = 0 ∨ gstCarry (u * c s) r = 3)) := by
  have hc := op114_n02b_first_block_cells u s r hs hr
  have hsp := op114_n6_space_carry (u * c s) (N6ExoticSpace.instCanonical (u * c s)) r
  have hspeq : gstSpaceAt (gstNavigationConstant s u) r = gstSpaceAt (u * c s) r := by
    unfold gstSpaceAt
    rw [hc.2]
  show gstDigit (gstNavigationConstant s u) r = 2 ∧
      (gstSpaceAt (gstNavigationConstant s u) r = GSTSpace.gstPlus ∨
        gstSpaceAt (gstNavigationConstant s u) r = GSTSpace.null) ↔
      (gstDigit (u * c s) r = 2 ∧ (gstCarry (u * c s) r = 0 ∨ gstCarry (u * c s) r = 3))
  rw [hc.1, hspeq]
  constructor
  · rintro ⟨h2, hp | hn⟩
    · exact ⟨h2, Or.inr ((hsp.2.1).mp hp)⟩
    · exact ⟨h2, Or.inl ((hsp.1).mp hn)⟩
  · rintro ⟨h2, h0 | h3⟩
    · exact ⟨h2, Or.inr ((hsp.1).mpr h0)⟩
    · exact ⟨h2, Or.inl ((hsp.2.1).mpr h3)⟩

/-- THE FIRST-BLOCK GATE LAW BY RESIDUE: if `c s ≡ R (mod 3^n)` and `r + 1 ≤ n ≤ ...`, the gate of `Q s u` at
row `r ≤ s` is decided by the residue class `u mod 3^n` through the cells of `(u mod 3^n) · R`.
LABEL: NEW (op114_n02b_first_block_gate + op114_n02b_cells_of_congr). -/
-- LABEL: NEW (op114_n02b_first_block_gate + op114_n02b_cells_of_congr)
theorem op114_n02b_first_block_gate_of_residue (u s r n R : Nat) (hs : 1 ≤ s) (hr : r ≤ s)
    (hR : c s % 3 ^ n = R % 3 ^ n) (hsize : r + 1 ≤ n) :
    (N6ExoticSpace.instCanonical (gstNavigationConstant s u)).gate r ↔
      (gstDigit (u % 3 ^ n * R) r = 2 ∧
        (gstCarry (u % 3 ^ n * R) r = 0 ∨ gstCarry (u % 3 ^ n * R) r = 3)) := by
  rw [op114_n02b_first_block_gate u s r hs hr]
  have hm : u * c s % 3 ^ n = u % 3 ^ n * R % 3 ^ n := by
    calc u * c s % 3 ^ n = (u % 3 ^ n) * (c s % 3 ^ n) % 3 ^ n := Nat.mul_mod u (c s) (3 ^ n)
      _ = (u % 3 ^ n) * (R % 3 ^ n) % 3 ^ n := by rw [hR]
      _ = ((u % 3 ^ n) % 3 ^ n) * (R % 3 ^ n) % 3 ^ n := by rw [Nat.mod_mod]
      _ = (u % 3 ^ n) * R % 3 ^ n := (Nat.mul_mod (u % 3 ^ n) R (3 ^ n)).symm
  have hc := op114_n02b_cells_of_congr (u * c s) (u % 3 ^ n * R) n r hm hsize
  rw [hc.1, hc.2]

/-- GATE TABLE, ROW 0 (every `s ≥ 1`): the world `Q s u` has a gate at row 0 iff `u ≡ 2 (mod 3)`.
LABEL: NEW (op114_n02b_first_block_gate + c_mod3). -/
-- LABEL: NEW (op114_n02b_first_block_gate + c_mod3)
theorem op114_n02b_gate_row_zero (s u : Nat) (hs : 1 ≤ s) :
    (N6ExoticSpace.instCanonical (gstNavigationConstant s u)).gate 0 ↔ u % 3 = 2 := by
  rw [op114_n02b_first_block_gate u s 0 hs (by omega)]
  rw [op114_my34_digit_zero, op114_r2_carry_zero_at_zero]
  have hm : u * c s % 3 = u % 3 := by
    rw [Nat.mul_mod, c_mod3 s hs, Nat.mul_one, Nat.mod_mod]
  rw [hm]
  constructor
  · rintro ⟨h, _⟩
    exact h
  · intro h
    exact ⟨h, Or.inl rfl⟩

/-- GATE TABLE, ROW 1 (every `s ≥ 1`): the world `Q s u` has a gate at row 1 iff `u ≡ 6 (mod 9)`.
LABEL: NEW (op114_n02b_first_block_gate_of_residue at `c s ≡ 7 (mod 9)` + kernel table). -/
-- LABEL: NEW (op114_n02b_first_block_gate_of_residue + c_mod9 + kernel table)
theorem op114_n02b_gate_row_one (s u : Nat) (hs : 1 ≤ s) :
    (N6ExoticSpace.instCanonical (gstNavigationConstant s u)).gate 1 ↔ u % 9 = 6 := by
  have h9 : (3 : Nat) ^ 2 = 9 := by decide
  have hR : c s % 3 ^ 2 = 7 % 3 ^ 2 := by
    rw [h9, c_mod9 s hs]
  rw [op114_n02b_first_block_gate_of_residue u s 1 2 7 hs (by omega) hR (by omega), h9]
  have htab : ∀ v < 9, (gstDigit (v * 7) 1 = 2 ∧ (gstCarry (v * 7) 1 = 0 ∨ gstCarry (v * 7) 1 = 3)) ↔ v = 6 := by
    decide
  exact htab (u % 9) (Nat.mod_lt u (by decide))

/-- GATE TABLE, ROW 2 (every `s ≥ 2`): the world `Q s u` has a gate at row 2 iff `u mod 27 ∈ {5, 8, 10, 13, 18}`.
LABEL: NEW (op114_n02b_first_block_gate_of_residue at `c s ≡ 16 (mod 27)` + kernel table). -/
-- LABEL: NEW (op114_n02b_first_block_gate_of_residue + op114_s3_c_mod27 + kernel table)
theorem op114_n02b_gate_row_two (s u : Nat) (hs : 2 ≤ s) :
    (N6ExoticSpace.instCanonical (gstNavigationConstant s u)).gate 2 ↔
      (u % 27 = 5 ∨ u % 27 = 8 ∨ u % 27 = 10 ∨ u % 27 = 13 ∨ u % 27 = 18) := by
  have h27 : (3 : Nat) ^ 3 = 27 := by decide
  have hR : c s % 3 ^ 3 = 16 % 3 ^ 3 := by
    rw [h27, op114_s3_c_mod27 s hs]
  rw [op114_n02b_first_block_gate_of_residue u s 2 3 16 (by omega) (by omega) hR (by omega), h27]
  have htab : ∀ v < 27, (gstDigit (v * 16) 2 = 2 ∧ (gstCarry (v * 16) 2 = 0 ∨ gstCarry (v * 16) 2 = 3)) ↔
      (v = 5 ∨ v = 8 ∨ v = 10 ∨ v = 13 ∨ v = 18) := by
    decide
  exact htab (u % 27) (Nat.mod_lt u (by decide))

/-- GATE TABLE, ROW 3 (every `s ≥ 3`): the world `Q s u` has a gate at row 3 iff `u mod 81` is one of the
thirteen classes `5, 10, 15, 20, 24, 25, 29, 30, 34, 39, 44, 49, 54`.
LABEL: NEW (op114_n02b_first_block_gate_of_residue at `c s ≡ 16 (mod 81)` + kernel table). -/
-- LABEL: NEW (op114_n02b_first_block_gate_of_residue + c_mod81_stable + kernel table)
theorem op114_n02b_gate_row_three (s u : Nat) (hs : 3 ≤ s) :
    (N6ExoticSpace.instCanonical (gstNavigationConstant s u)).gate 3 ↔
      (u % 81 = 5 ∨ u % 81 = 10 ∨ u % 81 = 15 ∨ u % 81 = 20 ∨ u % 81 = 24 ∨ u % 81 = 25 ∨ u % 81 = 29 ∨
        u % 81 = 30 ∨ u % 81 = 34 ∨ u % 81 = 39 ∨ u % 81 = 44 ∨ u % 81 = 49 ∨ u % 81 = 54) := by
  have h81 : (3 : Nat) ^ 4 = 81 := by decide
  have hR : c s % 3 ^ 4 = 16 % 3 ^ 4 := by
    rw [h81, c_mod81_stable s hs]
  rw [op114_n02b_first_block_gate_of_residue u s 3 4 16 (by omega) (by omega) hR (by omega), h81]
  have htab : ∀ v < 81, (gstDigit (v * 16) 3 = 2 ∧ (gstCarry (v * 16) 3 = 0 ∨ gstCarry (v * 16) 3 = 3)) ↔
      (v = 5 ∨ v = 10 ∨ v = 15 ∨ v = 20 ∨ v = 24 ∨ v = 25 ∨ v = 29 ∨ v = 30 ∨ v = 34 ∨ v = 39 ∨ v = 44 ∨
        v = 49 ∨ v = 54) := by
    decide
  exact htab (u % 81) (Nat.mod_lt u (by decide))

/-- THE TARGET INSTANCE: the world of the exponent two has a gate at row 0 for every scale (`2 · c s ≡ 2 mod 3`
with carry 0), hence a Navigation witness.
LABEL: NEW (instance of op114_n02b_gate_row_zero through op114_n6_witness_iff_gate). -/
-- LABEL: NEW (instance of op114_n02b_gate_row_zero)
theorem op114_n02b_gate_two_zero (s : Nat) (hs : 1 ≤ s) :
    (N6ExoticSpace.instCanonical (gstNavigationConstant s 2)).gate 0 ∧
      GSTNavigationWitness (gstNavigationConstant s 2) :=
  ⟨(op114_n02b_gate_row_zero s 2 hs).2 (by decide),
    (op114_n6_witness_iff_gate _ _).2 ⟨0, (op114_n02b_gate_row_zero s 2 hs).2 (by decide)⟩⟩

/-- THE UNIT FAMILIES IN THE FIRST BLOCK (`s ≥ 2`): `u = 5` has gates at rows 0, 2 and 3 (`s ≥ 3`); `u = 6, 15, 24`
have a gate at row 1 (every `s ≥ 1`).
LABEL: NEW (instances of the residue tables of rows 0, 1, 2, 3). -/
-- LABEL: NEW (instances of op114_n02b_gate_row_zero / _one / _two / _three)
theorem op114_n02b_families_first_block (s : Nat) (hs : 2 ≤ s) :
    (N6ExoticSpace.instCanonical (gstNavigationConstant s 5)).gate 0 ∧
      (N6ExoticSpace.instCanonical (gstNavigationConstant s 5)).gate 2 ∧
      (N6ExoticSpace.instCanonical (gstNavigationConstant s 6)).gate 1 ∧
      (N6ExoticSpace.instCanonical (gstNavigationConstant s 15)).gate 1 ∧
      (N6ExoticSpace.instCanonical (gstNavigationConstant s 24)).gate 1 ∧
      ((3 ≤ s) → (N6ExoticSpace.instCanonical (gstNavigationConstant s 5)).gate 3) :=
  ⟨(op114_n02b_gate_row_zero s 5 (by omega)).2 (by decide),
    (op114_n02b_gate_row_two s 5 hs).2 (by decide),
    (op114_n02b_gate_row_one s 6 (by omega)).2 (by decide),
    (op114_n02b_gate_row_one s 15 (by omega)).2 (by decide),
    (op114_n02b_gate_row_one s 24 (by omega)).2 (by decide),
    fun hs3 => (op114_n02b_gate_row_three s 5 hs3).2 (by decide)⟩

/-- Division by a common factor: `k m / (k n) = m / n` for `k, n > 0`. -/
-- LABEL: NEW (elementary: core `Nat.div_add_mod` + op114_n02b_mod_mul_left)
theorem op114_n02b_div_mul_cancel (k m n : Nat) (hk : 0 < k) (hn : 0 < n) : k * m / (k * n) = m / n := by
  have hmod : k * m % (k * n) = k * (m % n) := op114_n02b_mod_mul_left k m n
  have hd := Nat.div_add_mod (k * m) (k * n)
  rw [hmod] at hd
  have h2 : k * n * (m / n) + k * (m % n) = k * m := by
    rw [Nat.mul_assoc, ← Nat.mul_add, Nat.div_add_mod m n]
  have h3 : k * n * ((k * m) / (k * n)) = k * n * (m / n) := by omega
  exact Nat.mul_left_cancel (Nat.mul_pos hk hn) h3

/-- THE SHIFT BY `3^j`: multiplying a number by `3^j` shifts its cells (digit and carry) by `j` rows.
LABEL: NEW (the digit part is B2 `op114_b2_digit_shift`; the carry part is new). -/
-- LABEL: NEW (carry part new; digit part = op114_b2_digit_shift)
theorem op114_n02b_shift_cells (j q y : Nat) :
    gstDigit (3 ^ j * y) (j + q) = gstDigit y q ∧ gstCarry (3 ^ j * y) (j + q) = gstCarry y q := by
  have hpow : 3 ^ (j + q) = 3 ^ j * 3 ^ q := Nat.pow_add 3 j q
  have hmod : 3 ^ j * y % 3 ^ (j + q) = 3 ^ j * (y % 3 ^ q) := by
    rw [hpow, op114_n02b_mod_mul_left]
  have hj : 0 < 3 ^ j := Nat.pow_pos (by decide)
  have hq : 0 < 3 ^ q := Nat.pow_pos (by decide)
  refine ⟨?_, ?_⟩
  · show 3 ^ j * y / 3 ^ (j + q) % 3 = y / 3 ^ q % 3
    rw [hpow, op114_n02b_div_mul_cancel (3 ^ j) y (3 ^ q) hj hq]
  · show (4 * (3 ^ j * y % 3 ^ (j + q))) / 3 ^ (j + q) = (4 * (y % 3 ^ q)) / 3 ^ q
    have h4 : 4 * (3 ^ j * (y % 3 ^ q)) = 3 ^ j * (4 * (y % 3 ^ q)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hmod, h4, hpow, op114_n02b_div_mul_cancel (3 ^ j) (4 * (y % 3 ^ q)) (3 ^ q) hj hq]

/-- THE CHART ROWS OF THE WORLD `Q s (u · 3^j)`: for `q ≤ s + j`, row `j + q` of the world is row `q` of the
linear odometer `u · c (s+j)` of the deeper scale (digit and carry).  The first block is the case `j = 0`.
LABEL: NEW (op114_n02b_scale_shift + op114_n02b_first_block_cells + op114_n02b_shift_cells). -/
-- LABEL: NEW (op114_n02b_scale_shift + op114_n02b_first_block_cells + op114_n02b_shift_cells)
theorem op114_n02b_spine_cells (u s j q : Nat) (hs : 1 ≤ s) (hq : q ≤ s + j) :
    gstDigit (gstNavigationConstant s (u * 3 ^ j)) (j + q) = gstDigit (u * c (s + j)) q ∧
      gstCarry (gstNavigationConstant s (u * 3 ^ j)) (j + q) = gstCarry (u * c (s + j)) q := by
  rw [op114_n02b_scale_shift u s j hs]
  have h := op114_n02b_first_block_cells u (s + j) q (by omega) hq
  have hs' := op114_n02b_shift_cells j q (gstNavigationConstant (s + j) u)
  rw [hs'.1, hs'.2]
  exact h

/-! ## 4. The second block: the two-term display -/

/-- The display of order two: `D u s j 2 E = u · 3^j · E + 3^(s+2j+1) · (C(u,2) · E^2)` (the term of order two
enters at row `s + 2j + 1`). -/
-- LABEL: NEW (op114_b4_sum_two + op114_b4_choose_one)
theorem op114_n02b_D_two (u s j E : Nat) :
    op114_n02b_D u s j 2 E = u * 3 ^ j * E + 3 ^ (s + 2 * j + 1) * (op114_a2_choose u 2 * E ^ 2) := by
  unfold op114_n02b_D
  rw [op114_b4_sum_two]
  unfold op114_n02b_term
  rw [op114_b4_choose_one]
  have e1 : (s + j + 1) * 1 - s - 1 = j := by omega
  have e2 : (s + j + 1) * 2 - s - 1 = s + 2 * j + 1 := by omega
  rw [e1, e2, Nat.pow_one]
  ac_rfl

/-- THE CELLS OF A NUMBER `a + 3^p · b` AT ROWS `p + q`: the digit is the digit of `a / 3^p + b` at row q, the
carry is the seeded carry `gstAffineMulCarry 4 (gstCarry a p) (a / 3^p + b) q` with the seed `gstCarry a p`.
LABEL: NEW (monolith `gst_affine_shift_digit_exact` / `gst_affine_shift_carry_exact` (L5600, L5611) ×
`Nat.div_add_mod`). -/
-- LABEL: NEW (gst_affine_shift_digit_exact / gst_affine_shift_carry_exact + Nat.div_add_mod)
theorem op114_n02b_shift_cells_add (a b p q : Nat) :
    gstDigit (a + 3 ^ p * b) (p + q) = gstDigit (a / 3 ^ p + b) q ∧
      gstCarry (a + 3 ^ p * b) (p + q) = gstAffineMulCarry 4 (gstCarry a p) (a / 3 ^ p + b) q := by
  have hc0 : a % 3 ^ p < 3 ^ p := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hd := gst_affine_shift_digit_exact (a % 3 ^ p) (a / 3 ^ p + b) p q hc0
  have hcar := gst_affine_shift_carry_exact (a % 3 ^ p) (a / 3 ^ p + b) p q hc0
  have hsplit : a % 3 ^ p + 3 ^ p * (a / 3 ^ p + b) = a + 3 ^ p * b := by
    have h := Nat.div_add_mod a (3 ^ p)
    rw [Nat.mul_add]
    omega
  rw [hsplit] at hd hcar
  refine ⟨hd, ?_⟩
  rw [hcar]
  rfl

/-- THE SECOND BLOCK (cells): for `q ≤ s`, row `s + 1 + q` of the world `Q s u` has the digit of
`L = u · c s / 3^(s+1) + C(u,2) · c s^2` at row q and the seeded carry of `L` with the seed `gstCarry (u · c s) (s+1)`.
LABEL: NEW (op114_n02b_zone_cells at order two + op114_n02b_D_two + op114_n02b_shift_cells_add). -/
-- LABEL: NEW (op114_n02b_zone_cells + op114_n02b_D_two + op114_n02b_shift_cells_add)
theorem op114_n02b_second_block_cells (u s q : Nat) (hs : 1 ≤ s) (hq : q ≤ s) :
    gstDigit (gstNavigationConstant s u) (s + 1 + q) =
        gstDigit (u * c s / 3 ^ (s + 1) + op114_a2_choose u 2 * c s ^ 2) q ∧
      gstCarry (gstNavigationConstant s u) (s + 1 + q) =
        gstAffineMulCarry 4 (gstCarry (u * c s) (s + 1)) (u * c s / 3 ^ (s + 1) + op114_a2_choose u 2 * c s ^ 2) q := by
  have h := op114_n02b_zone_cells u s 0 2 (s + 1 + q) hs (by omega)
  have he1 : s + 2 * 0 + 1 = s + 1 := by omega
  have he0 : s + 0 = s := rfl
  have hD : op114_n02b_D u s 0 2 (c (s + 0)) =
      u * c s + 3 ^ (s + 1) * (op114_a2_choose u 2 * c s ^ 2) := by
    rw [op114_n02b_D_two, Nat.pow_zero, Nat.mul_one, he1, he0]
  have hq0 : u * 3 ^ 0 = u := by rw [Nat.pow_zero, Nat.mul_one]
  rw [hD, hq0] at h
  have hs' := op114_n02b_shift_cells_add (u * c s) (op114_a2_choose u 2 * c s ^ 2) (s + 1) q
  rw [h.1, h.2]
  exact hs'

/-- The digit at row 0 of `a / 3^k + c · E^2` for a unit `E ≡ 1 (mod 3)`: `(digit a k + c) % 3`. -/
-- LABEL: NEW (elementary: core `Nat.add_mod`, `Nat.mul_mod`, `Nat.mod_mod`)
theorem op114_n02b_digit_zero_add_square (a k c E : Nat) (hE : E % 3 = 1) :
    gstDigit (a / 3 ^ k + c * E ^ 2) 0 = (gstDigit a k + c) % 3 := by
  have hcs : E ^ 2 % 3 = 1 := by
    rw [Nat.pow_two, Nat.mul_mod, hE]
  have h3 : c * E ^ 2 % 3 = c % 3 := by
    rw [Nat.mul_mod, hcs, Nat.mul_one, Nat.mod_mod]
  have hlhs : gstDigit (a / 3 ^ k + c * E ^ 2) 0 = (a / 3 ^ k % 3 + c % 3) % 3 := by
    rw [op114_my34_digit_zero, Nat.add_mod, h3]
  have hd : gstDigit a k = a / 3 ^ k % 3 := rfl
  have hrhs : (gstDigit a k + c) % 3 = (a / 3 ^ k % 3 + c % 3) % 3 := by
    rw [hd, Nat.add_mod, Nat.mod_mod]
  rw [hlhs, hrhs]

/-- THE ROW `s+1` LAW (digit): row `s+1` of the world `Q s u` is `(trit (s+1) of u · c s + C(u,2)) % 3` — the
first nonlinear row of the chart world (B4 `op114_b4_row_two_j_two` on the worlds).
LABEL: NEW (op114_n02b_second_block_cells + op114_n02b_digit_zero_add_square + c_mod3). -/
-- LABEL: NEW (op114_n02b_second_block_cells + op114_n02b_digit_zero_add_square + c_mod3)
theorem op114_n02b_row_s_plus_one (u s : Nat) (hs : 1 ≤ s) :
    gstDigit (gstNavigationConstant s u) (s + 1) = (gstDigit (u * c s) (s + 1) + op114_a2_choose u 2) % 3 := by
  have h := (op114_n02b_second_block_cells u s 0 hs (by omega)).1
  have hq0 : s + 1 + 0 = s + 1 := by omega
  rw [hq0] at h
  rw [h, op114_n02b_digit_zero_add_square (u * c s) (s + 1) (op114_a2_choose u 2) (c s) (c_mod3 s hs)]

/-- THE ROW `s+1` LAW (carry): the carry of the world at row `s+1` is the carry of the linear odometer at row `s+1`.
LABEL: NEW (op114_n02b_second_block_cells at q = 0). -/
-- LABEL: NEW (op114_n02b_second_block_cells)
theorem op114_n02b_carry_s_plus_one (u s : Nat) (hs : 1 ≤ s) :
    gstCarry (gstNavigationConstant s u) (s + 1) = gstCarry (u * c s) (s + 1) := by
  have h := (op114_n02b_second_block_cells u s 0 hs (by omega)).2
  have hq0 : s + 1 + 0 = s + 1 := by omega
  rw [hq0] at h
  rw [h]
  show (gstCarry (u * c s) (s + 1) +
      4 * ((u * c s / 3 ^ (s + 1) + op114_a2_choose u 2 * c s ^ 2) % 3 ^ 0)) / 3 ^ 0 = gstCarry (u * c s) (s + 1)
  rw [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero, Nat.div_one]

/-- THE ROW `s+1` LAW (gate): the world `Q s u` has a gate at row `s+1` iff `(trit (s+1) of u · c s + C(u,2)) % 3 = 2`
and the carry of `u · c s` at row `s+1` is 0 or 3.
LABEL: NEW (op114_n02b_row_s_plus_one + op114_n02b_carry_s_plus_one + op114_n6_space_carry). -/
-- LABEL: NEW (op114_n02b_row_s_plus_one + op114_n02b_carry_s_plus_one + op114_n6_space_carry)
theorem op114_n02b_gate_row_s_plus_one (u s : Nat) (hs : 1 ≤ s) :
    (N6ExoticSpace.instCanonical (gstNavigationConstant s u)).gate (s + 1) ↔
      ((gstDigit (u * c s) (s + 1) + op114_a2_choose u 2) % 3 = 2 ∧
        (gstCarry (u * c s) (s + 1) = 0 ∨ gstCarry (u * c s) (s + 1) = 3)) := by
  have hsp := op114_n6_space_carry (gstNavigationConstant s u) (N6ExoticSpace.instCanonical _) (s + 1)
  show gstDigit (gstNavigationConstant s u) (s + 1) = 2 ∧
      (gstSpaceAt (gstNavigationConstant s u) (s + 1) = GSTSpace.gstPlus ∨
        gstSpaceAt (gstNavigationConstant s u) (s + 1) = GSTSpace.null) ↔
      ((gstDigit (u * c s) (s + 1) + op114_a2_choose u 2) % 3 = 2 ∧
        (gstCarry (u * c s) (s + 1) = 0 ∨ gstCarry (u * c s) (s + 1) = 3))
  constructor
  · rintro ⟨h2, hp | hn⟩
    · rw [op114_n02b_row_s_plus_one u s hs] at h2
      exact ⟨h2, Or.inr ((op114_n02b_carry_s_plus_one u s hs).symm.trans ((hsp.2.1).mp hp))⟩
    · rw [op114_n02b_row_s_plus_one u s hs] at h2
      exact ⟨h2, Or.inl ((op114_n02b_carry_s_plus_one u s hs).symm.trans ((hsp.1).mp hn))⟩
  · rintro ⟨h2, h03⟩
    show gstDigit (gstNavigationConstant s u) (s + 1) = 2 ∧
      (gstSpaceAt (gstNavigationConstant s u) (s + 1) = GSTSpace.gstPlus ∨
        gstSpaceAt (gstNavigationConstant s u) (s + 1) = GSTSpace.null)
    refine ⟨?_, ?_⟩
    · rw [op114_n02b_row_s_plus_one u s hs]
      exact h2
    · rcases h03 with h0 | h3
      · exact Or.inr ((hsp.1).mpr ((op114_n02b_carry_s_plus_one u s hs).trans h0))
      · exact Or.inl ((hsp.2.1).mpr ((op114_n02b_carry_s_plus_one u s hs).trans h3))

/-- THE FIRST NONLINEAR ROW OF THE CHART WORLD `Q s (u · 3^j)`: row `s + 2j + 1` (the entry row of the term of
order two) is `(trit (s+j+1) of u · c (s+j) + C(u,2)) % 3`.
LABEL: NEW (op114_n02b_zone_cells at order two + op114_n02b_shift_cells_add + op114_n02b_div_mul_cancel). -/
-- LABEL: NEW (op114_n02b_zone_cells + op114_n02b_D_two + op114_n02b_shift_cells_add)
theorem op114_n02b_row_first_nonlinear (u s j : Nat) (hs : 1 ≤ s) :
    gstDigit (gstNavigationConstant s (u * 3 ^ j)) (s + 2 * j + 1) =
      (gstDigit (u * c (s + j)) (s + j + 1) + op114_a2_choose u 2) % 3 := by
  have h := (op114_n02b_zone_cells u s j 2 (s + 2 * j + 1) hs (by omega)).1
  have hD : op114_n02b_D u s j 2 (c (s + j)) =
      u * 3 ^ j * c (s + j) + 3 ^ (s + 2 * j + 1) * (op114_a2_choose u 2 * c (s + j) ^ 2) :=
    op114_n02b_D_two u s j (c (s + j))
  rw [hD] at h
  rw [h]
  have hs' := (op114_n02b_shift_cells_add (u * 3 ^ j * c (s + j)) (op114_a2_choose u 2 * c (s + j) ^ 2)
    (s + 2 * j + 1) 0).1
  have he0 : s + 2 * j + 1 + 0 = s + 2 * j + 1 := by omega
  rw [he0] at hs'
  rw [hs']
  have hpow : 3 ^ (s + 2 * j + 1) = 3 ^ j * 3 ^ (s + j + 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have harr : u * 3 ^ j * c (s + j) = 3 ^ j * (u * c (s + j)) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hdiv : u * 3 ^ j * c (s + j) / 3 ^ (s + 2 * j + 1) = u * c (s + j) / 3 ^ (s + j + 1) := by
    rw [harr, hpow]
    exact op114_n02b_div_mul_cancel (3 ^ j) (u * c (s + j)) (3 ^ (s + j + 1)) (Nat.pow_pos (by decide))
      (Nat.pow_pos (by decide))
  rw [hdiv, op114_n02b_digit_zero_add_square (u * c (s + j)) (s + j + 1) (op114_a2_choose u 2) (c (s + j))
    (c_mod3 (s + j) (by omega))]

/-! ## 5. The kernel classification of the gate-free origins -/

/-- The chart `s = 3` read through the two-term display: below row 8 the world `Q 3 u` has a gate at row r iff
the number `u · c 3 + 81 · (C(u,2) · c 3^2)` has the cell (digit 2, carry 0 or 3) there (`c 3 = 222399981598543`).
LABEL: NEW (op114_n02b_zone_cell_iff at k = 2 + kernel numeral `c 3`). -/
-- LABEL: NEW (op114_n02b_zone_cell_iff + kernel numeral c 3)
theorem op114_n02b_class_three_bridge (u r : Nat) (hr : r < 8) :
    (N6ExoticSpace.instCanonical (gstNavigationConstant 3 u)).gate r ↔ (gstDigit (u * 222399981598543 + 81 * (op114_a2_choose u 2 * 222399981598543 ^ 2)) r = 2 ∧ (gstCarry (u * 222399981598543 + 81 * (op114_a2_choose u 2 * 222399981598543 ^ 2)) r = 0 ∨ gstCarry (u * 222399981598543 + 81 * (op114_a2_choose u 2 * 222399981598543 ^ 2)) r = 3)) := by
  have hc : c (3 + 0) = 222399981598543 := by decide
  have he : 3 + 2 * 0 + 1 = 4 := by decide
  have h4 : (3 : Nat) ^ 4 = 81 := by decide
  have hq0 : u * 3 ^ 0 = u := by rw [Nat.pow_zero, Nat.mul_one]
  have h := op114_n02b_zone_cell_iff u 3 0 2 r (by omega) hr
  rw [hq0] at h
  rw [h, op114_n02b_D_two, hc, he, h4, Nat.pow_zero, Nat.mul_one]

/-- KERNEL CLASSIFICATION, CHART `s = 3`: among the origins `u < 81` the numbers `u · c 3 + 81 · (C(u,2) · c 3^2)`
(the two-term displays of the worlds `Q 3 u`) without a cell (digit 2, carry 0 or 3) in rows 0..7 are exactly the
zero origin and the twelve origins `7, 16, 19, 21, 22, 31, 46, 52, 58, 61, 63, 76`.
LABEL: NEW (kernel `decide` on the two-term display of op114_n02b_class_three_bridge). -/
-- LABEL: NEW (kernel decide)
theorem op114_n02b_class_three :
    ∀ u < 81, (∀ r < 8, ¬ (gstDigit (u * 222399981598543 + 81 * (op114_a2_choose u 2 * 222399981598543 ^ 2)) r = 2 ∧ (gstCarry (u * 222399981598543 + 81 * (op114_a2_choose u 2 * 222399981598543 ^ 2)) r = 0 ∨ gstCarry (u * 222399981598543 + 81 * (op114_a2_choose u 2 * 222399981598543 ^ 2)) r = 3))) ↔ (u = 0 ∨ u = 7 ∨ u = 16 ∨ u = 19 ∨ u = 21 ∨ u = 22 ∨ u = 31 ∨ u = 46 ∨ u = 52 ∨ u = 58 ∨ u = 61 ∨ u = 63 ∨ u = 76) := by
  decide

/-- KERNEL CLASSIFICATION, CHART `s = 3`, IN THE GATE VOCABULARY: the worlds `Q 3 u` (`u < 81`) with no gate in
rows 0..7 are exactly the zero world and the twelve origins above.
LABEL: NEW (op114_n02b_class_three_bridge + op114_n02b_class_three). -/
-- LABEL: NEW (op114_n02b_class_three_bridge + op114_n02b_class_three)
theorem op114_n02b_class_three_gate :
    ∀ u < 81, (∀ r < 8, ¬ (N6ExoticSpace.instCanonical (gstNavigationConstant 3 u)).gate r) ↔
      (u = 0 ∨ u = 7 ∨ u = 16 ∨ u = 19 ∨ u = 21 ∨ u = 22 ∨ u = 31 ∨ u = 46 ∨ u = 52 ∨ u = 58 ∨ u = 61 ∨ u = 63 ∨ u = 76) := by
  intro u hu
  refine Iff.trans ?_ (op114_n02b_class_three u hu)
  constructor
  · intro h r hr hcell
    exact h r hr ((op114_n02b_class_three_bridge u r hr).2 hcell)
  · intro h r hr hgate
    exact h r hr ((op114_n02b_class_three_bridge u r hr).1 hgate)

/-- The chart `s = 4` read through the two-term display: below row 10 the world `Q 4 u` has a gate at row r iff
the number `u · c 4 + 243 · (C(u,2) · c 4^2)` has the cell (digit 2, carry 0 or 3) there.
LABEL: NEW (op114_n02b_zone_cell_iff at k = 2 + kernel numeral `c 4`). -/
-- LABEL: NEW (op114_n02b_zone_cell_iff + kernel numeral c 4)
theorem op114_n02b_class_four_bridge (u r : Nat) (hr : r < 10) :
    (N6ExoticSpace.instCanonical (gstNavigationConstant 4 u)).gate r ↔ (gstDigit ((u) * 24057640120673299065081231814259802792690247621 + 243 * (op114_a2_choose (u) 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 2 ∧ (gstCarry ((u) * 24057640120673299065081231814259802792690247621 + 243 * (op114_a2_choose (u) 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 0 ∨ gstCarry ((u) * 24057640120673299065081231814259802792690247621 + 243 * (op114_a2_choose (u) 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 3)) := by
  have hc : c (4 + 0) = 24057640120673299065081231814259802792690247621 := by decide
  have he : 4 + 2 * 0 + 1 = 5 := by decide
  have h5 : (3 : Nat) ^ 5 = 243 := by decide
  have hq0 : u * 3 ^ 0 = u := by rw [Nat.pow_zero, Nat.mul_one]
  have h := op114_n02b_zone_cell_iff u 4 0 2 r (by omega) hr
  rw [hq0] at h
  rw [h, op114_n02b_D_two, hc, he, h5, Nat.pow_zero, Nat.mul_one]

/-- KERNEL CLASSIFICATION, CHART `s = 4`, FIRST BLOCK OF ORIGINS (`u = v < 81`): the two-term displays of the
worlds `Q 4 v` without a cell (digit 2, carry 0 or 3) in rows 0..9 are exactly the origins `0, 7, 58, 70, 79`
(the quadratic coefficient is written in the closed form `u (u − 1) / 2` of N01B `op114_n01b_choose_two`, so that
the kernel sees no deep recursion).
LABEL: NEW (kernel `decide` on the two-term display of op114_n02b_class_four_bridge). -/
-- LABEL: NEW (kernel decide)
theorem op114_n02b_class_four_zero :
    ∀ v < 81, (∀ r < 10, ¬ (gstDigit (v * 24057640120673299065081231814259802792690247621 + 243 * (v * (v - 1) / 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 2 ∧ (gstCarry (v * 24057640120673299065081231814259802792690247621 + 243 * (v * (v - 1) / 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 0 ∨ gstCarry (v * 24057640120673299065081231814259802792690247621 + 243 * (v * (v - 1) / 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 3))) ↔ (v = 0 ∨ v = 7 ∨ v = 58 ∨ v = 70 ∨ v = 79) := by
  decide

/-- KERNEL CLASSIFICATION, CHART `s = 4`, SECOND BLOCK OF ORIGINS (`u = v + 81`, `v < 81`): the two-term displays
of the worlds `Q 4 (v + 81)` without a cell in rows 0..9 are exactly the origins
`82, 84, 85, 88, 97, 103, 124, 127, 133, 139, 156, 160`.
LABEL: NEW (kernel `decide` on the two-term display of op114_n02b_class_four_bridge). -/
-- LABEL: NEW (kernel decide)
theorem op114_n02b_class_four_one :
    ∀ v < 81, (∀ r < 10, ¬ (gstDigit ((v + 81) * 24057640120673299065081231814259802792690247621 + 243 * ((v + 81) * ((v + 81) - 1) / 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 2 ∧ (gstCarry ((v + 81) * 24057640120673299065081231814259802792690247621 + 243 * ((v + 81) * ((v + 81) - 1) / 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 0 ∨ gstCarry ((v + 81) * 24057640120673299065081231814259802792690247621 + 243 * ((v + 81) * ((v + 81) - 1) / 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 3))) ↔ (v + 81 = 82 ∨ v + 81 = 84 ∨ v + 81 = 85 ∨ v + 81 = 88 ∨ v + 81 = 97 ∨ v + 81 = 103 ∨ v + 81 = 124 ∨ v + 81 = 127 ∨ v + 81 = 133 ∨ v + 81 = 139 ∨ v + 81 = 156 ∨ v + 81 = 160) := by
  decide

/-- KERNEL CLASSIFICATION, CHART `s = 4`, THIRD BLOCK OF ORIGINS (`u = v + 162`, `v < 81`): the two-term displays
of the worlds `Q 4 (v + 162)` without a cell in rows 0..9 are exactly the origins `174, 184, 189, 220, 223`.
LABEL: NEW (kernel `decide` on the two-term display of op114_n02b_class_four_bridge). -/
-- LABEL: NEW (kernel decide)
theorem op114_n02b_class_four_two :
    ∀ v < 81, (∀ r < 10, ¬ (gstDigit ((v + 162) * 24057640120673299065081231814259802792690247621 + 243 * ((v + 162) * ((v + 162) - 1) / 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 2 ∧ (gstCarry ((v + 162) * 24057640120673299065081231814259802792690247621 + 243 * ((v + 162) * ((v + 162) - 1) / 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 0 ∨ gstCarry ((v + 162) * 24057640120673299065081231814259802792690247621 + 243 * ((v + 162) * ((v + 162) - 1) / 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 3))) ↔ (v + 162 = 174 ∨ v + 162 = 184 ∨ v + 162 = 189 ∨ v + 162 = 220 ∨ v + 162 = 223) := by
  decide

/-- KERNEL CLASSIFICATION, CHART `s = 4`, IN THE GATE VOCABULARY: the worlds `Q 4 u` (`u < 243`) with no gate in
rows 0..9 are exactly the zero world and the twenty-one origins
`7, 58, 70, 79, 82, 84, 85, 88, 97, 103, 124, 127, 133, 139, 156, 160, 174, 184, 189, 220, 223`.
LABEL: NEW (op114_n02b_class_four_bridge + N01B `op114_n01b_choose_two` + the three block classifications). -/
-- LABEL: NEW (op114_n02b_class_four_bridge + op114_n01b_choose_two + block classifications)
theorem op114_n02b_class_four_gate :
    ∀ u < 243, (∀ r < 10, ¬ (N6ExoticSpace.instCanonical (gstNavigationConstant 4 u)).gate r) ↔
      (u = 0 ∨ u = 7 ∨ u = 58 ∨ u = 70 ∨ u = 79 ∨ u = 82 ∨ u = 84 ∨ u = 85 ∨ u = 88 ∨ u = 97 ∨ u = 103 ∨ u = 124 ∨ u = 127 ∨ u = 133 ∨ u = 139 ∨ u = 156 ∨ u = 160 ∨ u = 174 ∨ u = 184 ∨ u = 189 ∨ u = 220 ∨ u = 223) := by
  intro u hu
  have hgc : (∀ r < 10, ¬ (N6ExoticSpace.instCanonical (gstNavigationConstant 4 u)).gate r) ↔
      (∀ r < 10, ¬ (gstDigit (u * 24057640120673299065081231814259802792690247621 + 243 * (u * (u - 1) / 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 2 ∧ (gstCarry (u * 24057640120673299065081231814259802792690247621 + 243 * (u * (u - 1) / 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 0 ∨ gstCarry (u * 24057640120673299065081231814259802792690247621 + 243 * (u * (u - 1) / 2 * 24057640120673299065081231814259802792690247621 ^ 2)) r = 3))) := by
    constructor
    · intro h r hr hcell
      rw [← op114_n01b_choose_two u] at hcell
      exact h r hr ((op114_n02b_class_four_bridge u r hr).2 hcell)
    · intro h r hr hgate
      have hcell := (op114_n02b_class_four_bridge u r hr).1 hgate
      rw [op114_n01b_choose_two u] at hcell
      exact h r hr hcell
  rw [hgc]
  rcases Nat.lt_or_ge u 81 with h0 | h0
  · refine Iff.trans (op114_n02b_class_four_zero u h0) ?_
    omega
  · rcases Nat.lt_or_ge u 162 with h1 | h1
    · have hsub : u - 81 + 81 = u := Nat.sub_add_cancel h0
      have h := op114_n02b_class_four_one (u - 81) (by omega)
      rw [hsub] at h
      refine Iff.trans h ?_
      omega
    · have hsub : u - 162 + 162 = u := Nat.sub_add_cancel h1
      have h := op114_n02b_class_four_two (u - 162) (by omega)
      rw [hsub] at h
      refine Iff.trans h ?_
      omega

#print axioms op114_n02b_div_add_one
#print axioms op114_n02b_Z_eq_nav_mul
#print axioms op114_n02b_nav_eq_Z
#print axioms op114_n02b_scale_shift
#print axioms op114_n02b_T_eq
#print axioms op114_n02b_world_eq_D
#print axioms op114_n02b_mod_mul_left
#print axioms op114_n02b_mod_mul_cancel
#print axioms op114_n02b_row_law
#print axioms op114_n02b_cells_of_congr
#print axioms op114_n02b_zone_cells
#print axioms op114_n02b_zone_cell_iff
#print axioms op114_n02b_D_one
#print axioms op114_n02b_first_block_cells
#print axioms op114_n02b_first_block_gate
#print axioms op114_n02b_first_block_gate_of_residue
#print axioms op114_n02b_gate_row_zero
#print axioms op114_n02b_gate_row_one
#print axioms op114_n02b_gate_row_two
#print axioms op114_n02b_gate_row_three
#print axioms op114_n02b_gate_two_zero
#print axioms op114_n02b_families_first_block
#print axioms op114_n02b_div_mul_cancel
#print axioms op114_n02b_shift_cells
#print axioms op114_n02b_spine_cells
#print axioms op114_n02b_D_two
#print axioms op114_n02b_shift_cells_add
#print axioms op114_n02b_second_block_cells
#print axioms op114_n02b_digit_zero_add_square
#print axioms op114_n02b_row_s_plus_one
#print axioms op114_n02b_carry_s_plus_one
#print axioms op114_n02b_gate_row_s_plus_one
#print axioms op114_n02b_row_first_nonlinear
#print axioms op114_n02b_class_three_bridge
#print axioms op114_n02b_class_three
#print axioms op114_n02b_class_three_gate
#print axioms op114_n02b_class_four_bridge
#print axioms op114_n02b_class_four_zero
#print axioms op114_n02b_class_four_one
#print axioms op114_n02b_class_four_two
#print axioms op114_n02b_class_four_gate
