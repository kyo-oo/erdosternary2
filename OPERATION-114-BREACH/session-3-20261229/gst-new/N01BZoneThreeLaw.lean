-- Operation 114, seat N01B (round R1, zone consequences on the repunit chart): THE ZONE OF ORDER THREE
-- OF THE Z-CHART — THE CUBIC ROW `3j+4`.
-- Repository mathematics only (GST framework): the repunit state `Z_m` of BX1RepunitReductionLaw
-- (`Z_0 = 0`, `Z_(m+1) = 64 Z_m + 7`, `9 Z_m + 1 = 64^m`, `op114_bx1_has_two_zero_iff`), the coefficient
-- `op114_a2_choose` and the sum `op114_a2_sum` of A2BinomialLaw (step rule `op114_a2_choose_step`,
-- `op114_a2_sum_succ`), the unit `E_j = Z_(3^j) / 3^j` of B2SpineLaw (`op114_b2_E`, `op114_b2_E_one`,
-- `op114_b2_E_mod_three`, `op114_b2_rows_zero`, `op114_b2_digit_shift`), the chart sum
-- `op114_b4_T u j k E = Σ_{i=1..k} C(u,i)·3^((j+2)·i−2)·E^i` and the zone rows of B4ZoneLaw
-- (`op114_b4_zone_rows`, `op114_b4_T_two`, `op114_b4_choose_one`, `op114_b4_sum_two`), the digit laws
-- `sz2_digit_add_pow` / `sz2_digit_add_pow_lt` of SZ2QuietPassLaw, `my49_digit3_congr` of MY49QuietTilingLaw
-- (through B2/B4) and the monolith's `hasTernaryTwo_of_digit`.
-- Core tactics and core lemmas (exact, refine, obtain, induction, rw, simp only, omega, decide on closed
-- numerals).  No sorry / admit / axiom / native_decide / set_option.
-- Every theorem is preceded by a `-- LABEL:` line (NEW, or RESTATEMENT of the repository theorem it combines).
--
-- CONTENTS:
--   §1 the sum of order three `op114_a2_sum f 3 = f 1 + f 2 + f 3`, the chart sum of order three
--      `T(u,j,3,E) = u·3^j·E + C(u,2)·3^(2j+2)·E^2 + C(u,3)·3^(3j+4)·E^3`, the closed form
--      `C(u,2) = u·(u−1)/2`, and THE CUBIC ENTRY LAW `C(u,3) % 3 = (u / 3) % 3`:
--      the coefficient of the cubic term is the second trit of the unit u
--   §2 the shifted quadratic sum `W(u,j) = u·E_j + C(u,2)·E_j^2·3^(j+2)` (`T(u,j,2,E_j) = 3^j·W(u,j)`):
--      the zone rows of order two read `digit3 (Z_(u·3^j)) (j+q) = digit3 (W(u,j)) q` for `q < 2j+4`;
--      its trits below `j+2` are those of `u·E_j`, its trit `j+2` is B4's first nonlinear row
--   §3 THE CUBIC ROW: `digit3 (Z_(u·3^j)) (3j+4) = (digit3 (T(u,j,2,E_j)) (3j+4) + C(u,3)) % 3`,
--      `= (digit3 (W(u,j)) (2j+4) + u/3) % 3`
--   §4 the carry law for the digit of a sum (`digit3 (x + c·3^s) p` for `s ≤ p`) and the explicit
--      cubic row with its carry; the carry-free form under the no-carry hypothesis
--   §5 THE DEATH-ROW THEOREM AT `3j+4` and its target instance `hasTernaryTwo (4^(3·(u·3^j)))`
--   §6 the kernel instance of chart 1 (unit 88, `E_1 = 9709`): the first digit 2 of `Z_264` is at row 7
--
-- DUPLICATE CHECK (dupcheck.sh "3 \* j \+ 4|T_three|sum_three|choose u 3|op114_a2_choose u 2 =|choose_two\b|
--   u \* \(u - 1\)|zone_rows|death_row|op114_b4_T u j 3|choose_three" over the branch head c37347bf, and the
--   digests of branch-map): no declaration of the branch contains `3 * j + 4`, `T_three`, `sum_three`,
--   `op114_a2_choose u 3`, `op114_a2_choose u 2 = …`, a closed form of the coefficient or `choose_three`.
--   Nearest existing statements:
--     B4 `op114_b4_zone_rows (u j k r) (h : r < (k + 1) * (j + 2) - 2)` — the zone rows at every order k
--       (the rows BELOW the entry row of order k+1; the row `3j+4` itself is outside its zone at k = 2);
--     B4 `op114_b4_row_two_j_two` — the first nonlinear row `2j+2` (quadratic entry);
--     B4 `op114_b4_death_row_two_j_two` — the death row at `2j+2`;
--     B4 `op114_b4_choose_two_mod_three` — `C(u,2) % 3 = 0` for `u ≡ 0,1 (mod 3)`;
--     B2 `op114_b2_death_row` — the death row inside the spine (`D < j+2`);
--     A2 `op114_a2_choose_step` — the step rule of the coefficient (no closed form, no residue law at order 3).
--   Why each theorem is new: the order-three sum, the cubic entry law (`C(u,3) % 3 = (u/3) % 3`, a
--   residue law at order three, different from B4's order-two law), the row `3j+4` in its three forms,
--   the carry law (a digit-of-sum law for a summand that is a multiple of `3^s` but not of `3^p`; SZ2's
--   `sz2_digit_add_pow` is the case `s = p`, `sz2_digit_add_pow_lt` the rows below `s`), the explicit
--   cubic row with its carry, the death row at `3j+4` and its instance are statements that are not on the
--   branch (the branch's chart laws stop at the row `2j+2`).  `op114_n01b_zone_rows_two` is the k = 2
--   instance of B4's zone rows in shifted form; it is the bridge to the rows `2j+3 .. 3j+3` that no
--   branch theorem reads.
--
-- CALCULATION FIRST (scripts/swarm/calc/N01BZoneThreeLaw.py, python3 -I, all u < 40, j < 7; family
--   u = 7 for j ≤ 13; search u < 244, j < 7): every statement of this file is verified there.  Facts:
--   * `T(u,j,3,E_j) = u·3^j·E_j + C(u,2)·3^(2j+2)·E_j^2 + C(u,3)·3^(3j+4)·E_j^3` (all pairs).
--   * `digit3 (Z_(u·3^j)) (3j+4) = (digit3 (T(u,j,2,E_j)) (3j+4) + C(u,3)) % 3` (all pairs); the zone
--     rows of order two hold for `r < 3j+4`, those of order three for `r < 4j+6`.
--   * `C(u,3) % 3 = (u/3) % 3` for u < 2000 (and `C(u,2) % 3 = 0` for `u ≡ 0,1 (mod 3)`, B4).
--   * `T(u,j,2,E_j) = 3^j·(u·E_j + C(u,2)·E_j^2·3^(j+2))`, `digit3 (T(u,j,2,E_j)) (j+q) = digit3 (W) q`.
--   * REFUTED, corrected in §4: the carry-free reading
--     `digit3 (T(u,j,2,E_j)) (3j+4) = (digit3 (u·E_j) (2j+4) + (C(u,2)·E_j^2)/3^(j+2)) % 3`
--     fails for 127 of the 280 pairs (first: (2,1), (2,4), (2,6), (3,1), (3,4), (4,0)); it holds for
--     153 pairs, exactly those with `u·E_j % 3^(2j+4) + (C(u,2)·E_j^2 % 3^(j+2))·3^(j+2) < 3^(2j+4)`;
--     the sum `u·E_j + C(u,2)·E_j^2·3^(j+2)` carries into row `2j+4` from the rows below otherwise.
--     Correct statement: add the carry `(u·E_j % 3^(2j+4) + (C(u,2)·E_j^2 % 3^(j+2))·3^(j+2)) / 3^(2j+4)`
--     (0 or 1); under the no-carry hypothesis the carry-free form follows.
--   * REFUTED, corrected in §5: a death-row theorem with hypotheses on the trits `0..j+1` of `u·E_j`,
--     the row `2j+2` and the row `3j+4` alone is false: for (u, j) = (7, 11) the trits `0..11` of
--     `7·E_11` are `110101000000` (no 2), row 24 of `Z_(7·3^11)` is 0 and the cubic row 37 carries a 2,
--     but the first digit 2 of `Z_(7·3^11)` is at row 25 (trit 14 of W).  The rows `2j+3 .. 3j+3`
--     (trits `j+3 .. 2j+3` of W) are a hypothesis of the corrected theorem.
--   * First rows with digit 2 of `Z_(u·3^j)`, u < 40, j < 7 (columns j = 0..6; `3j+4` = 4 7 10 13 16 19 22,
--     `2j+2` = 2 4 6 8 10 12 14):
--       u = 1: 1 2 3 4 5 6 7      u = 2: 0 1 2 3 4 5 6      u = 3: 2 3 4 5 6 7 8
--       u = 4: 8 9 5 6 7 8 9      u = 7: 2 8 6 – 10 12 14   u = 12: 9 5 6 7 8 9 10
--       u = 13: 3 3 4 5 6 7 8     u = 16: 3 4 12 7 8 9 10   u = 22: 2 5 6 8 12 11 12
--       u = 25: 4 3 4 5 6 7 8     u = 27: 4 5 6 7 8 9 10    u = 31: 11 4 7 7 8 9 10
--       (– : no digit 2 below row 18).  Pairs with the first digit 2 exactly at `3j+4`, u < 40: (25, 0),
--       (27, 0); u < 244: 16 pairs at j = 0, 11 at j = 1 (the smallest unit 88), (63, 2), (139, 2), (139, 4).
--   * Family u = 7, j = 0..13: first digit 2 at rows 2, 8, 6, –, 10, 12, 14, 16, 18, 20, 25, 25, 29, 27:
--     the row `2j+2` for j ∈ {0, 2, 4, 5, 6, 7, 8, 9}, never `3j+4` (j = 10, 11: row 25).
--   * Instance of §6 (chart 1, unit 88): trits 0..3 of `88·9709` are 1, 1, 0, 0; `C(88,2) = 3828`,
--     `C(88,3) = 109736 ≡ 2 (mod 3)`; trits 0..7 of `W(88,1) = 9742821223828` are 1, 1, 0, 0, 1, 0, 0, 1;
--     trits 0..9 of `Z_264` are 0, 1, 1, 0, 0, 1, 0, 2, 0, 1 (first digit 2 at row 7 = 3·1+4).
-- NOT IN THIS FILE: the trits of `E_j` above `j+1` (the socket), hence unconditional instances at the
-- cubic row for charts j ≥ 2 (the hypotheses of §5 are unproved inputs there); the zone of order four.
-- THE TARGET (every `4^K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE.
import ErdosTernary2
import MY49QuietTilingLaw
import BX1RepunitReductionLaw
import A2BinomialLaw
import B2SpineLaw
import SZ2QuietPassLaw
import B4ZoneLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 1. The sum of order three and the cubic coefficient -/

/-- The repository's sum of three terms. -/
-- LABEL: NEW (op114_a2_sum_succ + op114_b4_sum_two)
theorem op114_n01b_sum_three (f : Nat → Nat) : op114_a2_sum f 3 = f 1 + f 2 + f 3 := by
  have h := op114_a2_sum_succ f 2
  rw [show (2 : Nat) + 1 = 3 from rfl, op114_b4_sum_two] at h
  exact h

/-- THE CHART SUM OF ORDER THREE:
`T(u, j, 3, E) = u·3^j·E + C(u,2)·3^(2j+2)·E^2 + C(u,3)·3^(3j+4)·E^3` — the cubic term enters at row `3j+4`.
LABEL: NEW (op114_n01b_sum_three + op114_b4_choose_one). -/
-- LABEL: NEW (op114_n01b_sum_three + op114_b4_choose_one)
theorem op114_n01b_T_three (u j E : Nat) :
    op114_b4_T u j 3 E = u * 3 ^ j * E + op114_a2_choose u 2 * 3 ^ (2 * j + 2) * E ^ 2
      + op114_a2_choose u 3 * 3 ^ (3 * j + 4) * E ^ 3 := by
  unfold op114_b4_T
  rw [op114_n01b_sum_three]
  unfold op114_b4_term
  rw [op114_b4_choose_one]
  have e1 : (j + 2) * 1 - 2 = j := by omega
  have e2 : (j + 2) * 2 - 2 = 2 * j + 2 := by omega
  have e3 : (j + 2) * 3 - 2 = 3 * j + 4 := by omega
  have p1 : E ^ 1 = E := Nat.pow_one E
  rw [e1, e2, e3, p1]

/-- The step of the quadratic coefficient: `C(u+1, 2) = C(u,2) + u`. -/
-- LABEL: NEW (op114_a2_choose_step + op114_b4_choose_one)
theorem op114_n01b_choose_two_succ (u : Nat) : op114_a2_choose (u + 1) 2 = op114_a2_choose u 2 + u := by
  have h := op114_a2_choose_step u 1
  rw [show (1 : Nat) + 1 = 2 from rfl, op114_b4_choose_one] at h
  omega

/-- The quadratic coefficient without division: `2·C(u,2) = u·(u−1)`. -/
-- LABEL: NEW (op114_n01b_choose_two_succ)
theorem op114_n01b_choose_two_two_mul (u : Nat) : 2 * op114_a2_choose u 2 = u * (u - 1) := by
  induction u with
  | zero => decide
  | succ u ih =>
      rw [op114_n01b_choose_two_succ, Nat.mul_add, ih, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
      have hm : u * (u - 1) + u = u * u := by
        by_cases h0 : 1 ≤ u
        · have h1 : u - 1 + 1 = u := Nat.sub_add_cancel h0
          have h2 : u * ((u - 1) + 1) = u * (u - 1) + u * 1 := Nat.mul_add u (u - 1) 1
          rw [h1, Nat.mul_one] at h2
          exact h2.symm
        · have h0' : u = 0 := by omega
          rw [h0']
      omega

/-- THE CLOSED FORM OF THE QUADRATIC COEFFICIENT: `C(u,2) = u·(u−1) / 2`. -/
-- LABEL: NEW (op114_n01b_choose_two_two_mul)
theorem op114_n01b_choose_two (u : Nat) : op114_a2_choose u 2 = u * (u - 1) / 2 := by
  have h2 : u * (u - 1) = op114_a2_choose u 2 * 2 := by
    rw [← op114_n01b_choose_two_two_mul u]
    exact Nat.mul_comm 2 _
  exact (Nat.div_eq_of_eq_mul_left (by decide : 0 < 2) h2).symm

/-- The step of the cubic coefficient: `C(u+1, 3) = C(u,2) + C(u,3)`. -/
-- LABEL: NEW (op114_a2_choose_step)
theorem op114_n01b_choose_three_succ (u : Nat) :
    op114_a2_choose (u + 1) 3 = op114_a2_choose u 2 + op114_a2_choose u 3 :=
  op114_a2_choose_step u 2

/-- The step of the cubic coefficient by three: `C(u+3, 3) = C(u,3) + 3·C(u,2) + 3·u + 1`. -/
-- LABEL: NEW (op114_a2_choose_step + op114_n01b_choose_two_succ)
theorem op114_n01b_choose_three_step (u : Nat) :
    op114_a2_choose (u + 3) 3 = op114_a2_choose u 3 + 3 * op114_a2_choose u 2 + 3 * u + 1 := by
  have h3 := op114_a2_choose_step (u + 2) 2
  have h2 := op114_a2_choose_step (u + 1) 2
  have h1 := op114_a2_choose_step u 2
  rw [show (2 : Nat) + 1 = 3 from rfl, show u + 2 + 1 = u + 3 by omega] at h3
  rw [show (2 : Nat) + 1 = 3 from rfl, show u + 1 + 1 = u + 2 by omega] at h2
  rw [show (2 : Nat) + 1 = 3 from rfl] at h1
  have c22 := op114_n01b_choose_two_succ (u + 1)
  rw [show u + 1 + 1 = u + 2 by omega] at c22
  rw [h3, h2, h1, c22, op114_n01b_choose_two_succ u]
  omega

/-- THE CUBIC ENTRY LAW: `C(u,3) % 3 = (u / 3) % 3` — the coefficient of the cubic term is the second trit
of the unit `u` (the order-two law of B4 reads `C(u,2) % 3 = 0` for `u ≡ 0, 1 (mod 3)`).
LABEL: NEW (op114_n01b_choose_three_step). -/
-- LABEL: NEW (op114_n01b_choose_three_step)
theorem op114_n01b_choose_three_mod_three : ∀ u : Nat, op114_a2_choose u 3 % 3 = u / 3 % 3 := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      by_cases hu : 3 ≤ u
      · have hu' : u - 3 + 3 = u := by omega
        have hd := Nat.add_div_right (u - 3) (by decide : 0 < (3 : Nat))
        rw [hu'] at hd
        have hstep := op114_n01b_choose_three_step (u - 3)
        rw [hu'] at hstep
        have hprev := ih (u - 3) (by omega)
        rw [hstep, hd]
        have hm : (op114_a2_choose (u - 3) 3 + 3 * op114_a2_choose (u - 3) 2 + 3 * (u - 3) + 1) % 3 =
            (op114_a2_choose (u - 3) 3 % 3 + 1) % 3 := by omega
        rw [hm, hprev]
        omega
      · have hu3 : u = 0 ∨ u = 1 ∨ u = 2 := by omega
        rcases hu3 with h0 | h1 | h2
        · rw [h0]
          decide
        · rw [h1]
          decide
        · rw [h2]
          decide

/-! ## 2. The shifted quadratic sum and the zone rows of order two -/

/-- THE SHIFTED QUADRATIC SUM of the chart j: `W(u, j) = u·E_j + C(u,2)·E_j^2·3^(j+2)`, so that
`T(u, j, 2, E_j) = 3^j · W(u, j)`; the rows `j + q` of `Z_(u·3^j)` below `3j+4` are the trits `q` of `W(u, j)`. -/
-- LABEL: NEW (definitional)
def op114_n01b_W (u j : Nat) : Nat :=
  u * op114_b2_E j + op114_a2_choose u 2 * op114_b2_E j ^ 2 * 3 ^ (j + 2)

/-- The chart sum of order two in shifted form: `T(u, j, 2, E_j) = 3^j · W(u, j)`. -/
-- LABEL: NEW (op114_b4_T_two)
theorem op114_n01b_T_two_shift (u j : Nat) :
    op114_b4_T u j 2 (op114_b2_E j) = 3 ^ j * op114_n01b_W u j := by
  rw [op114_b4_T_two]
  unfold op114_n01b_W
  rw [Nat.mul_add]
  have hp : 3 ^ j * (op114_a2_choose u 2 * op114_b2_E j ^ 2 * 3 ^ (j + 2)) =
      op114_a2_choose u 2 * 3 ^ (2 * j + 2) * op114_b2_E j ^ 2 := by
    have h : 3 ^ j * 3 ^ (j + 2) = 3 ^ (2 * j + 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    calc 3 ^ j * (op114_a2_choose u 2 * op114_b2_E j ^ 2 * 3 ^ (j + 2))
        = (3 ^ j * 3 ^ (j + 2)) * (op114_a2_choose u 2 * op114_b2_E j ^ 2) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 3 ^ (2 * j + 2) * (op114_a2_choose u 2 * op114_b2_E j ^ 2) := by rw [h]
      _ = op114_a2_choose u 2 * 3 ^ (2 * j + 2) * op114_b2_E j ^ 2 := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hp]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- The rows of the chart sum of order two are the rows of the shifted sum: `digit3 (T(u,j,2,E_j)) (j+q) = digit3 (W(u,j)) q`. -/
-- LABEL: NEW (op114_n01b_T_two_shift + op114_b2_digit_shift)
theorem op114_n01b_T_two_rows (u j q : Nat) :
    digit3 (op114_b4_T u j 2 (op114_b2_E j)) (j + q) = digit3 (op114_n01b_W u j) q := by
  rw [op114_n01b_T_two_shift]
  exact op114_b2_digit_shift j q (op114_n01b_W u j)

/-- THE ZONE ROWS OF ORDER TWO IN SHIFTED FORM (RESTATEMENT of `op114_b4_zone_rows` at `k = 2`, the bridge
to the rows `2j+3 .. 3j+3`): for `q < 2j+4`, row `j+q` of `Z_(u·3^j)` is trit `q` of `W(u, j)`. -/
-- LABEL: RESTATEMENT of op114_b4_zone_rows (k = 2) through op114_n01b_T_two_rows (bridge for §5)
theorem op114_n01b_zone_rows_two (u j q : Nat) (h : q < 2 * j + 4) :
    digit3 (op114_bx1_Z (u * 3 ^ j)) (j + q) = digit3 (op114_n01b_W u j) q := by
  rw [op114_b4_zone_rows u j 2 (j + q) (by omega), op114_n01b_T_two_rows]

/-- Below its entry row `j+2`, the shifted sum reads the unit: `digit3 (W(u,j)) q = digit3 (u·E_j) q`. -/
-- LABEL: NEW (op114_n01b_W + sz2_digit_add_pow_lt)
theorem op114_n01b_W_digits_low (u j q : Nat) (h : q < j + 2) :
    digit3 (op114_n01b_W u j) q = digit3 (u * op114_b2_E j) q := by
  unfold op114_n01b_W
  exact sz2_digit_add_pow_lt _ _ _ _ h

/-- The entry row `j+2` of the shifted sum is the first nonlinear row of B4:
`digit3 (W(u,j)) (j+2) = (digit3 (u·E_j) (j+2) + C(u,2)) % 3`. -/
-- LABEL: NEW (op114_n01b_W + sz2_digit_add_pow + op114_b2_E_mod_three)
theorem op114_n01b_W_digit_entry (u j : Nat) :
    digit3 (op114_n01b_W u j) (j + 2) = (digit3 (u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 := by
  unfold op114_n01b_W
  rw [sz2_digit_add_pow]
  have hE : op114_b2_E j % 3 = 1 := op114_b2_E_mod_three j
  have hE2 : op114_b2_E j ^ 2 % 3 = 1 := by rw [Nat.pow_two, Nat.mul_mod, hE]
  rw [Nat.add_mod, Nat.mul_mod, hE2, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]

/-! ## 3. The cubic row `3j+4` -/

/-- THE CUBIC ROW OF THE CHART j: row `3j+4` of `Z_(u·3^j)` is
`(row 3j+4 of the chart sum of order two) + C(u,3)` modulo 3 — the cubic term `C(u,3)·3^(3j+4)·E_j^3`
enters exactly at this row.
LABEL: NEW (op114_b4_zone_rows at k = 3 + op114_n01b_T_three + sz2_digit_add_pow). -/
-- LABEL: NEW (op114_b4_zone_rows at k = 3 + op114_n01b_T_three + sz2_digit_add_pow)
theorem op114_n01b_row_three_j_four (u j : Nat) :
    digit3 (op114_bx1_Z (u * 3 ^ j)) (3 * j + 4) =
      (digit3 (op114_b4_T u j 2 (op114_b2_E j)) (3 * j + 4) + op114_a2_choose u 3) % 3 := by
  have hrow : digit3 (op114_bx1_Z (u * 3 ^ j)) (3 * j + 4) =
      digit3 (op114_b4_T u j 3 (op114_b2_E j)) (3 * j + 4) :=
    op114_b4_zone_rows u j 3 (3 * j + 4) (by omega)
  rw [hrow, op114_n01b_T_three]
  have hB : u * 3 ^ j * op114_b2_E j + op114_a2_choose u 2 * 3 ^ (2 * j + 2) * op114_b2_E j ^ 2
        + op114_a2_choose u 3 * 3 ^ (3 * j + 4) * op114_b2_E j ^ 3 =
      op114_b4_T u j 2 (op114_b2_E j) + op114_a2_choose u 3 * op114_b2_E j ^ 3 * 3 ^ (3 * j + 4) := by
    rw [op114_b4_T_two]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.add_assoc, Nat.add_comm]
  rw [hB, sz2_digit_add_pow]
  have hE : op114_b2_E j % 3 = 1 := op114_b2_E_mod_three j
  have hE2 : op114_b2_E j ^ 2 % 3 = 1 := by rw [Nat.pow_two, Nat.mul_mod, hE]
  have hE3 : op114_b2_E j ^ 3 % 3 = 1 := by
    have hp3 : op114_b2_E j ^ 3 = op114_b2_E j ^ 2 * op114_b2_E j := Nat.pow_succ (op114_b2_E j) 2
    rw [hp3, Nat.mul_mod, hE2, hE]
  rw [Nat.add_mod, Nat.mul_mod, hE3, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]

/-- The cubic row with the cubic entry law: row `3j+4` of `Z_(u·3^j)` is
`(row 3j+4 of the chart sum of order two) + u/3` modulo 3. -/
-- LABEL: NEW (op114_n01b_row_three_j_four + op114_n01b_choose_three_mod_three)
theorem op114_n01b_row_three_j_four_trit (u j : Nat) :
    digit3 (op114_bx1_Z (u * 3 ^ j)) (3 * j + 4) =
      (digit3 (op114_b4_T u j 2 (op114_b2_E j)) (3 * j + 4) + u / 3) % 3 := by
  rw [op114_n01b_row_three_j_four, Nat.add_mod, op114_n01b_choose_three_mod_three, ← Nat.add_mod]

/-- The cubic row in shifted form: row `3j+4` of `Z_(u·3^j)` is `(trit 2j+4 of W(u,j)) + u/3` modulo 3. -/
-- LABEL: NEW (op114_n01b_row_three_j_four_trit + op114_n01b_T_two_rows)
theorem op114_n01b_row_three_j_four_W (u j : Nat) :
    digit3 (op114_bx1_Z (u * 3 ^ j)) (3 * j + 4) =
      (digit3 (op114_n01b_W u j) (2 * j + 4) + u / 3) % 3 := by
  have hT : digit3 (op114_b4_T u j 2 (op114_b2_E j)) (3 * j + 4) = digit3 (op114_n01b_W u j) (2 * j + 4) := by
    have h := op114_n01b_T_two_rows u j (2 * j + 4)
    rw [show j + (2 * j + 4) = 3 * j + 4 by omega] at h
    exact h
  rw [op114_n01b_row_three_j_four_trit, hT]

/-! ## 4. The carry law and the explicit cubic row -/

/-- THE CARRY LAW for the digit of a sum whose second summand is a multiple of `3^s` but not of `3^p`
(`s ≤ p`): `digit3 (x + c·3^s) p = (digit3 x p + digit3 c (p−s) + κ) % 3`, where
`κ = (x % 3^p + (c % 3^(p−s))·3^s) / 3^p` is the carry into row `p` from the rows below.
(The two known cases: `s = p` gives the carry 0 and `digit3 c 0 = c % 3`, the law `sz2_digit_add_pow`
of SZ2; rows `p < s` are `sz2_digit_add_pow_lt`.)
LABEL: NEW (core division lemmas). -/
-- LABEL: NEW (core division lemmas)
theorem op114_n01b_digit_add_pow_carry (x c s p : Nat) (h : s ≤ p) :
    digit3 (x + c * 3 ^ s) p =
      (digit3 x p + digit3 c (p - s) + (x % 3 ^ p + c % 3 ^ (p - s) * 3 ^ s) / 3 ^ p) % 3 := by
  have hp : 0 < 3 ^ p := Nat.pow_pos (by decide)
  have hsplit : 3 ^ p = 3 ^ (p - s) * 3 ^ s := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hc : 3 ^ (p - s) * (c / 3 ^ (p - s)) + c % 3 ^ (p - s) = c := Nat.div_add_mod c _
  have hx : x % 3 ^ p + 3 ^ p * (x / 3 ^ p) = x := Nat.mod_add_div x _
  have hcs : c * 3 ^ s = 3 ^ p * (c / 3 ^ (p - s)) + c % 3 ^ (p - s) * 3 ^ s := by
    calc c * 3 ^ s = (3 ^ (p - s) * (c / 3 ^ (p - s)) + c % 3 ^ (p - s)) * 3 ^ s := by rw [hc]
      _ = 3 ^ (p - s) * (c / 3 ^ (p - s)) * 3 ^ s + c % 3 ^ (p - s) * 3 ^ s := Nat.add_mul _ _ _
      _ = (3 ^ (p - s) * 3 ^ s) * (c / 3 ^ (p - s)) + c % 3 ^ (p - s) * 3 ^ s := by
          simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ = 3 ^ p * (c / 3 ^ (p - s)) + c % 3 ^ (p - s) * 3 ^ s := by rw [← hsplit]
  have h1 : x + c * 3 ^ s = (x + c % 3 ^ (p - s) * 3 ^ s) + 3 ^ p * (c / 3 ^ (p - s)) := by
    rw [hcs]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have h2' : x + c % 3 ^ (p - s) * 3 ^ s =
      (x % 3 ^ p + 3 ^ p * (x / 3 ^ p)) + c % 3 ^ (p - s) * 3 ^ s := by rw [hx]
  have h2 : x + c % 3 ^ (p - s) * 3 ^ s =
      (x % 3 ^ p + c % 3 ^ (p - s) * 3 ^ s) + 3 ^ p * (x / 3 ^ p) := by
    rw [h2']
    simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  have h3 : (x + c % 3 ^ (p - s) * 3 ^ s) / 3 ^ p =
      (x % 3 ^ p + c % 3 ^ (p - s) * 3 ^ s) / 3 ^ p + x / 3 ^ p := by
    rw [h2, Nat.add_mul_div_left _ _ hp]
  have h4 : (x + c * 3 ^ s) / 3 ^ p = (x + c % 3 ^ (p - s) * 3 ^ s) / 3 ^ p + c / 3 ^ (p - s) := by
    rw [h1, Nat.add_mul_div_left _ _ hp]
  unfold digit3
  rw [h4, h3]
  omega

/-- The carry-free reading of a sum: if the rows below `p` of `x` and of `c·3^s` do not fill row `p`,
`digit3 (x + c·3^s) p = (digit3 x p + digit3 c (p−s)) % 3`. -/
-- LABEL: NEW (op114_n01b_digit_add_pow_carry)
theorem op114_n01b_digit_add_pow_of_no_carry (x c s p : Nat) (h : s ≤ p)
    (hnc : x % 3 ^ p + c % 3 ^ (p - s) * 3 ^ s < 3 ^ p) :
    digit3 (x + c * 3 ^ s) p = (digit3 x p + digit3 c (p - s)) % 3 := by
  rw [op114_n01b_digit_add_pow_carry x c s p h, Nat.div_eq_of_lt hnc, Nat.add_zero]

/-- THE EXPLICIT CUBIC ROW WITH ITS CARRY: row `3j+4` of `Z_(u·3^j)` is
`(trit 2j+4 of u·E_j) + ((C(u,2)·E_j^2) / 3^(j+2)) + u/3 + κ` modulo 3, with the carry
`κ = (u·E_j % 3^(2j+4) + (C(u,2)·E_j^2 % 3^(j+2))·3^(j+2)) / 3^(2j+4)`.
LABEL: NEW (op114_n01b_row_three_j_four_W + op114_n01b_digit_add_pow_carry). -/
-- LABEL: NEW (op114_n01b_row_three_j_four_W + op114_n01b_digit_add_pow_carry)
theorem op114_n01b_row_three_j_four_explicit (u j : Nat) :
    digit3 (op114_bx1_Z (u * 3 ^ j)) (3 * j + 4) =
      (digit3 (u * op114_b2_E j) (2 * j + 4)
        + (op114_a2_choose u 2 * op114_b2_E j ^ 2) / 3 ^ (j + 2) + u / 3
        + (u * op114_b2_E j % 3 ^ (2 * j + 4)
            + (op114_a2_choose u 2 * op114_b2_E j ^ 2 % 3 ^ (j + 2)) * 3 ^ (j + 2)) / 3 ^ (2 * j + 4)) % 3 := by
  rw [op114_n01b_row_three_j_four_W]
  unfold op114_n01b_W
  have hc := op114_n01b_digit_add_pow_carry (u * op114_b2_E j)
    (op114_a2_choose u 2 * op114_b2_E j ^ 2) (j + 2) (2 * j + 4) (by omega)
  have hsub : 2 * j + 4 - (j + 2) = j + 2 := by omega
  rw [hsub] at hc
  rw [hc]
  unfold digit3
  omega

/-- THE CARRY-FREE CUBIC ROW: if `u·E_j` and the quadratic term do not fill row `2j+4` of the shifted sum,
row `3j+4` of `Z_(u·3^j)` is `(trit 2j+4 of u·E_j) + (C(u,2)·E_j^2) / 3^(j+2) + u/3` modulo 3
(the calculation: 153 of the 280 pairs u < 40, j < 7 satisfy the hypothesis).
LABEL: NEW (op114_n01b_row_three_j_four_W + op114_n01b_digit_add_pow_of_no_carry). -/
-- LABEL: NEW (op114_n01b_row_three_j_four_W + op114_n01b_digit_add_pow_of_no_carry)
theorem op114_n01b_row_three_j_four_no_carry (u j : Nat)
    (hnc : u * op114_b2_E j % 3 ^ (2 * j + 4)
      + (op114_a2_choose u 2 * op114_b2_E j ^ 2 % 3 ^ (j + 2)) * 3 ^ (j + 2) < 3 ^ (2 * j + 4)) :
    digit3 (op114_bx1_Z (u * 3 ^ j)) (3 * j + 4) =
      (digit3 (u * op114_b2_E j) (2 * j + 4) + (op114_a2_choose u 2 * op114_b2_E j ^ 2) / 3 ^ (j + 2)
        + u / 3) % 3 := by
  rw [op114_n01b_row_three_j_four_W]
  unfold op114_n01b_W
  have hsub : 2 * j + 4 - (j + 2) = j + 2 := by omega
  have hnc' : u * op114_b2_E j % 3 ^ (2 * j + 4)
      + (op114_a2_choose u 2 * op114_b2_E j ^ 2 % 3 ^ (2 * j + 4 - (j + 2))) * 3 ^ (j + 2) < 3 ^ (2 * j + 4) := by
    rw [hsub]
    exact hnc
  have hc := op114_n01b_digit_add_pow_of_no_carry (u * op114_b2_E j)
    (op114_a2_choose u 2 * op114_b2_E j ^ 2) (j + 2) (2 * j + 4) (by omega) hnc'
  rw [hsub] at hc
  rw [hc]
  unfold digit3
  omega

/-! ## 5. The death row at `3j+4` -/

/-- THE DEATH-ROW THEOREM AT THE CUBIC ROW (shifted form): if the trits `0 .. 2j+3` of the shifted sum
`W(u, j)` are not 2 and `(trit 2j+4 of W(u,j)) + C(u,3)` is 2 modulo 3, then `Z_(u·3^j)` has no digit 2
below row `3j+4` and has digit 2 AT row `3j+4`.
LABEL: NEW (op114_n01b_zone_rows_two + op114_n01b_row_three_j_four_W). -/
-- LABEL: NEW (op114_n01b_zone_rows_two + op114_n01b_row_three_j_four_W)
theorem op114_n01b_death_row_three_j_four_of_W (u j : Nat)
    (hq : ∀ q < 2 * j + 4, digit3 (op114_n01b_W u j) q ≠ 2)
    (h2 : (digit3 (op114_n01b_W u j) (2 * j + 4) + op114_a2_choose u 3) % 3 = 2) :
    (∀ r < 3 * j + 4, digit3 (op114_bx1_Z (u * 3 ^ j)) r ≠ 2) ∧
      digit3 (op114_bx1_Z (u * 3 ^ j)) (3 * j + 4) = 2 := by
  refine ⟨fun r hr => ?_, ?_⟩
  · rcases Nat.lt_or_ge r j with hj | hj
    · rw [op114_b2_rows_zero u j r hj]
      exact fun h => (by decide : (0 : Nat) ≠ 2) h
    · obtain ⟨q, rfl⟩ : ∃ q, r = j + q := ⟨r - j, by omega⟩
      rw [op114_n01b_zone_rows_two u j q (by omega)]
      exact hq q (by omega)
  · rw [op114_n01b_row_three_j_four_W]
    have hc := op114_n01b_choose_three_mod_three u
    omega

/-- THE DEATH-ROW THEOREM AT THE CUBIC ROW (chart form): if the trits `0 .. j+1` of `u·E_j` are not 2,
the first nonlinear row `2j+2` is not 2 (B4's reading), the trits `j+3 .. 2j+3` of the shifted sum
`W(u, j)` are not 2 (the rows `2j+3 .. 3j+3` of the chart) and `(trit 2j+4 of W(u,j)) + C(u,3)` is 2
modulo 3, then `Z_(u·3^j)` has no digit 2 below row `3j+4` and has digit 2 AT row `3j+4`.
LABEL: NEW (op114_n01b_death_row_three_j_four_of_W + op114_n01b_W_digits_low + op114_n01b_W_digit_entry). -/
-- LABEL: NEW (op114_n01b_death_row_three_j_four_of_W + op114_n01b_W_digits_low + op114_n01b_W_digit_entry)
theorem op114_n01b_death_row_three_j_four (u j : Nat)
    (h1 : ∀ q < j + 2, digit3 (u * op114_b2_E j) q ≠ 2)
    (h2 : (digit3 (u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 ≠ 2)
    (h3 : ∀ q, j + 3 ≤ q → q < 2 * j + 4 → digit3 (op114_n01b_W u j) q ≠ 2)
    (h4 : (digit3 (op114_n01b_W u j) (2 * j + 4) + op114_a2_choose u 3) % 3 = 2) :
    (∀ r < 3 * j + 4, digit3 (op114_bx1_Z (u * 3 ^ j)) r ≠ 2) ∧
      digit3 (op114_bx1_Z (u * 3 ^ j)) (3 * j + 4) = 2 := by
  refine op114_n01b_death_row_three_j_four_of_W u j ?_ h4
  intro q hq
  rcases Nat.lt_or_ge q (j + 2) with hq' | hq'
  · rw [op114_n01b_W_digits_low u j q hq']
    exact h1 q hq'
  · by_cases hqe : q = j + 2
    · rw [hqe, op114_n01b_W_digit_entry]
      exact h2
    · exact h3 q (by omega) (by omega)

/-- The death row at `3j+4` gives a digit 2, hence `hasTernaryTwo`. -/
-- LABEL: NEW (op114_n01b_death_row_three_j_four + monolith `hasTernaryTwo_of_digit`)
theorem op114_n01b_has_two_of_row_three_j_four (u j : Nat)
    (h1 : ∀ q < j + 2, digit3 (u * op114_b2_E j) q ≠ 2)
    (h2 : (digit3 (u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 ≠ 2)
    (h3 : ∀ q, j + 3 ≤ q → q < 2 * j + 4 → digit3 (op114_n01b_W u j) q ≠ 2)
    (h4 : (digit3 (op114_n01b_W u j) (2 * j + 4) + op114_a2_choose u 3) % 3 = 2) :
    hasTernaryTwo (op114_bx1_Z (u * 3 ^ j)) = true :=
  hasTernaryTwo_of_digit _ (3 * j + 4) (op114_n01b_death_row_three_j_four u j h1 h2 h3 h4).2

/-- THE TARGET INSTANCE AT THE CUBIC ROW: `4 ^ (3 · (u · 3^j))` has a ternary digit 2 whenever the unit
`u` dies at row `3j+4` of its chart.
LABEL: NEW (op114_n01b_has_two_of_row_three_j_four + BX1 `op114_bx1_has_two_zero_iff`). -/
-- LABEL: NEW (op114_n01b_has_two_of_row_three_j_four + BX1 op114_bx1_has_two_zero_iff)
theorem op114_n01b_target_of_row_three_j_four (u j : Nat)
    (h1 : ∀ q < j + 2, digit3 (u * op114_b2_E j) q ≠ 2)
    (h2 : (digit3 (u * op114_b2_E j) (j + 2) + op114_a2_choose u 2) % 3 ≠ 2)
    (h3 : ∀ q, j + 3 ≤ q → q < 2 * j + 4 → digit3 (op114_n01b_W u j) q ≠ 2)
    (h4 : (digit3 (op114_n01b_W u j) (2 * j + 4) + op114_a2_choose u 3) % 3 = 2) :
    hasTernaryTwo (4 ^ (3 * (u * 3 ^ j))) = true :=
  (op114_bx1_has_two_zero_iff (u * 3 ^ j)).2 (op114_n01b_has_two_of_row_three_j_four u j h1 h2 h3 h4)

/-! ## 6. The kernel instance of chart 1 -/

/-- KERNEL INSTANCE (chart 1, unit `E_1 = 9709`): the unit 88 dies at the cubic row `3·1+4 = 7` of its
chart — `Z_264` has no digit 2 below row 7 and has digit 2 AT row 7 (the smallest unit of chart 1 with
this death row; the hypotheses are kernel numerals).
LABEL: NEW (op114_n01b_death_row_three_j_four + `op114_b2_E_one` + decide on closed numerals). -/
-- LABEL: NEW (op114_n01b_death_row_three_j_four + op114_b2_E_one + decide on closed numerals)
theorem op114_n01b_death_row_eightyeight_one :
    (∀ r < 7, digit3 (op114_bx1_Z 264) r ≠ 2) ∧ digit3 (op114_bx1_Z 264) 7 = 2 := by
  have h1 : ∀ q < 1 + 2, digit3 (88 * op114_b2_E 1) q ≠ 2 := by
    rw [op114_b2_E_one]
    decide
  have h2 : (digit3 (88 * op114_b2_E 1) (1 + 2) + op114_a2_choose 88 2) % 3 ≠ 2 := by
    rw [op114_b2_E_one]
    decide
  have h3 : ∀ q, 1 + 3 ≤ q → q < 2 * 1 + 4 → digit3 (op114_n01b_W 88 1) q ≠ 2 := by
    intro q hq hq'
    have hq2 : q = 4 ∨ q = 5 := by omega
    rcases hq2 with h | h
    · rw [h]
      unfold op114_n01b_W
      rw [op114_b2_E_one]
      decide
    · rw [h]
      unfold op114_n01b_W
      rw [op114_b2_E_one]
      decide
  have h4 : (digit3 (op114_n01b_W 88 1) (2 * 1 + 4) + op114_a2_choose 88 3) % 3 = 2 := by
    unfold op114_n01b_W
    rw [op114_b2_E_one]
    decide
  have hd := op114_n01b_death_row_three_j_four 88 1 h1 h2 h3 h4
  have hm : 88 * 3 ^ 1 = 264 := by decide
  have hr : 3 * 1 + 4 = 7 := by decide
  rw [hm, hr] at hd
  exact hd

/-- The target instance of chart 1, unit 88: `4 ^ (3 · 264)` has a ternary digit 2. -/
-- LABEL: NEW (op114_n01b_death_row_eightyeight_one + monolith `hasTernaryTwo_of_digit` + BX1 `op114_bx1_has_two_zero_iff`)
theorem op114_n01b_target_eightyeight_one : hasTernaryTwo (4 ^ (3 * 264)) = true :=
  (op114_bx1_has_two_zero_iff 264).2 (hasTernaryTwo_of_digit _ 7 (op114_n01b_death_row_eightyeight_one).2)

#print axioms op114_n01b_sum_three
#print axioms op114_n01b_T_three
#print axioms op114_n01b_choose_two_succ
#print axioms op114_n01b_choose_two_two_mul
#print axioms op114_n01b_choose_two
#print axioms op114_n01b_choose_three_succ
#print axioms op114_n01b_choose_three_step
#print axioms op114_n01b_choose_three_mod_three
#print axioms op114_n01b_T_two_shift
#print axioms op114_n01b_T_two_rows
#print axioms op114_n01b_zone_rows_two
#print axioms op114_n01b_W_digits_low
#print axioms op114_n01b_W_digit_entry
#print axioms op114_n01b_row_three_j_four
#print axioms op114_n01b_row_three_j_four_trit
#print axioms op114_n01b_row_three_j_four_W
#print axioms op114_n01b_digit_add_pow_carry
#print axioms op114_n01b_digit_add_pow_of_no_carry
#print axioms op114_n01b_row_three_j_four_explicit
#print axioms op114_n01b_row_three_j_four_no_carry
#print axioms op114_n01b_death_row_three_j_four_of_W
#print axioms op114_n01b_death_row_three_j_four
#print axioms op114_n01b_has_two_of_row_three_j_four
#print axioms op114_n01b_target_of_row_three_j_four
#print axioms op114_n01b_death_row_eightyeight_one
#print axioms op114_n01b_target_eightyeight_one
