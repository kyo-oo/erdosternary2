-- Operation 114, seat N01C (round R1, session 3): THE SOCKET OF THE CHART AND THE VALUATION BOUND FOR A COUNTEREXAMPLE.
-- Repository mathematics only (GST framework): the repunit state `Z_m` of BX1RepunitReductionLaw
-- (`Z_0 = 0`, `Z_(m+1) = 64 Z_m + 7`, `9 Z_m + 1 = 64^m`, the row identifications `op114_bx1_has_two_zero_iff`,
-- `op114_bx1_has_two_one_iff`, the divisibility law `3^L ∣ Z_t ↔ 3^L ∣ t`), the unit `E_j = Z_(3^j) / 3^j` of B2SpineLaw
-- (the repository's Nat-level approximation of the limit value `u* = log(4)/3`), its digit stability
-- `op114_b2_E_stable`, `op114_b2_E_digits`, its spine `op114_b2_spine_ustar`, the spine rows `op114_b2_spine_rows`,
-- the digit shift `op114_b2_digit_shift`, the death-row theorem `op114_b2_death_row`, the digit congruence
-- `my49_digit3_congr` of MY49QuietTilingLaw, the digit-of-sum law `sz2_digit_add_pow_lt` and the truncated quietness
-- `sz2QuietBelow` of SZ2QuietPassLaw, the 3-adic valuation `op114_a2_v3` of A2BinomialLaw, the monolith's
-- `hasTernaryTwo_of_digit`, and the spine of the sheet `4 · Z` of N01DBTreeZoneLaw (`op114_n01d_spine_rows`,
-- `op114_n01d_death_row`).  Tactics: exact, refine, obtain, rw, simp only (core lemmas), omega, by_cases, decide on
-- closed numerals; `Nat.find` (core) for the first socket trit.  No Mathlib lemma is needed.
-- No sorry / admit / axiom / native_decide / set_option.
-- Every theorem is preceded by a `-- LABEL:` line (NEW, or RESTATEMENT of the repository theorem it combines).
--
-- THE TARGET (every `4^K`, `K ≥ 5`, has a ternary digit 2) IS NOT PROVED HERE.  The two sockets below
-- (`op114_n01c_socket`, `op114_n01c_socket_B`) are UNPROVED INPUTS: they are stated as definitions of Prop and
-- never proved.  Under a socket, this file proves the VALUATION REDUCTION: an index of the chart is dead as soon as
-- its 3-adic valuation reaches the first socket trit of its unit; what remains for the target are the charts
-- `j + 2 ≤ Q(u)` below that trit (the rows above the spine `2j+2`), on both trees.
--
-- CONTENTS:
--   §1 THE TRITS OF THE LIMIT VALUE: `ustar_trit q := digit3 (E_q) q`; trits `0 .. j+1` of `E_j` are the limit trits;
--      the trit `q` of `u · E_j` is independent of `j` for `q < j + 2` (the socket trits are well defined)
--   §2 THE CHART SOCKET (Theorem IV of the campaign on the chart, UNPROVED INPUT) and its B-tree form; the
--      equivalence with the directive's form (every natural `n · u*` has a ternary 2); the first socket trit as
--      `Nat.find`; the residue classes `u ≡ 2 (mod 3)` (socket trit 0) and `u ≡ 1 (mod 9)` (socket trit 1)
--   §3 THE DEATH ROW FROM THE SOCKET (A-tree): trit 2 at row `j + q` of `Z_(u·3^j)`, quiet below it when `q` is
--      the first socket trit; `hasTernaryTwo`; the target instances `4 ^ (3 · u · 3^j)`; the socket on the chart
--   §4 THE VALUATION BOUND (A-tree): the unit `u = m / 3^(v3 m)` of an index; a quiet `Z_m` has no socket trit
--      below `v3 m + 2`; THE CONTRAPOSITIVE (a counterexample to (A) has `v3 m + 2 ≤ Q(u)`, i.e. `v3 m < Q(u) − 1`);
--      the death from the first socket trit; THE VALUATION REDUCTION of (A) under the socket
--   §5 THE B-TREE: the death row from a B-socket trit (the socket form of the spine of the sheet `4 · Z_(u·3^j)`,
--      whose row law `op114_n01d_spine_rows` is imported from N01DBTreeZoneLaw), the valuation bound for a quiet
--      `4 · Z_m`, and the valuation reduction of (B) under the B-socket
--
-- DUPLICATE CHECK (dupcheck.sh over every declaration of the branch at c37347bf, repeated on the heads 08f8d5d8 and
-- 72d67223 for the law files added since; and the digests):
--   1. `dupcheck.sh "socket|Ustar|u\*|ustar"`: the only hit is B2 L126 `op114_b2_spine_ustar` (the spine
--      congruence `Z_(u·3^j) ≡ 3^j · u · E_j (mod 3^(2j+2))`).  No Lean file of the branch states the socket
--      (`UstarSocket` occurs only in the directive and the brief).  `op114_n01c_socket`, `op114_n01c_socket_B`,
--      `op114_n01c_socket_all` are NEW statements (unproved inputs).
--   2. `dupcheck.sh "4 \* u \*|digit3 \(4 \* op114_bx1_Z \(u"`: at c37347bf no hit.  (The row law of the sheet
--      `4 · Z_(u·3^j)` on the spine is now on the branch as N01D `op114_n01d_spine_rows`; see item 9.)
--   3. `dupcheck.sh "op114_b2_E q\)|first_two|valuation_bound|v3 m \+|op114_a2_v3 m"`: nearest are PF
--      `op114_pf_first_two_carry` / `op114_pf_first_two_species` (first-2 rows and carries of a general number),
--      MY31 `my31_fam_first_two_row`, MX2 `mx2_exit_first_two`.  None combines the trit `q` of `E_q` with the
--      valuation `op114_a2_v3`; the valuation bounds and the counterexample theorems are NEW.
--   4. Nearest stability statement: B2 `op114_b2_E_digits (j t q) (j ≤ t) (q < j+2) : digit3 (E t) q = digit3 (E j) q`
--      (two approximations).  Here the diagonal trit `q` of `E_q` is fixed as the limit trit `op114_n01c_ustar_trit q`
--      and the statement is transported to every multiple `u · E_j` (`op114_n01c_mul_trit`): NEW.
--   5. Nearest unit statement: C3 `op114_c3_unit_ne_zero` (the unit `Z_m / 3^s` of the family is not divisible by 3).
--      `op114_n01c_unit` is about the unit of the INDEX `m / 3^(v3 m)` on `op114_a2_v3`: NEW.
--   6. Nearest death rows: B2 `op114_b2_death_row` (trits of `u · E_j`), `op114_b2_death_row_one / _two / _ten /
--      _five` (the units 1, 2, 10, 5).  Here the death rows are driven by the socket trits (trits of the limit
--      value), and `op114_n01c_death_row_mod_two` (`u ≡ 2 (mod 3)`) and `op114_n01c_death_row_mod_nine`
--      (`u ≡ 1 (mod 9)`) are the residue-class forms of the B2 units 2, 5 and 1, 10: NEW (more general).
--   7. The socket's direction.  The seat plan wrote `v3 m + 2 ≤ Q(u) → hasTernaryTwo (Z m) = true` as a consequence
--      of the socket.  The calculation refutes this reading: on the charts `j + 2 ≤ Q(u)` the spine rows `j .. 2j+1`
--      are exactly the non-2 trits `0 .. j+1` of `u · u*`, so the socket proves the COMPLEMENTARY direction
--      `Q(u) < v3 m + 2` (death at row `v3 m + Q(u)`), and `j + 2 ≤ Q(u)` is the remaining part (corrected here).
--   8. The five law files added to the branch after the first pre-check (N2SurviveCellLaw, N3RegenerationLaw,
--      N4NumerologyForcingLaw, N5PiTransformLaw, N6ExoticSpaceLaw; prefixes `op114_n2_` … `op114_n6_`) were searched
--      for `socket`, `ustar`, `op114_b2_E`, `4 * u`, `op114_a2_v3`, `valuation`, `first_two`: no hit; none of them uses
--      `op114_bx1_Z`, `hasTernaryTwo`, `sz2QuietBelow` or `Nat.find`.  Nothing of this file is restated there.
--      Nearest in N9DustLaw: `op114_n9_valuation (n) (1 ≤ n) : ∃ k u, 3^k * u = n ∧ 1 ≤ u ∧ u % 3 ≠ 0` (an
--      existential decomposition).  `op114_n01c_unit` is the decomposition at the exponent `op114_a2_v3 m` itself
--      (the valuation function of A2, with which the bounds are stated): a different, stronger statement.
--      N8NaturalExitLaw uses none of the chart objects.
--   9. REPEATED ON THE HEADS 9ec33a27 / 5daa78d0 (the law files N1 … N14 and N01A, N01D added since the first
--      pre-check; prefixes `op114_n1_` … `op114_n14_`, `op114_n01a_`, `op114_n01d_`): `dupcheck.sh "socket"`
--      hits N10 `op114_n10_socket*` (the socket of the act / the Ω tail `tailF`, another object) and N01D
--      `op114_n01d_socket_quiet / _seven / _thirteen / _four / _twelve` ("socket words": the forced prefix of the
--      units 4, 7, 12, 13 on the sheet, i.e. `28 · E_j ≡ 7 (mod 9)` etc.; `D ≤ n` rows of a word `W`); none of
--      them states Theorem IV (`∀ u, ∃ q, digit3 (u · E_q) q = 2`) or the first socket trit.  The files
--      N1 … N14 contain no reference to `op114_b2_E`, `op114_bx1_Z`, `op114_a2_v3`, `sz2QuietBelow`, `Nat.find`,
--      `op114_bx1_A` or `op114_bx1_B` (grep counts 0).  N01A (`op114_n01a_unit_table`, `op114_n01a_table_units`,
--      `op114_n01a_family_*`, `op114_n01a_target_*`) is the unit table `u < 27` at the chart `j` from the residue
--      `E_j ≡ 16 (mod 81)`: no socket statement, no first trit as `Nat.find`, no valuation.
--      N01D `op114_n01d_spine_rows (u j q) (h : q < j + 2) : digit3 (4 · Z_(u·3^j)) (j + q) = digit3 (4 · u · E_j) q`
--      and `op114_n01d_rows_zero (u j q) (h : q < j) : digit3 (4 · Z_(u·3^j)) q = 0` are the SAME statements as the
--      `op114_n01c_B_spine_rows` and `op114_n01c_B_rows_zero` of the first pre-check version of this file (the
--      previous seat had proved them independently); they are DUPLICATES and are REMOVED here — the file imports
--      N01DBTreeZoneLaw and uses its statements.  `op114_n01d_death_row` reads the trits of `4 · u · E_j` at ONE
--      chart `j`; `op114_n01c_B_death_row`, `op114_n01c_B_death_row_first`, `op114_n01c_B_has_two_of_trit` and
--      `op114_n01c_B_target_of_trit` are their socket forms (the trits of the limit value `4 · u · u*`, independent
--      of `j`, kill every chart above the trit): different statements, corollaries of N01D and `op114_n01c_mul_trit`.
--      The valuation bounds and the reductions of (A), (B) are stated nowhere else.
--
-- CALCULATION (scripts/swarm/calc/N01CSocketLaw.py, python3 -I, 19 checks, 0 failures):
--   trits of u* = 1, 2, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2, 1, 0, 1, 1, 2, 1, 0, 0, 0, 1, 2, 0, 0, 1, 2, 0, 1, 0, 0, 0, 2, 1, 2,
--   0, 1, 1, 2, 1, 0, 2, 0, 0, 0, 1, 1, 1, 1, 0, 2, 1, 1, 0, 1, 0, 2, 2, 0, 1, 1, 0 (the directive's digits);
--   the recursion of E agrees with `E(j) = Z(3^j)/3^j` for `j ≤ 7` mod `3^40`;
--   `digit3 (E j) q = ustar_trit q` on the 65 cells `j ≤ 9, q < j + 2`; the spine rows with the limit trits on the
--   25480 cells `u < 3^6, j < 7, q < j + 2`;
--   THE SOCKET HOLDS for all 486 units `u < 3^6`: maximal first socket trit `Q(u) = 19` (at `u = 679`); histogram of
--   `Q(u)`: 0:243, 1:81, 2:54, 3:36, 4:24, 5:16, 6:13, 7:8, 8:3, 9:2, 10:1, 13:1, 14:1, 15:1, 16:1, 19:1;
--   first socket trits of the units 1..26: 1→1, 2→0, 4→3, 5→0, 7→14, 8→0, 10→1, 11→0, 13→2, 14→0, 16→4, 17→0, 19→1,
--   20→0, 22→6, 23→0, 25→2, 26→0;
--   THE B-SOCKET HOLDS for all 486 units `u < 3^6`: maximal first B-socket trit 12 (at `u = 541, 667`);
--   every `n` with `1 ≤ n < 10^6` has a first socket trit `< 78`, the maximum is 31 (at `n = 422415`), and
--   `D(n) = D(n / 3^(v3 n)) + v3 n` for `n < 20000` (the unit socket gives the all-n socket);
--   the B row law on the 19656 cells `u < 3^6, j < 6`, and the B rows below `j` are 0; the death rows at
--   `j + Q(u)` (both trees) for `u < 3^6, j < 6`;
--   for every `1 ≤ m < 3^8`: `Q(u) < v3 m + 2 →` digit 2 at row `v3 m + Q(u)` of `Z_m` (and of `4 · Z_m` for the
--   B-trit); 0 indices `m < 3^8` with a quiet `Z_m`; 1 index with a quiet `4 · Z_m` (the exception `m = 1`,
--   `4 · Z_1 = 28 = 1001_3`); among the 6560 indices below `3^8`, 4685 are settled by the socket through the
--   spine (`Q(u) < v3 m + 2`) and 1875 lie on the remaining charts (`v3 m + 2 ≤ Q(u)`), e.g. `m = 4` (`Q(4) = 3`,
--   first 2 of `Z_4` at row 8), `m = 7` (`Q(7) = 14`, first 2 at row 2), `m = 13` (`Q(13) = 2`, row 3);
--   B-tree: 4687 settled, 1873 remaining, e.g. `m = 3` (`QB(1) = 3`, first 2 of `4 · Z_3` at row 5).
import ErdosTernary2
import MY49QuietTilingLaw
import BX1RepunitReductionLaw
import A2BinomialLaw
import B2SpineLaw
import SZ2QuietPassLaw
import N01DBTreeZoneLaw

open GSTCanonicalSevenAxisBridge (digit3)

/-! ## 1. The trits of the limit value -/

/-- The trit `q` of the limit value `u* = log(4)/3` of the repository: trit `q` of the Nat-level approximation
`E_q = Z_(3^q) / 3^q`.  By `op114_n01c_E_trit` it is also trit `q` of every `E_j` with `q < j + 2`. -/
-- LABEL: NEW (definitional)
def op114_n01c_ustar_trit (q : Nat) : Nat := digit3 (op114_b2_E q) q

/-- **THE LIMIT TRITS OF THE APPROXIMATIONS.**  Trit `q` of `E_j` is the limit trit `ustar_trit q` for every
`q < j + 2` (B2's stability on the diagonal). -/
-- LABEL: NEW (op114_b2_E_digits on the diagonal q of E_q)
theorem op114_n01c_E_trit (j q : Nat) (h : q < j + 2) : digit3 (op114_b2_E j) q = op114_n01c_ustar_trit q := by
  unfold op114_n01c_ustar_trit
  by_cases hqj : q ≤ j
  · -- `op114_b2_E_digits (j' t q) (j' ≤ t) (q < j' + 2)`: with `j' = q` the side condition is `q < q + 2`
    exact op114_b2_E_digits q j q hqj (by omega)
  · have hq : q = j + 1 := by omega
    subst hq
    exact (op114_b2_E_digits j (j + 1) (j + 1) (by omega) (by omega)).symm

/-- The limit value is a unit: its trit 0 is 1 (`E_0 = Z_1 = 7`). -/
-- LABEL: NEW (op114_b2_E_zero, kernel numeral)
theorem op114_n01c_ustar_trit_zero : op114_n01c_ustar_trit 0 = 1 := by
  unfold op114_n01c_ustar_trit
  rw [op114_b2_E_zero]
  decide

/-- Trit 1 of the limit value is 2 (`E_1 = 9709`). -/
-- LABEL: NEW (op114_b2_E_one, kernel numeral)
theorem op114_n01c_ustar_trit_one : op114_n01c_ustar_trit 1 = 2 := by
  unfold op114_n01c_ustar_trit
  rw [op114_b2_E_one]
  decide

/-- **THE SOCKET TRITS ARE WELL DEFINED.**  For `q < j + 2`, trit `q` of `u · E_j` is trit `q` of `u · E_q`:
the chart `j` and the socket trit `q` read the same number. -/
-- LABEL: NEW (op114_b2_E_stable + my49_digit3_congr)
theorem op114_n01c_mul_trit (u j q : Nat) (h : q < j + 2) :
    digit3 (u * op114_b2_E j) q = digit3 (u * op114_b2_E q) q := by
  by_cases hqj : q ≤ j
  · have hs := op114_b2_E_stable q j hqj
    have hs' : (u * op114_b2_E j) % 3 ^ (q + 2) = (u * op114_b2_E q) % 3 ^ (q + 2) := by
      rw [Nat.mul_mod u (op114_b2_E j) (3 ^ (q + 2)), Nat.mul_mod u (op114_b2_E q) (3 ^ (q + 2)), hs]
    exact my49_digit3_congr _ _ (q + 2) q hs' (by omega)
  · have hs := op114_b2_E_stable j q (by omega)
    have hs' : (u * op114_b2_E j) % 3 ^ (j + 2) = (u * op114_b2_E q) % 3 ^ (j + 2) := by
      rw [Nat.mul_mod u (op114_b2_E j) (3 ^ (j + 2)), Nat.mul_mod u (op114_b2_E q) (3 ^ (j + 2)), hs]
    exact my49_digit3_congr _ _ (j + 2) q hs' (by omega)

/-- Trit 0 of `u · E_q` is `u` modulo 3 (the limit value is a unit). -/
-- LABEL: NEW (op114_b2_E_mod_three)
theorem op114_n01c_trit_zero (u q : Nat) : digit3 (u * op114_b2_E q) 0 = u % 3 := by
  have hm : (u * op114_b2_E q) % 3 = u % 3 := by
    rw [Nat.mul_mod, op114_b2_E_mod_three]
    omega
  unfold digit3
  rw [Nat.pow_zero, Nat.div_one]
  exact hm

/-- Trit 1 of `u · E_q` is 2 for every `u ≡ 1 (mod 9)`: `u = 9k + 1` adds `k · E_q · 3^2`, which does not reach
row 1, and trit 1 of the limit value is 2. -/
-- LABEL: NEW (sz2_digit_add_pow_lt + op114_n01c_E_trit + op114_n01c_ustar_trit_one)
theorem op114_n01c_trit_one (u q : Nat) (h : u % 9 = 1) : digit3 (u * op114_b2_E q) 1 = 2 := by
  obtain ⟨k, hk⟩ : ∃ k, u = 9 * k + 1 := ⟨u / 9, by have := Nat.div_add_mod u 9; omega⟩
  have hexp : u * op114_b2_E q = op114_b2_E q + k * op114_b2_E q * 3 ^ 2 := by
    rw [hk, show (9 : Nat) = 3 ^ 2 from rfl]
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.add_comm]
  rw [hexp, sz2_digit_add_pow_lt (op114_b2_E q) (k * op114_b2_E q) 2 1 (by omega),
    op114_n01c_E_trit q 1 (by omega), op114_n01c_ustar_trit_one]

/-- The unit of an index: for `m ≥ 1` with `j = v3 m` and `u = m / 3^j`, `m = 3^j · u` with `u ≥ 1` and `3 ∤ u`. -/
-- LABEL: NEW (op114_a2_v3_spec)
theorem op114_n01c_unit (m : Nat) (hm : 1 ≤ m) :
    3 ^ op114_a2_v3 m * (m / 3 ^ op114_a2_v3 m) = m ∧ 1 ≤ m / 3 ^ op114_a2_v3 m ∧
      (m / 3 ^ op114_a2_v3 m) % 3 ≠ 0 := by
  obtain ⟨h1, h2⟩ := op114_a2_v3_spec m (by omega)
  have hm' : 3 ^ op114_a2_v3 m * (m / 3 ^ op114_a2_v3 m) = m := Nat.mul_div_cancel' h1
  refine ⟨hm', ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (m / 3 ^ op114_a2_v3 m) with h0 | h0
    · rw [h0, Nat.mul_zero] at hm'
      exact absurd hm' (by omega)
    · exact h0
  · intro h0
    apply h2
    obtain ⟨u', hu'⟩ := Nat.dvd_of_mod_eq_zero h0
    refine ⟨u', ?_⟩
    calc m = 3 ^ op114_a2_v3 m * (m / 3 ^ op114_a2_v3 m) := hm'.symm
      _ = 3 ^ op114_a2_v3 m * (3 * u') := by rw [hu']
      _ = 3 ^ (op114_a2_v3 m + 1) * u' := by
          rw [Nat.pow_succ]
          exact (Nat.mul_assoc (3 ^ op114_a2_v3 m) 3 u').symm

/-! ## 2. The chart socket (Theorem IV on the chart) — unproved input -/

/-- **THE CHART SOCKET** — Theorem IV of the campaign (`UstarSocket`: every natural `n · u*` has a ternary digit 2)
on the repunit chart: every unit `u` has a socket trit, a row `q` at which trit `q` of `u · E_q` is 2.
UNPROVED INPUT of this file (stated as a definition, never proved here). -/
-- LABEL: NEW (statement of Theorem IV on the chart; unproved input)
def op114_n01c_socket : Prop := ∀ u : Nat, 1 ≤ u → u % 3 ≠ 0 → ∃ q : Nat, digit3 (u * op114_b2_E q) q = 2

/-- **THE B-TREE SOCKET**: the same for the sheet `4 · u · u*` (the tree of `4 · Z_m`).  UNPROVED INPUT. -/
-- LABEL: NEW (statement; unproved input)
def op114_n01c_socket_B : Prop :=
  ∀ u : Nat, 1 ≤ u → u % 3 ≠ 0 → ∃ q : Nat, digit3 (4 * u * op114_b2_E q) q = 2

/-- The directive's form of Theorem IV: every natural `n · u*` has a ternary digit 2 (all `n ≥ 1`, units or not). -/
-- LABEL: NEW (statement)
def op114_n01c_socket_all : Prop := ∀ n : Nat, 1 ≤ n → ∃ q : Nat, digit3 (n * op114_b2_E q) q = 2

/-- The first socket trit of `u`: the least `q` with trit `q` of `u · E_q` equal to 2, given one such `q`. -/
-- LABEL: NEW (definitional: Nat.find)
noncomputable def op114_n01c_Q (u : Nat) (h : ∃ q : Nat, digit3 (u * op114_b2_E q) q = 2) : Nat := Nat.find h

/-- The first B-socket trit of `u`: the least `q` with trit `q` of `4 · u · E_q` equal to 2. -/
-- LABEL: NEW (definitional: Nat.find)
noncomputable def op114_n01c_QB (u : Nat) (h : ∃ q : Nat, digit3 (4 * u * op114_b2_E q) q = 2) : Nat := Nat.find h

/-- The first socket trit is a socket trit. -/
-- LABEL: NEW (Nat.find_spec)
theorem op114_n01c_Q_spec (u : Nat) (h : ∃ q : Nat, digit3 (u * op114_b2_E q) q = 2) :
    digit3 (u * op114_b2_E (op114_n01c_Q u h)) (op114_n01c_Q u h) = 2 :=
  Nat.find_spec h

/-- No socket trit is below the first socket trit. -/
-- LABEL: NEW (Nat.find_min')
theorem op114_n01c_Q_le (u : Nat) (h : ∃ q : Nat, digit3 (u * op114_b2_E q) q = 2) (q : Nat)
    (hq : digit3 (u * op114_b2_E q) q = 2) : op114_n01c_Q u h ≤ q :=
  Nat.find_min' h hq

/-- The first B-socket trit is a B-socket trit, and no B-socket trit is below it. -/
-- LABEL: NEW (Nat.find_spec + Nat.find_min')
theorem op114_n01c_QB_spec (u : Nat) (h : ∃ q : Nat, digit3 (4 * u * op114_b2_E q) q = 2) :
    digit3 (4 * u * op114_b2_E (op114_n01c_QB u h)) (op114_n01c_QB u h) = 2 ∧
      ∀ q : Nat, digit3 (4 * u * op114_b2_E q) q = 2 → op114_n01c_QB u h ≤ q :=
  ⟨Nat.find_spec h, fun _ hq => Nat.find_min' h hq⟩

/-- A socket trit of the unit is a socket trit of every multiple `3^v · u` at trit `q + v`. -/
-- LABEL: NEW (op114_n01c_mul_trit + op114_b2_digit_shift)
theorem op114_n01c_trit_shift (u v q : Nat) (hq : digit3 (u * op114_b2_E q) q = 2) :
    digit3 (3 ^ v * u * op114_b2_E (q + v)) (q + v) = 2 := by
  have h1 : 3 ^ v * u * op114_b2_E (q + v) = 3 ^ v * (u * op114_b2_E (q + v)) :=
    Nat.mul_assoc (3 ^ v) u (op114_b2_E (q + v))
  have e1 : digit3 (3 ^ v * u * op114_b2_E (q + v)) (q + v) = digit3 (u * op114_b2_E (q + v)) q := by
    rw [h1, Nat.add_comm q v]
    exact op114_b2_digit_shift v q (u * op114_b2_E (v + q))
  rw [e1, op114_n01c_mul_trit u (q + v) q (by omega)]
  exact hq

/-- **THE UNIT SOCKET GIVES THE ALL-N SOCKET** (the directive's form of Theorem IV). -/
-- LABEL: NEW (op114_n01c_unit + op114_n01c_trit_shift)
theorem op114_n01c_socket_imp_all (hsock : op114_n01c_socket) (n : Nat) (hn : 1 ≤ n) :
    ∃ q : Nat, digit3 (n * op114_b2_E q) q = 2 := by
  obtain ⟨hn', hu1, hu3⟩ := op114_n01c_unit n hn
  obtain ⟨q0, hq0⟩ := hsock _ hu1 hu3
  refine ⟨q0 + op114_a2_v3 n, ?_⟩
  have key := op114_n01c_trit_shift (n / 3 ^ op114_a2_v3 n) (op114_a2_v3 n) q0 hq0
  rw [hn'] at key
  exact key

/-- **THE CHART SOCKET IS THEOREM IV**: the unit socket is equivalent to the directive's form over all naturals. -/
-- LABEL: NEW (op114_n01c_socket_imp_all)
theorem op114_n01c_socket_iff_all : op114_n01c_socket ↔ op114_n01c_socket_all := by
  constructor
  · intro hsock
    exact op114_n01c_socket_imp_all hsock
  · intro hall u hu hu3
    exact hall u hu

/-- The residue class `u ≡ 2 (mod 3)` has socket trit 0 (trit 0 of `u · u*` is `u` modulo 3). -/
-- LABEL: NEW (op114_n01c_trit_zero)
theorem op114_n01c_socket_trit_zero_of_mod (u : Nat) (h : u % 3 = 2) : digit3 (u * op114_b2_E 0) 0 = 2 := by
  rw [op114_n01c_trit_zero, h]

/-- The residue class `u ≡ 1 (mod 9)` has socket trit 1 (`op114_n01c_trit_one`). -/
-- LABEL: NEW (op114_n01c_trit_one)
theorem op114_n01c_socket_trit_one_of_mod (u : Nat) (h : u % 9 = 1) : digit3 (u * op114_b2_E 1) 1 = 2 :=
  op114_n01c_trit_one u 1 h

/-! ## 3. The death row from the socket (A-tree) -/

/-- **THE DEATH ROW FROM THE SOCKET.**  A socket trit `q` of `u` below the end `j + 2` of the spine of the chart `j`
is a digit 2 of `Z_(u·3^j)` at row `j + q`. -/
-- LABEL: NEW (op114_b2_spine_rows + op114_n01c_mul_trit)
theorem op114_n01c_death_row (u j q : Nat) (h : q < j + 2) (h2 : digit3 (u * op114_b2_E q) q = 2) :
    digit3 (op114_bx1_Z (u * 3 ^ j)) (j + q) = 2 := by
  rw [op114_b2_spine_rows u j q h, op114_n01c_mul_trit u j q h]
  exact h2

/-- The death row gives a digit 2, hence `hasTernaryTwo`. -/
-- LABEL: NEW (op114_n01c_death_row + hasTernaryTwo_of_digit)
theorem op114_n01c_has_two_of_trit (u j q : Nat) (h : q < j + 2) (h2 : digit3 (u * op114_b2_E q) q = 2) :
    hasTernaryTwo (op114_bx1_Z (u * 3 ^ j)) = true :=
  hasTernaryTwo_of_digit _ (j + q) (op114_n01c_death_row u j q h h2)

/-- The target instance: `4 ^ (3 · u · 3^j)` has a ternary digit 2. -/
-- LABEL: NEW (op114_n01c_has_two_of_trit + op114_bx1_has_two_zero_iff)
theorem op114_n01c_target_of_trit (u j q : Nat) (h : q < j + 2) (h2 : digit3 (u * op114_b2_E q) q = 2) :
    hasTernaryTwo (4 ^ (3 * (u * 3 ^ j))) = true :=
  (op114_bx1_has_two_zero_iff (u * 3 ^ j)).2 (op114_n01c_has_two_of_trit u j q h h2)

/-- **THE SOCKET ON THE CHART**: the unit socket is equivalent to the statement that every unit has a row at which
every chart above it dies: some `q` with digit 2 at row `j + q` of `Z_(u·3^j)` for every `j` with `q < j + 2`. -/
-- LABEL: NEW (op114_n01c_death_row + op114_b2_spine_rows)
theorem op114_n01c_socket_iff_death_rows :
    op114_n01c_socket ↔ ∀ u : Nat, 1 ≤ u → u % 3 ≠ 0 →
      ∃ q : Nat, ∀ j : Nat, q < j + 2 → digit3 (op114_bx1_Z (u * 3 ^ j)) (j + q) = 2 := by
  constructor
  · intro hsock u hu hu3
    obtain ⟨q, hq⟩ := hsock u hu hu3
    exact ⟨q, fun j hj => op114_n01c_death_row u j q hj hq⟩
  · intro h u hu hu3
    obtain ⟨q, hq⟩ := h u hu hu3
    exact ⟨q, (op114_b2_spine_rows u q q (by omega)).symm.trans (hq q (by omega))⟩

/-- **THE FIRST SOCKET TRIT IS THE DEATH ROW OF EVERY CHART ABOVE IT.**  If `Q` is the first socket trit of `u`
(trit `Q` of `u · E_Q` is 2, no trit below it is) and `Q < j + 2`, then `Z_(u·3^j)` has no digit 2 below row
`j + Q` and has digit 2 AT row `j + Q`. -/
-- LABEL: NEW (op114_b2_death_row + op114_n01c_mul_trit)
theorem op114_n01c_death_row_first (u j Q : Nat) (h : Q < j + 2)
    (hmin : ∀ q < Q, digit3 (u * op114_b2_E q) q ≠ 2) (h2 : digit3 (u * op114_b2_E Q) Q = 2) :
    sz2QuietBelow (op114_bx1_Z (u * 3 ^ j)) (j + Q) ∧ digit3 (op114_bx1_Z (u * 3 ^ j)) (j + Q) = 2 := by
  unfold sz2QuietBelow
  refine op114_b2_death_row u j Q h ?_ ?_
  · intro q hq
    rw [op114_n01c_mul_trit u j q (by omega)]
    exact hmin q hq
  · rw [op114_n01c_mul_trit u j Q (by omega)]
    exact h2

/-- **DEATH ROW, RESIDUE CLASS `u ≡ 2 (mod 3)`.**  Row `j` of `Z_(u·3^j)` is 2 for every `j` (socket trit 0): the
residue-class form of the B2 units 2 and 5. -/
-- LABEL: NEW (op114_n01c_death_row + op114_n01c_socket_trit_zero_of_mod)
theorem op114_n01c_death_row_mod_two (u j : Nat) (h : u % 3 = 2) :
    digit3 (op114_bx1_Z (u * 3 ^ j)) j = 2 := by
  have hd := op114_n01c_death_row u j 0 (by omega) (op114_n01c_socket_trit_zero_of_mod u h)
  rw [Nat.add_zero] at hd
  exact hd

/-- **DEATH ROW, RESIDUE CLASS `u ≡ 1 (mod 9)`.**  Row `j + 1` of `Z_(u·3^j)` is 2 for every `j` (socket trit 1):
the residue-class form of the B2 units 1 and 10. -/
-- LABEL: NEW (op114_n01c_death_row + op114_n01c_socket_trit_one_of_mod)
theorem op114_n01c_death_row_mod_nine (u j : Nat) (h : u % 9 = 1) :
    digit3 (op114_bx1_Z (u * 3 ^ j)) (j + 1) = 2 :=
  op114_n01c_death_row u j 1 (by omega) (op114_n01c_socket_trit_one_of_mod u h)

/-- **DEATH FROM THE FIRST SOCKET TRIT (CHART FORM).**  For a `u` with a socket trit (`h`), the chart `j` dies as
soon as `j + 2` exceeds the first socket trit `Q(u)`. -/
-- LABEL: NEW (op114_n01c_Q_spec + op114_n01c_has_two_of_trit)
theorem op114_n01c_A_of_Q_chart (u : Nat) (h : ∃ q : Nat, digit3 (u * op114_b2_E q) q = 2) (j : Nat)
    (hQ : op114_n01c_Q u h < j + 2) : hasTernaryTwo (op114_bx1_Z (u * 3 ^ j)) = true :=
  op114_n01c_has_two_of_trit u j (op114_n01c_Q u h) hQ (op114_n01c_Q_spec u h)

/-- Every chart `j` with `j + 2 > Q(u)` is quiet below row `j + Q(u)` and dies AT that row. -/
-- LABEL: NEW (op114_n01c_Q_spec + op114_n01c_Q_le + op114_n01c_death_row_first)
theorem op114_n01c_death_row_of_Q (u : Nat) (h : ∃ q : Nat, digit3 (u * op114_b2_E q) q = 2) (j : Nat)
    (hQ : op114_n01c_Q u h < j + 2) :
    sz2QuietBelow (op114_bx1_Z (u * 3 ^ j)) (j + op114_n01c_Q u h) ∧
      digit3 (op114_bx1_Z (u * 3 ^ j)) (j + op114_n01c_Q u h) = 2 :=
  op114_n01c_death_row_first u j (op114_n01c_Q u h) hQ (fun q hq h2 => absurd (op114_n01c_Q_le u h q h2) (by omega))
    (op114_n01c_Q_spec u h)

/-! ## 4. The valuation bound (A-tree) -/

/-- **THE VALUATION BOUND.**  If `Z_m` has no digit 2 (`m ≥ 1`), then no socket trit of its unit `u = m / 3^(v3 m)`
lies below `v3 m + 2`: the spine of the chart of `m` is exactly the socket trits `0 .. v3 m + 1` of `u`. -/
-- LABEL: NEW (op114_n01c_unit + op114_n01c_has_two_of_trit)
theorem op114_n01c_valuation_bound (m : Nat) (hm : 1 ≤ m) (hq : hasTernaryTwo (op114_bx1_Z m) ≠ true) :
    ∀ q < op114_a2_v3 m + 2, digit3 ((m / 3 ^ op114_a2_v3 m) * op114_b2_E q) q ≠ 2 := by
  obtain ⟨hm', hu1, hu3⟩ := op114_n01c_unit m hm
  have hum : (m / 3 ^ op114_a2_v3 m) * 3 ^ op114_a2_v3 m = m := by
    rw [Nat.mul_comm]
    exact hm'
  intro q hq' h2
  apply hq
  have hz := op114_n01c_has_two_of_trit (m / 3 ^ op114_a2_v3 m) (op114_a2_v3 m) q (by omega) h2
  rw [hum] at hz
  exact hz

/-- **THE CONTRAPOSITIVE (A-TREE): a counterexample has a small valuation.**  If `m ≥ 1` and `Z_m` has no digit 2,
then every socket trit `Q` of its unit satisfies `v3 m + 2 ≤ Q`, i.e. `v3 m < Q − 1` for the first socket trit `Q`. -/
-- LABEL: NEW (op114_n01c_valuation_bound)
theorem op114_n01c_counterexample_valuation (m : Nat) (hm : 1 ≤ m)
    (hq : hasTernaryTwo (op114_bx1_Z m) ≠ true) (Q : Nat)
    (h2 : digit3 ((m / 3 ^ op114_a2_v3 m) * op114_b2_E Q) Q = 2) :
    op114_a2_v3 m + 2 ≤ Q := by
  have hb := op114_n01c_valuation_bound m hm hq
  by_cases hlt : Q < op114_a2_v3 m + 2
  · exact absurd h2 (hb Q hlt)
  · omega

/-- **THE VALUATION BOUND UNDER THE SOCKET (A-TREE, CHART FORM).**  Under the socket, a chart `j` of a unit `u`
whose state has no digit 2 satisfies `j + 2 ≤ Q(u)`: its valuation is below the first socket trit minus one. -/
-- LABEL: NEW (op114_n01c_A_of_Q_chart)
theorem op114_n01c_chart_bound_of_socket (hsock : op114_n01c_socket) (u : Nat) (hu : 1 ≤ u) (hu3 : u % 3 ≠ 0)
    (j : Nat) (hq : hasTernaryTwo (op114_bx1_Z (u * 3 ^ j)) ≠ true) :
    j + 2 ≤ op114_n01c_Q u (hsock u hu hu3) := by
  by_cases hQ : op114_n01c_Q u (hsock u hu hu3) < j + 2
  · exact absurd (op114_n01c_A_of_Q_chart u (hsock u hu hu3) j hQ) hq
  · omega

/-- **DEATH FROM A SOCKET TRIT (INDEX FORM).**  An index `m ≥ 1` whose valuation reaches a socket trit `q` of its
unit (`q < v3 m + 2`) has a digit 2 in `Z_m`, at row `v3 m + q`. -/
-- LABEL: NEW (op114_n01c_unit + op114_n01c_death_row)
theorem op114_n01c_A_of_trit (m : Nat) (hm : 1 ≤ m) (q : Nat)
    (h2 : digit3 ((m / 3 ^ op114_a2_v3 m) * op114_b2_E q) q = 2) (hq : q < op114_a2_v3 m + 2) :
    digit3 (op114_bx1_Z m) (op114_a2_v3 m + q) = 2 := by
  obtain ⟨hm', hu1, hu3⟩ := op114_n01c_unit m hm
  have hum : (m / 3 ^ op114_a2_v3 m) * 3 ^ op114_a2_v3 m = m := by
    rw [Nat.mul_comm]
    exact hm'
  have hz := op114_n01c_death_row (m / 3 ^ op114_a2_v3 m) (op114_a2_v3 m) q (by omega) h2
  rw [hum] at hz
  exact hz

/-- The same with the first socket trit of the unit: `Z_m` is quiet below row `v3 m + Q` and dies AT that row. -/
-- LABEL: NEW (op114_n01c_unit + op114_n01c_death_row_first)
theorem op114_n01c_A_of_first_trit (m : Nat) (hm : 1 ≤ m) (Q : Nat)
    (hmin : ∀ q < Q, digit3 ((m / 3 ^ op114_a2_v3 m) * op114_b2_E q) q ≠ 2)
    (h2 : digit3 ((m / 3 ^ op114_a2_v3 m) * op114_b2_E Q) Q = 2) (hQ : Q < op114_a2_v3 m + 2) :
    sz2QuietBelow (op114_bx1_Z m) (op114_a2_v3 m + Q) ∧ digit3 (op114_bx1_Z m) (op114_a2_v3 m + Q) = 2 := by
  obtain ⟨hm', hu1, hu3⟩ := op114_n01c_unit m hm
  have hum : (m / 3 ^ op114_a2_v3 m) * 3 ^ op114_a2_v3 m = m := by
    rw [Nat.mul_comm]
    exact hm'
  have hz := op114_n01c_death_row_first (m / 3 ^ op114_a2_v3 m) (op114_a2_v3 m) Q (by omega) hmin h2
  rw [hum] at hz
  exact hz

/-- The target instance of the death from a socket trit: `4 ^ (3m)` has a ternary digit 2. -/
-- LABEL: NEW (op114_n01c_A_of_trit + hasTernaryTwo_of_digit + op114_bx1_has_two_zero_iff)
theorem op114_n01c_target_A_of_trit (m : Nat) (hm : 1 ≤ m) (q : Nat)
    (h2 : digit3 ((m / 3 ^ op114_a2_v3 m) * op114_b2_E q) q = 2) (hq : q < op114_a2_v3 m + 2) :
    hasTernaryTwo (4 ^ (3 * m)) = true :=
  (op114_bx1_has_two_zero_iff m).2
    (hasTernaryTwo_of_digit _ (op114_a2_v3 m + q) (op114_n01c_A_of_trit m hm q h2 hq))

/-- **THE VALUATION REDUCTION OF (A) UNDER THE SOCKET.**  Under the chart socket, (A) — every `Z_m` with `m ≥ 1`
has a digit 2 — is EQUIVALENT to the death of the remaining charts: for every unit `u`, every chart `j` with
`j + 2 ≤ Q(u)` (the first socket trit of `u`).  The charts above the socket trit are settled by the socket. -/
-- LABEL: NEW (op114_n01c_unit + op114_n01c_A_of_Q_chart)
theorem op114_n01c_A_reduction (hsock : op114_n01c_socket) :
    op114_bx1_A ↔ ∀ (u : Nat) (hu : 1 ≤ u) (hu3 : u % 3 ≠ 0) (j : Nat),
      j + 2 ≤ op114_n01c_Q u (hsock u hu hu3) → hasTernaryTwo (op114_bx1_Z (u * 3 ^ j)) = true := by
  constructor
  · intro hA u hu hu3 j _
    exact hA (u * 3 ^ j) (Nat.mul_pos (show 0 < u by omega) (Nat.pow_pos (by decide)))
  · intro h m hm
    obtain ⟨hm', hu1, hu3⟩ := op114_n01c_unit m hm
    have hum : (m / 3 ^ op114_a2_v3 m) * 3 ^ op114_a2_v3 m = m := by
      rw [Nat.mul_comm]
      exact hm'
    by_cases hj : op114_a2_v3 m + 2 ≤ op114_n01c_Q _ (hsock _ hu1 hu3)
    · have hz := h _ hu1 hu3 _ hj
      rw [hum] at hz
      exact hz
    · have hz := op114_n01c_A_of_Q_chart (m / 3 ^ op114_a2_v3 m) (hsock _ hu1 hu3) (op114_a2_v3 m) (by omega)
      rw [hum] at hz
      exact hz

/-! ## 5. The B-tree (the sheet `4 · Z`) — its zero rows and spine rows are `op114_n01d_rows_zero` and
`op114_n01d_spine_rows` of N01DBTreeZoneLaw (imported; the first version of this file restated them, see the
duplicate check, item 9) -/

/-- **THE DEATH ROW FROM THE B-SOCKET.**  A B-socket trit `q` of `u` below `j + 2` is a digit 2 of the sheet
`4 · Z_(u·3^j)` at row `j + q` (the socket form of the spine rows of the sheet). -/
-- LABEL: NEW (op114_n01d_spine_rows + op114_n01c_mul_trit)
theorem op114_n01c_B_death_row (u j q : Nat) (h : q < j + 2) (h2 : digit3 (4 * u * op114_b2_E q) q = 2) :
    digit3 (4 * op114_bx1_Z (u * 3 ^ j)) (j + q) = 2 := by
  rw [op114_n01d_spine_rows u j q h, op114_n01c_mul_trit (4 * u) j q h]
  exact h2

/-- The death row gives a digit 2, hence `hasTernaryTwo`. -/
-- LABEL: NEW (op114_n01c_B_death_row + hasTernaryTwo_of_digit)
theorem op114_n01c_B_has_two_of_trit (u j q : Nat) (h : q < j + 2) (h2 : digit3 (4 * u * op114_b2_E q) q = 2) :
    hasTernaryTwo (4 * op114_bx1_Z (u * 3 ^ j)) = true :=
  hasTernaryTwo_of_digit _ (j + q) (op114_n01c_B_death_row u j q h h2)

/-- The target instance: `4 ^ (3 · u · 3^j + 1)` has a ternary digit 2. -/
-- LABEL: NEW (op114_n01c_B_has_two_of_trit + op114_bx1_has_two_one_iff)
theorem op114_n01c_B_target_of_trit (u j q : Nat) (h : q < j + 2) (h2 : digit3 (4 * u * op114_b2_E q) q = 2) :
    hasTernaryTwo (4 ^ (3 * (u * 3 ^ j) + 1)) = true :=
  (op114_bx1_has_two_one_iff (u * 3 ^ j)).2 (op114_n01c_B_has_two_of_trit u j q h h2)

/-- **THE FIRST B-SOCKET TRIT IS THE DEATH ROW OF EVERY CHART ABOVE IT** (sheet form; the socket form of
`op114_n01d_death_row`: the hypotheses read the limit trits `q ↦ digit3 (4 · u · E_q) q`, which do not depend on
the chart `j`). -/
-- LABEL: NEW (op114_n01d_death_row + op114_n01c_mul_trit)
theorem op114_n01c_B_death_row_first (u j Q : Nat) (h : Q < j + 2)
    (hmin : ∀ q < Q, digit3 (4 * u * op114_b2_E q) q ≠ 2) (h2 : digit3 (4 * u * op114_b2_E Q) Q = 2) :
    sz2QuietBelow (4 * op114_bx1_Z (u * 3 ^ j)) (j + Q) ∧ digit3 (4 * op114_bx1_Z (u * 3 ^ j)) (j + Q) = 2 := by
  have hm : ∀ q < Q, digit3 (4 * u * op114_b2_E j) q ≠ 2 := by
    intro q hq
    rw [op114_n01c_mul_trit (4 * u) j q (by omega)]
    exact hmin q hq
  have h2' : digit3 (4 * u * op114_b2_E j) Q = 2 := by
    rw [op114_n01c_mul_trit (4 * u) j Q (by omega)]
    exact h2
  unfold sz2QuietBelow
  exact op114_n01d_death_row u j Q h hm h2'

/-- **THE VALUATION BOUND (B-TREE).**  If `4 · Z_m` has no digit 2 (`m ≥ 1`), then no B-socket trit of its unit
`u = m / 3^(v3 m)` lies below `v3 m + 2`. -/
-- LABEL: NEW (op114_n01c_unit + op114_n01c_B_has_two_of_trit)
theorem op114_n01c_B_valuation_bound (m : Nat) (hm : 1 ≤ m)
    (hq : hasTernaryTwo (4 * op114_bx1_Z m) ≠ true) :
    ∀ q < op114_a2_v3 m + 2, digit3 (4 * (m / 3 ^ op114_a2_v3 m) * op114_b2_E q) q ≠ 2 := by
  obtain ⟨hm', hu1, hu3⟩ := op114_n01c_unit m hm
  have hum : (m / 3 ^ op114_a2_v3 m) * 3 ^ op114_a2_v3 m = m := by
    rw [Nat.mul_comm]
    exact hm'
  intro q hq' h2
  apply hq
  have hz := op114_n01c_B_has_two_of_trit (m / 3 ^ op114_a2_v3 m) (op114_a2_v3 m) q (by omega) h2
  rw [hum] at hz
  exact hz

/-- **THE CONTRAPOSITIVE (B-TREE).**  If `m ≥ 1` and `4 · Z_m` has no digit 2, then every B-socket trit `Q` of its
unit satisfies `v3 m + 2 ≤ Q`. -/
-- LABEL: NEW (op114_n01c_B_valuation_bound)
theorem op114_n01c_B_counterexample_valuation (m : Nat) (hm : 1 ≤ m)
    (hq : hasTernaryTwo (4 * op114_bx1_Z m) ≠ true) (Q : Nat)
    (h2 : digit3 (4 * (m / 3 ^ op114_a2_v3 m) * op114_b2_E Q) Q = 2) :
    op114_a2_v3 m + 2 ≤ Q := by
  have hb := op114_n01c_B_valuation_bound m hm hq
  by_cases hlt : Q < op114_a2_v3 m + 2
  · exact absurd h2 (hb Q hlt)
  · omega

/-- **THE VALUATION BOUND UNDER THE B-SOCKET (CHART FORM).**  Under the B-socket, a chart `j` of a unit `u` whose
sheet has no digit 2 satisfies `j + 2 ≤ QB(u)`. -/
-- LABEL: NEW (op114_n01c_QB_spec + op114_n01c_B_has_two_of_trit)
theorem op114_n01c_B_chart_bound_of_socket (hsock : op114_n01c_socket_B) (u : Nat) (hu : 1 ≤ u) (hu3 : u % 3 ≠ 0)
    (j : Nat) (hq : hasTernaryTwo (4 * op114_bx1_Z (u * 3 ^ j)) ≠ true) :
    j + 2 ≤ op114_n01c_QB u (hsock u hu hu3) := by
  by_cases hQ : op114_n01c_QB u (hsock u hu hu3) < j + 2
  · exact absurd (op114_n01c_B_has_two_of_trit u j _ hQ (op114_n01c_QB_spec u (hsock u hu hu3)).1) hq
  · omega

/-- **THE VALUATION REDUCTION OF (B) UNDER THE B-SOCKET.**  Under the B-socket, (B) — every `4 · Z_m` with
`m ≥ 2` has a digit 2 — is EQUIVALENT to the death of the remaining charts: for every unit `u` and every chart `j`
with `j + 2 ≤ QB(u)`, except the paid exception `(u, j) = (1, 0)` (`4 · Z_1 = 28 = 1001_3`). -/
-- LABEL: NEW (op114_n01c_unit + op114_n01c_QB_spec + op114_n01c_B_has_two_of_trit)
theorem op114_n01c_B_reduction (hsock : op114_n01c_socket_B) :
    op114_bx1_B ↔ ∀ (u : Nat) (hu : 1 ≤ u) (hu3 : u % 3 ≠ 0) (j : Nat),
      ¬ (u = 1 ∧ j = 0) → j + 2 ≤ op114_n01c_QB u (hsock u hu hu3) →
      hasTernaryTwo (4 * op114_bx1_Z (u * 3 ^ j)) = true := by
  constructor
  · intro hB u hu hu3 j hex _
    refine hB (u * 3 ^ j) ?_
    have h3 : 1 ≤ 3 ^ j := by
      have h0 : 3 ^ 0 ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) (Nat.zero_le j)
      rw [Nat.pow_zero] at h0
      exact h0
    rcases Nat.lt_or_ge 1 u with h2 | h2
    · calc 2 ≤ u := h2
        _ = u * 1 := (Nat.mul_one u).symm
        _ ≤ u * 3 ^ j := Nat.mul_le_mul_left u h3
    · have hu1 : u = 1 := by omega
      have hj : j ≠ 0 := fun h0 => hex ⟨hu1, h0⟩
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
      have hp : (3 : Nat) ^ 1 ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) hj1
      rw [Nat.pow_one] at hp
      calc 2 ≤ 3 := by decide
        _ ≤ 3 ^ j := hp
        _ = u * 3 ^ j := by
            rw [hu1]
            exact (Nat.one_mul (3 ^ j)).symm
  · intro h m hm
    obtain ⟨hm', hu1, hu3⟩ := op114_n01c_unit m (by omega)
    have hum : (m / 3 ^ op114_a2_v3 m) * 3 ^ op114_a2_v3 m = m := by
      rw [Nat.mul_comm]
      exact hm'
    have hex : ¬ ((m / 3 ^ op114_a2_v3 m) = 1 ∧ op114_a2_v3 m = 0) := by
      intro hc
      obtain ⟨hr, hr'⟩ := hc
      rw [hr, hr'] at hum
      have hm1 : m = 1 := by
        rw [← hum]
        rfl
      omega
    by_cases hj : op114_a2_v3 m + 2 ≤ op114_n01c_QB _ (hsock _ hu1 hu3)
    · have hz := h _ hu1 hu3 _ hex hj
      rw [hum] at hz
      exact hz
    · have hz := op114_n01c_B_has_two_of_trit (m / 3 ^ op114_a2_v3 m) (op114_a2_v3 m)
        (op114_n01c_QB _ (hsock _ hu1 hu3)) (by omega) (op114_n01c_QB_spec _ (hsock _ hu1 hu3)).1
      rw [hum] at hz
      exact hz

#print axioms op114_n01c_E_trit
#print axioms op114_n01c_ustar_trit_zero
#print axioms op114_n01c_ustar_trit_one
#print axioms op114_n01c_mul_trit
#print axioms op114_n01c_trit_zero
#print axioms op114_n01c_trit_one
#print axioms op114_n01c_unit
#print axioms op114_n01c_Q_spec
#print axioms op114_n01c_Q_le
#print axioms op114_n01c_QB_spec
#print axioms op114_n01c_trit_shift
#print axioms op114_n01c_socket_imp_all
#print axioms op114_n01c_socket_iff_all
#print axioms op114_n01c_socket_trit_zero_of_mod
#print axioms op114_n01c_socket_trit_one_of_mod
#print axioms op114_n01c_death_row
#print axioms op114_n01c_has_two_of_trit
#print axioms op114_n01c_target_of_trit
#print axioms op114_n01c_socket_iff_death_rows
#print axioms op114_n01c_death_row_first
#print axioms op114_n01c_death_row_mod_two
#print axioms op114_n01c_death_row_mod_nine
#print axioms op114_n01c_A_of_Q_chart
#print axioms op114_n01c_death_row_of_Q
#print axioms op114_n01c_valuation_bound
#print axioms op114_n01c_counterexample_valuation
#print axioms op114_n01c_chart_bound_of_socket
#print axioms op114_n01c_A_of_trit
#print axioms op114_n01c_A_of_first_trit
#print axioms op114_n01c_target_A_of_trit
#print axioms op114_n01c_A_reduction
#print axioms op114_n01c_B_death_row
#print axioms op114_n01c_B_has_two_of_trit
#print axioms op114_n01c_B_target_of_trit
#print axioms op114_n01c_B_death_row_first
#print axioms op114_n01c_B_valuation_bound
#print axioms op114_n01c_B_counterexample_valuation
#print axioms op114_n01c_B_chart_bound_of_socket
#print axioms op114_n01c_B_reduction
