# PE — The Worldtrace witness law: quietness up to row R and the exact new precision of the witness

Seat PE, Division E (Worldtrace and MahlerSharp), Operation 114, session 3, wave 13.
Clone `erdos-clone` (read-only). Exact-integer engine: `operation-114/wave-13/PE/scripts/verify_pe.py`
(`python3 -I`, < 1 min) -> `verify_pe.out` in the same directory. sha256 (first 16 hex): engine
`7b53abce4feec48f8`, body `b1903c55317e9b4ec`, deliverable `ab5a18ba3eb0c6daa`.

**One-line result.** PROVED in Lean (40 theorems, core harness 0 errors, no sorry/axiom): the Worldtrace
witness `W_s(v)` of the trunk-branch core `v = 4^T * u` is the automatic factor `3^(s+3)` (no quietness
needed; sharp) times a row factor whose precision is EXACTLY the run of rows `s+3, s+4, …` of `4^(T + 3^s u)`
reading digit 1 — for every depth `n <= s-1`, and with no depth limit on the dust chart.  Quietness
enters only by restricting each row to `{0, 1}`; it does NOT produce precision: `4^567` is quiet through
row 20 while its witness has zero new precision (Lean-decided instance: `K = 63`).

---

## 1. Exact proposed theorems (PROVED; Lean names as in `PEDivisionEWorldtraceLaw.lean`)

Notation: `digit3 x p = x / 3^p % 3` (GSTCanonicalSevenAxisBridge.lean L22); `c s = (4^(3^s) - 1)/3^(s+1)`
(GSTTowerFire.lean L50); `A(u) = (7u) mod 9`; `W_s(u) = 2u(4^(3^s) - 1) - (6A(u) - 27) 3^s`
(GSTWorldtraceMahlerRelativePrecision.lean L35); `quietTo K R : ∀ r <= R, digit3 (4^K) r ≠ 2` (new def).

**Automatic part (no quietness hypothesis).**
- T1 `op114_pe_witness_row_form`: for every `u` and `s >= 1`, `W_s(u) = 3^(s+3) * (2 * (u * c s / 9) + 1)`.
- T2 `op114_pe_witness_automatic`: `3^(s+3) | W_s(u)` for every `u`, `s >= 1`.
- T3 `op114_pe_automatic_split`: `3^(s+3) = 3^(s+1) * 9`, and the repository baseline `3^(s+1) | W_s(u)`
  (`worldtraceWitness_baseline`).
- T4 `op114_pe_automatic_floor_sharp`: `3^5 | W_2(2)` and `¬ 3^6 | W_2(2)` (`W_2(2) = 1048545 = 3^5 * 43`, closed numerals).

**New part (precision is a row read).**
- T5 `op114_pe_witness_precision`: for every core `v`, `s >= 1`, `n`: `3^(s+3+n) | W_s(v)  ↔  ∀ i < n, digit3 (v * c s) (i+2) = 1`.
- T6 `op114_pe_prefaced_tower_read`: for `k <= s`, `4^T < 3^(s+1)`: `digit3 (4^(T + 3^s u)) (s+1+k) = digit3 (4^T * u * c s) k`
  (rows `s+1 .. 2s+1` of the power are rows `0 .. s` of the Worldtrace product; `pair_read_formula` is `k = 2`, `tower_digit_read` is `T = 0`).
- **T7 THE WORLDTRACE WITNESS LAW `op114_pe_worldtrace_witness_law`**: for `s >= 1`, `n + 1 <= s`, `4^T < 3^(s+1)`, `K = T + 3^s u`:
  `3^(s+3+n) | W_s(4^T * u)  ↔  ∀ i < n, digit3 (4^K) (s + 3 + i) = 1`.
- T8 `op114_pe_witness_row_dichotomy` (`s >= 2`, row `s+3` not a digit two): either row `s+3` reads 1 and `3^(s+4) | W_s(v)`,
  or row `s+3` reads 0 and `¬ 3^(s+4) | W_s(v)`.
- T9 `op114_pe_quiet_precision_exact`: `K` quiet up to row `s+4+n`, `n + 3 <= s`:
  (`3^(s+4+n) | W_s(v)` and `¬ 3^(s+5+n) | W_s(v)`) ↔ (rows `s+3 .. s+3+n` all read 1 and row `s+4+n` reads 0).

**Witness rows (fire laws) and multiple witnesses.**
- T10 `op114_pe_witness_row_kill` (`s >= 3`): `18 <= (4^T u 16) % 27` → row `s+3` is a digit 2 and `¬ 3^(s+4) | W_s(v)`;
  T11 `op114_pe_witness_row_quiet_iff`: row `s+3 ≠ 2 ↔ (4^T u 16) % 27 < 18`; T12 `op114_pe_witness_row_kills`: the kill through `no22_of_digit_two`.
- T13 `op114_pe_pair_read_agrees` (`s >= 5`): `pair_read_fire_general` (`j = s-1`) and T6 name the same digit of the same row.
- **T14 `op114_pe_double_witness_row`** (`s >= 3`): `72 <= (4^T u 16) % 81` → rows `s+3` AND `s+4` are both digits 2.
- T15 `op114_pe_two_sheets_two_witness_rows`: one exponent read on two sheets `s1 ≠ s2`, both in the kill zone → digit 2 at two different rows `s1+3`, `s2+3`.
- T16 `op114_pe_dust_witness_law` (unlimited window): `3^(4+n) | W_1(4 H m) ↔ rows 4 .. 3+n of 4^(1+3m) read 1`, every `n`, `H m = (64^m - 1)/63`.

**Quietness through the repository's own laws.**
- T17 `op114_pe_quiet_row_two`: quiet to row 2 → `4^K % 27 < 18` (`digit3_row_two_of_residue`).
- T18 `op114_pe_quiet_row_eight`: `K = 1+3m` quiet to row 8 → row 8 of the quartic blade is not 2 (`wt_row_eight_read`).
- T19 `op114_pe_quiet_dust_family` / T20 `op114_pe_quiet_exponent_family`: `K = 3^s core` (`3 ∤ core`) quiet to row `max (s+2) 2` →
  `core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 <= s ∧ core % 9 = 7)` — the family clause of the one-lane case map, from its three fire laws alone.
- T21 `op114_pe_quiet_does_not_force_precision` (closed numerals, kernel-decided): `4^63` has no digit 2 in rows 0..9, row 5 reads 0,
  `3^5 | W_2(7)`, `¬ 3^6 | W_2(7)`.

(40 theorems in total; the remaining 19 are the gluing lemmas T1–T21 are composed of.)

## 2. New construction or operation

- **The row factor** `2 * (x / 9) + 1` of the Worldtrace product `x = u * c s`: the whole new precision of `W_s(u)` beyond `3^(s+3)` is
  `v_3(2 * (x/9) + 1)`, and `3^n | 2(x/9)+1 ↔ digits 2 .. n+1 of x are ones` (T5).  Proof that the automatic part is `3^(s+3)`, not `3^(s+1)`:
  for `s >= 1`, `c s ≡ 7 mod 9` (GSTTowerFire L121) so `x ≡ 7u ≡ A(u) (mod 9)`, hence `2x - 2A(u) + 9 = 9 (2 (x/9) + 1)`.
- **The trunk-branch core** `v = 4^T * u` of the chart `K = T + 3^s u`, and the prefaced tower read T6 (the exact top split of
  `pair_read_formula`/`top_split` at every row `k <= s`, not only `k = 2`).
- The row-bounded quietness predicate `quietTo K R` (CantorianPower is `R = ∞`).

## 3. Full derivation / proof

1. `worldtraceWitness_factor` (L75): `W_s(u) = 3^(s+1) (2u c s - 2A(u) + 9)`.  With `x = u c s`, `x % 9 = A(u)` (T-glue `op114_pe_head_is_product_residue`,
   from `c_mod9`), so `x = 9 (x/9) + A(u)` and `2x - 2A(u) + 9 = 9 (2(x/9) + 1)`: T1.  T2, T3, T4 follow.
2. `op114_pe_row_factor_precision` (induction on `n`): `3 | 2y+1 ↔ y % 3 = 1`, and then `2y + 1 = 3 (2 (y/3) + 1)`; digits shift by `digit3 (y/3) i = digit3 y (i+1)`.
   Applied to `y = x/9`: T5.  Cancellation of the automatic factor (`op114_pe_dvd_cancel_pow`): `3^(k+n) | 3^k F ↔ 3^n | F`.
3. T6: `4^(T + 3^s u) = 4^T (1 + 3^(s+1) c s)^u`; `one_add_pow_three_term` (L88) gives `(1+X)^u = 1 + uX + C(u,2) X^2 + X^3 R`; every term beyond the
   linear one carries an extra `3^(s+1)`; `prefaced_digit` (GSTTowerFire L159) with the preface `4^T < 3^(s+1)` gives row `s+1+k` = row `k` of
   `(4^T u c s + 3^(s+1) * Y)`, and `Y`'s multiple vanishes mod `3^(k+1)` because `k+1 <= s+1` (`digit3_eq_of_mod_next`).
4. T7 = T5 + T6 (`i + 2 <= s`).  T8, T9 are T7 at `n = 1, 2` with the quietness dichotomy `digit ∈ {0,1}`.
5. T10–T13: T6 at `k = 2`, `pair_residue_mod27` (`c s ≡ 16 mod 27`), `digit3_row_two_of_residue`.  T14: T6 at `k = 2, 3` with `c_mod81` (`s >= 3`):
   `x % 81 >= 72` forces `x / 9 % 3 = 2` and `x / 27 % 3 = 2`.
6. T16: `wt_rebase` and `64^m = 1 + 63 H m` (S5 L33) give `4^(1+3m) = 4 + 3^2 (4 H m * c 1)` exactly (`c 1 = 7`), so `prefaced_digit` applies at every `k`.
7. T17–T20: contrapositives of `digit3_row_two_of_residue`, `wt_row_eight_read`, `one_lane_fire_of_mod3_two`, `one_lane_fire_of_tower_mod9_one`, `one_lane_row2_fire`.

All proofs are complete compositions of repository theorems plus core arithmetic (omega, decide on closed numerals).

## 4. Machine verification

- **Lean**: `operation-114/wave-13/PE/harness/PEDivisionEWorldtraceLaw.harness.lean` (= `header_harness.lean` + `body.lean`, built by `build.sh`):
  core Lean 4.33.0-rc2, verbatim definitions (`digit3`, `c`, `worldtraceHead`, `worldtraceWitness`, `noTernaryTwo`, `op114_s5_wtTail`) and 20 ingredient
  statements as axiom stand-ins.  Result: **0 errors, 0 warnings**, 40 theorems, 41 `#print axioms` (40 theorems + the definition).  Beyond the stand-ins,
  the proofs depend only on `propext, Quot.sound, Classical.choice` (the last one is introduced by `omega` on divisibility goals); `op114_pe_c_one`
  and the closed-numeral facts of T21 are kernel-decided.  The deliverable `gst-new/PEDivisionEWorldtraceLaw.lean` (= `header_real.lean` + the same body)
  imports the real modules and has no sorry/admit/axiom/native_decide/set_option; it needs the Mathlib build (CI lane), like PA's.  `gst-new/PROBESPE.lean`
  is the probe file (`#check` of all 25 ingredients and 41 new names).
- **Exact integers** (`verify_pe.py`, oracle `pow(4,K,3^(p+1)) // 3^p % 3`):
  T1 1800 cases (u < 300, s = 1..6); T2 1800; T5 20000 (x < 20000); T6 10620 (s = 1..7, all T with 4^T < 3^(s+1), u < 60, k <= s);
  T7 3705 (s = 2..6, u < 40, n <= s-1); T8 561 (ones 307, zeros 254); T10 1298; T14 1547 (184 double witnesses); T16 1194 (m < 200, n < 6);
  quiet-window cores 665 checked, 77 quiet, of which 38 have new precision exactly 0.  Sharpness: `v_3(W_s(2)) = s+3` for s = 2..6.

## 5. Counterexample search against my own argument

- **"Quietness implies stronger relative precision" is FALSE, and the law shows exactly why.**  New precision = the run of digit-1 rows from `s+3`;
  quietness only says each row is `0` or `1`.  `K = 63 = 3^2 * 7`: `4^63` quiet in rows 0..9, row 5 = 0, `v_3(W_2(7)) = 5 = s+3` (T21, Lean-decided).
  `K = 567 = 3^4 * 7`: quiet in rows 0..20, `v_3(W_4(7)) = 7 = s+3`.  Whole core class `u ≡ 22 (mod 27)` (16 cases `s = 2..5`, `u ∈ {22, 49, 76, 103}`): `u c s ≡ 1 (mod 27)` for all `s >= 2`, so row
  `s+3` reads 0 and the new precision is 0 at every sheet.  38 of the 77 quiet-window cores have new precision 0.
- **The window `n <= s-1` in T7 is tight**: at row `2s+2` the quadratic storey of the exact top split enters; e.g. `T = 1, u = 5, s = 3`: row 8 of the power is 0 while
  digit 4 of the product is 2.  (Only the dust chart T16 is exact at all rows.)
- **T8 needs `s >= 2`**: an `s >= 1` slip was caught by the Lean harness (the law at `n = 1` needs `n + 1 <= s`).
- **"Two different witnesses at the same row" is vacuous across decompositions**: for fixed `s` the hypothesis `4^T < 3^(s+1)` forces `T = K mod 3^s` to be tiny,
  so the decomposition is unique; two witnesses for one digit exist only as two routes to it (T13: the repository's `pair_read_fire_general` and the prefaced read;
  likewise the trunk-four branch family of S5).  T14/T15 give two DIFFERENT rows.
- Nothing in the law touches the target: it is a statement about `4^K`'s rows and one integer witness.

## 6. Weakest remaining assumption / precise obstruction

To get "quiet up to row R ⇒ new precision >= n" one would need rows `s+3 .. s+2+n` of `4^(T + 3^s u)` to read 1 — an all-ones condition, not a quietness
condition.  The obstruction is exactly the E-LOCK / E02 no-go: `v_3(W_s(u)) - (s+3)` is the run of ones from row 2 of `u * u*` (a property of the core alone),
and quietness constrains the same digits only to `{0, 1}`.  The remaining assumption would be "every quiet power reads 1 at row `s+3`", refuted by `K = 63`.

## 7. Verdict

**PARTIAL (strong exact law, no progress toward the target).**  The Worldtrace witness's automatic part is `3^(s+3)` (sharp) and its new precision is exactly the
run of digit-1 rows of the power from `s+3` — a complete, Lean-proved tie between quietness up to row R and the witness — but quietness alone forces no new precision.

Artifacts: `operation-114/wave-13/PE/` (`harness/`, `scripts/verify_pe.py`, `scripts/verify_pe.out`, `PEDivisionEWorldtraceLaw.lean`, `PROBESPE.lean`);
deliverables copied to `erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/PEDivisionEWorldtraceLaw.lean` and `PROBESPE.lean`.
No other file was modified.
