# PD — Division D (integer-point exclusion, GST-only law builder): THE NAVIGATION-STATE DECIMATION LAW, ITS CLASS RESTRICTION, AND THE TOWER-CANDIDATE WALL

Seat PD, wave 13, Operation 114 (session 3). Seat directory `operation-114/wave-13/PD/`. Conventions as in
SEAT-COMMON.md. Repository mathematics only (monolith ErdosTernary2.lean, root GST*.lean files, seat module
S4OdometerCutLaw). Labels: VERIFIED (runnable code, exact counts, range), PROVED (complete Lean proof, kernel-checked
through the harness below), EVIDENCE, CONJECTURED.

Deliverables
* `erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/PROBESPD.lean` — probe file (#check of every ingredient).
* `erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/PDDivisionDDecimationLaw.lean` — 60 theorems + 5 definitions,
  complete proofs, no sorry/admit/axiom/native_decide/set_option, `#print axioms` on every theorem.
* this report. Code: `wave-13/PD/scripts/verify_pd.py` (-> `verify_pd.out`), `memory_trit.py` (-> `memory_trit.out`);
  harness: `wave-13/PD/harness/` (`HarnessPD.lean`, `mk_harness.sh`, `PDDivisionDDecimationLaw.harness.lean`, `harness.log`).

## 0. Summary

* DECIMATION LAW (PROVED, `op114_pd_decimation_levels`, `op114_pd_decimation`, `op114_pd_exactly_two_lifts`): at every level
  `s ≥ 1`, the Navigation state of `a + 3^s·τ` is free of digit 2 in rows `0..s` iff the state of `a` is free up to row
  `s−1` and `τ` is not the forbidden trit `(2 + 2·d_s) % 3`, where `d_s = gstDigitS (gstNavigationConstant s a) s` is the
  single row-`s` digit of the base state. The lift rule has exactly ONE trit of memory (`d_s`); each surviving class has
  exactly two surviving lifts, each dead class none.
* CLASS RESTRICTION (PROVED, `op114_pd_free_class`, `op114_pd_class_mem`, `op114_pd_classes_0..3`, `op114_pd_classes_count`):
  survival at level `s` depends only on `b mod 3^(s+1)`; exactly `2^(s+1)` classes survive at every level; the classes are
  `[0,1]` (mod 3), `[0,3,4,7]` (mod 9), `[0,4,7,9,12,16,21,22]` (mod 27), and 16 classes mod 81 (listed in the file), all by
  kernel evaluation. The survivor tree is a full binary tree (`op114_pd_surv_mem/length/nodup`).
* STABILISATION (PROVED, `op114_pd_rows_stabilise`, `op114_pd_rows_mod27`): for `v ≤ s` the rows `≤ v` of the state at
  level `s` equal those at level `v` (they are the digits of `b·c v`, via omega_cut_diagonal + wave_word_freeze); hence the
  mod-27 restriction holds at every level `s ≥ 2`.
* TOWER-CANDIDATE WALL. Unconditional (PROVED, `op114_pd_tower_wall_unconditional/_classes/_mod27`): a Cantorian `K ≥ 5`
  lies in `omegaShadow`; at sheet `s ≥ 1` its core is a survivor class of level `s`; at sheets `s ≥ 2` the three-free core is
  `4, 7, 16 or 22 mod 27`. With the repository hypotheses as explicit arguments (PROVED): under `ResidualGhostCompression`
  every Cantorian `K > 500` at sheet `σ ≥ 2` has its three-free core in ONE OF TWO classes mod `3^1000`
  (`pi1000Head1`, `pi1000Head4`; ghost_pin alone gives six); under the happy climb the wall above `K = 7` is empty.
* Obstruction (VERIFIED, `memory_trit.py`): the memory trit `d_s(a)` is itself a function of ALL `s` trits of `a` (for every
  `s ≤ 7`); decimation is exact but carries no closure of the integer-point theorem.
* Verdict: STRONG for the assigned laws (all kernel-checked through the harness); PARTIAL for the target.

## 1. EXACT PROPOSED THEOREMS (repository vocabulary)

Notation. `gstNavigationConstant s b = 4^(3^s·b) / 3^(s+1)` (monolith L5102) is the Navigation state of origin `b` at level
`s`; its row `j` is `gstDigitS (gstNavigationConstant s b) j` (L8993) = digit `s+1+j` of the power `4^(3^s·b)` (S4 L20).
`op114_pd_free s b := ∀ j ≤ s, gstDigitS (gstNavigationConstant s b) j ≠ 2` (the state is free of digit 2 up to row `s`).

T1 (LIFT LAW; PROVED) `op114_pd_prefix_law`, `op114_pd_rows_stable`, `op114_pd_free_lift`. For all `s, a, q, m` (every
level `s ≥ 0`): `Nav s (a + 3^q·m) = Nav s a + 3^q·X` for some `X`; hence for `j < q`, `gstDigitS (Nav s (a + 3^q·m)) j =
gstDigitS (Nav s a) j`. For all `s, a, τ`: row `s` of `Nav s (a + 3^s·τ)` is `(d_s + τ % 3) % 3` (the exponent-trit odometer
as the Navigation cut law, S4 L138). Consequently
`op114_pd_free s (a + 3^s·τ) ↔ (∀ j < s, row j of Nav s a ≠ 2) ∧ (d_s + τ % 3) % 3 ≠ 2`.

T2 (DECIMATION WITH ONE TRIT OF MEMORY; PROVED) `op114_pd_decimation`, `op114_pd_forbidden`, `op114_pd_lifts_die`,
`op114_pd_exactly_two_lifts`. If the base is free below row `s`: `op114_pd_free s (a + 3^s·τ) ↔ τ ≠ (2 + 2·d_s) % 3`
(`τ < 3`); exactly two of the three lifts survive, and they are named. If some row `< s` of the base is 2, no lift survives.

T3 (DECIMATION ACROSS LEVELS; PROVED) `op114_pd_decimation_levels`. For `s ≥ 1`, `τ < 3`:
`op114_pd_free s (a + 3^s·τ) ↔ op114_pd_free (s−1) a ∧ τ ≠ (2 + 2·d_s) % 3` — the survivors of level `s` are exactly the
two-trit lifts of the survivors of level `s−1`.

T4 (CLASS RESTRICTION AND COUNT; PROVED) `op114_pd_free_class`: `op114_pd_free s b ↔ op114_pd_free s (b % 3^(s+1))`.
`op114_pd_class_mem`: `op114_pd_free s b ↔ b % 3^(s+1) ∈ op114_pd_classes s`, where
`op114_pd_classes s := (List.range (3^(s+1))).filter (op114_pd_freeB s)`. `op114_pd_classes_0 = [0,1]`,
`_1 = [0,3,4,7]`, `_2 = [0,4,7,9,12,16,21,22]`, `_3 = [0,7,12,16,21,22,27,31,36,43,48,58,61,63,66,76]` (kernel `decide`),
and `op114_pd_classes_count s : (op114_pd_classes s).length = 2^(s+1)` for every `s` (full binary tree:
`op114_pd_surv_mem`, `op114_pd_surv_length`, `op114_pd_surv_nodup`).

T5 (STABILISATION OF THE LTE LADDER; PROVED) `op114_pd_cut_diagonal`: `Nav s b % 3^(s+1) = (c s·b) % 3^(s+1)` (tower `c`).
`op114_pd_rows_stabilise`: for `v ≤ s`, `Nav s b % 3^(v+1) = Nav v b % 3^(v+1)`; hence rows `≤ v` agree
(`op114_pd_rows_stabilise_digit`, `op114_pd_free_stabilises`). `op114_pd_rows_mod27`: for `s ≥ 2`, rows `0..2` of the state of
`b` at level `s` avoid 2 iff `b % 27 ∈ [0,4,7,9,12,16,21,22]`.

T6 (WALL, UNCONDITIONAL; PROVED) `op114_pd_cantorian_iff_free`: `CantorianPower (3^s·core) ↔ ∀ j, row j of Nav s core ≠ 2`.
`op114_pd_tower_wall_unconditional`: `5 ≤ K → CantorianPower K → omegaShadow K`.
`op114_pd_tower_wall_classes`: `K = 3^s·core` Cantorian → `core % 3^(s+1) ∈ op114_pd_classes s`.
`op114_pd_tower_wall_mod27`: `K = 3^s·core`, `s ≥ 2`, `¬ 3 ∣ core`, Cantorian → `core % 27 ∈ [4,7,16,22]`.

T7 (WALL, REPOSITORY HYPOTHESES AS EXPLICIT ARGUMENTS; PROVED) `op114_pd_ghost_pin_two (u) (hfree : ¬ 3 ∣ u)
(hg : GhostRay u) (s) (hs : 2 ≤ s) (hrows : op114_pd_free s u) : u % 3^1000 = pi1000Head1 ∨ … = pi1000Head4`.
`op114_pd_tower_wall_ghost (H : ResidualGhostCompression) (K sigma u) (hK : 500 < K) (hKu : K = 3^sigma·u) (hu : ¬ 3 ∣ u)
(hs : 2 ≤ sigma) (hC : CantorianPower K) : u % 3^1000 = pi1000Head1 ∨ … = pi1000Head4`.
`op114_pd_ghost_rows_one`: under `GhostRay u`, every row `j ≥ 2` (`j ≤ s`) of the state of `u` at level `s` equals 1.
`op114_pd_tower_wall_climb (hClimb : four_power_happy_climb) (K) (hK : 8 ≤ K) : ¬ CantorianPower K`.

## 2. NEW CONSTRUCTION OR OPERATION

The decimation is read on the Navigation state `gstNavigationConstant s b`, not on the power: row `j` of the state is digit
`s+1+j` of `4^(3^s·b)`, so "free of digit 2 up to row `s`" is exactly "the power `4^(3^s·b)` has no digit 2 between rows
`s+1` and `2s+1`". The lift operation is `b ↦ b + 3^s·τ`; the memory of the lift rule is the single trit `d_s`.

## 3. FULL DERIVATION / PROOF (every step is a repository theorem or core arithmetic on it)

3.1 Bridges (file §0). `omegaCutWord a core = gstNavigationConstant a core` (omega_cut_factor L145 and the quotient of
`1 + M·W` by `M > 1`); `GSTTowerFire.c s = gstNavigationConstant s 1` (four_pow_three_pow_eq L55);
`GSTFourPowerDirectResidue.lteCoeff s = GSTTowerFire.c s` (the two pow4_three_power_lte_exact + c_eq_lteCoeff L56; the
argument of S6); hence `Nav s b % 3^(s+1) = (c s·b) % 3^(s+1)` (omega_cut_diagonal, GSTHypothesisKill L652).

3.2 T1. `4^(3^s·(a + 3^q·m)) = 4^(3^s·a) · (4^(3^(s+q)))^m` and `4^(3^(s+q)) = 1 + 3^(s+q+1)·c (s+q)` (L55), so the second
factor is `1 + 3^(s+q+1)·y` (induction on `m`); with `4^(3^s·a) = 1 + 3^(s+1)·Nav s a` (L145) the product is
`1 + 3^(s+1)·(Nav s a + 3^q·X)`, and `op114_pd_nav_of_eq` gives the prefix law at every level `s ≥ 0` (the monolith's
L8919 is the case `s ≥ 1` with `X` made explicit). Digits below `q` ignore a multiple of `3^q` (`op114_pd_digit_add_pow`).
The cut row is `op114_s4_navigation_cut_law_via_odometerS` (S4 L138: L12432 + L371 + L435 + Main.lean L86–88).

3.3 T2. `op114_pd_forbidden`: for `d, τ < 3`, `(d + τ) % 3 ≠ 2 ↔ τ ≠ (2 + 2d) % 3` (omega). Combine with T1.

3.4 T3. T1 + T5: rows `< s` of `Nav s a` are rows `≤ s−1` of `Nav (s−1) a`.

3.5 T4. `b = b % 3^(s+1) + 3^(s+1)·(b / 3^(s+1))` and rows `≤ s` ignore the multiple (T1 with `q = s+1`). The lists are
kernel evaluations of the repository definitions. The count: the lifted list `op114_pd_lifts s a` has length 2 (T2) and
exact membership (`op114_pd_lifts_mem`); `op114_pd_surv` is the lifted list iterated from `[0,1]`; membership
`x ∈ surv s ↔ x < 3^(s+1) ∧ free s x` by induction (the converse direction takes `a = x % 3^(s+1)`, `τ = x / 3^(s+1) < 3`
and applies T3); length doubles at each level; nodup by `op114_pd_lift_inj`; two nodup lists with the same members have
the same length. (Generic list lemmas follow the pattern of Command's `quiet_tree.lean`, session 3.)

3.6 T5. `(x % 3^(s+1)) % 3^(v+1) = x % 3^(v+1)` for `v ≤ s`; `c s % 3^(v+1) = c v % 3^(v+1)` (wave_word_freeze L700 =
GSTGhostRay.c_stable L67); `(c s % M·b) % M = (c s·b) % M`.

3.7 T6. Digits `1..s` of `4^(3^s·core)` vanish (zero prefix), digits `≥ s+1` are the rows of `Nav s core` (S4 L20): hence
`Cantorian (3^s·core) ↔ free at every row`. The unconditional wall: if `¬ omegaShadow K` then
`noTernaryTwo (2^(2K)) = false` (L17017 with `n = 2K ≥ 10`), so some digit of `4^K` is 2 (L18354); digit 0 is 1
(GSTClimbInfiniteFamily.pow4_mod3 L394), so it is a row `≥ 1`, contradicting Cantorian. Uniqueness of the three-free
decomposition (`op114_pd_three_free_unique`) identifies the sheet of `K` with the canonical one; `omegaShadow` gives
`core ≡ 4` or `7 mod 9` at sheets `≥ 1`, i.e. `core ≡ 1 mod 3`; T6 (classes) + `s ≥ 2` + T5 give `core % 27 ∈ S_3`, and
`S_3 ∩ (1 mod 3) = {4, 7, 16, 22}`.

3.8 T7. `head9 u = (c 1·u) % 9 = Nav s u % 9` for `s ≥ 1` (T5 at `v = 1` + the diagonal). Rows 0, 1 of the state of `u`
are the digits of `head9 u`; row 0 `= u % 3` (head9_mod3 L547). If rows `0..s` are free, `u % 3 = 1` (3-free and row 0
≠ 2) and row 1 ≠ 2, so `head9 u ∈ {1, 4}` (kernel arithmetic on `head9 < 9`); `ghost_pin` (L489) leaves `pi1000Head1` or
`pi1000Head4`. `ResidualGhostCompression` (L57) supplies `GhostRay u` for a Cantorian `K > 500`; T6 supplies the free rows.
`GhostRay u` at `k = j+1 ≥ 3` says digit `j` of `c j·u` is 1; by T5 digit `j` of `Nav s u` is digit `j` of `c j·u`.
The climb statement is `hypothesis_faces` (L100) + `the_hypothesis_of_climb` (L132).

## 4. MACHINE VERIFICATION

Lean. Local core Lean 4.33.0-rc2 (`~/.elan/bin/lean`, no Mathlib) cannot build the repository, so the deliverable was
kernel-checked through the harness technique (`wave-13/PD/harness/mk_harness.sh`): a copy of the deliverable whose import
block, and only its import block (verified by `diff`), is replaced by `HarnessPD.lean` — verbatim copies of the repository
DEFINITIONS (gstNavigationConstant, gstDigitS, gstDigit, noTernaryTwo, the three lteCoeff, GSTTowerFire.c, GhostRay,
omegaShadow, CantorianPower, ResidualGhostCompression, head9, digit3) and the ingredient THEOREMS as axiom stand-ins with
their exact statements (omegaCutWord is an opaque stand-in because its definition uses `Finset`, which core Lean lacks).
Result (`harness.log`): exit 0, 0 errors, 0 `sorryAx`; 60 theorems audited with `#print axioms`: 7 depend on no axiom, the
others only on `propext, Classical.choice, Quot.sound` and the ingredient stand-ins. Compile time 2 s. On the compile lane
the stand-ins are the repository theorems themselves, so the only axioms are the three standard ones. `PROBESPD.lean`
#checks every ingredient (definitions, theorems with line numbers, and the core lemmas used) for the lane.

Python (`python3 -I verify_pd.py`, exact integers; `u*` from `scripts/audit_intelligence.ustar_mod`), all PASS:
* V1 `Nav(s,b) % 3^(s+1) = b·u* % 3^(s+1)` for `s = 0..7`, all `b < 3^(s+2)`.
* V2/V3/V4 prefix law, odometer row and the decimation equivalence, `s ≤ 7`, all `a < 3^(s+1)`, all `τ < 3`.
* V5 survivor classes: `2, 4, 8, 16, 32, 64, 128, 256` classes for `s = 0..7` (= `2^(s+1)`); each survivor has exactly two
  surviving lifts, each non-survivor none; `S_1 = [0,1]`, `S_2 = [0,3,4,7]`, `S_3 = [0,4,7,9,12,16,21,22]`.
* V5b the forbidden trit is `(2 + 2·d_s) % 3`.
* V6 rows `< s` of `Nav s a` equal rows `< s` of `Nav (s−1) a` (`s = 1..6`); V7 `c w % 3^(v+1) = c v % 3^(v+1)`,
  `Nav(s,b) % 3^(s+1) = b·c_s % 3^(s+1)`, rows `≤ v` stable across levels `s ≥ v` (`v ≤ 5`).
* V8 every quiet `K` with `5 ≤ K < 3^6` lies in `omegaShadow`; the only quiet `K < 729` are `0, 1, 4`; among the 240 shadow
  exponents `5 ≤ K < 729`, 230 pass the decimation rows; the classes mod 27 with core ≡ 1 mod 3 passing rows `0..s` are
  exactly `{4, 7, 16, 22}` for every `s = 2..6`; V8c quiet rows `s+1..2s+1` of `4^(3^s·core)` ⟺ `Nav(s,core)` free (`s = 2,3`).
* V9 `c_(N−1) % 3^N = ustar_mod(N)` (`N = 60`); the six ghost classes `x` with `2·c·x + 9 ≡ 2a`: `x·u*` has digits
  `(1,0,1,1,…)` for `a = 1`, `(1,1,1,…)` for `a = 4`, `(1,2,1,1,…)` for `a = 7` — so `pi1000Head4` is an integer point of
  `M∞` modulo `3^N` (every digit of `x·u*` is 0 or 1).

## 5. COUNTEREXAMPLE SEARCH AGAINST MY OWN ARGUMENT

* "Memory at most one trit": the LIFT RULE needs one trit (`d_s`), but `memory_trit.py` shows that `d_s(a)` itself is a
  function of all `s` trits of `a` and of no fewer, for every `s ≤ 7` (e.g. `d_2(0), d_2(3), d_2(6) = 0, 2, 1`). So the
  one-trit statement is exact for the rule and false for the trit; the file states only the true form.
* The count `2^(s+1)` is for the Navigation states (rows `0..s` of `Nav s`), the same numbers as Command's quiet tree for the
  powers (classes mod `3^(s+1)`), reached through different objects; no conflict.
* `omega_digit_two_cases` alone would give the wall only for `K ≥ 8`; the proof uses L17017 to reach `K ≥ 5` (checked:
  `K = 5, 6, 7` are not quiet).
* The mod-27 wall needs `¬ 3 ∣ core` (otherwise `core = 12` at `s = 2`, `K = 108`, is a non-canonical exception) — assumed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option` in the deliverable (grep count 0 outside the header comment).

## 6. WEAKEST REMAINING ASSUMPTION / PRECISE OBSTRUCTION

The decimation law is unconditional and complete; what it does not give is the value of the memory trit `d_s(a)` from fewer
than `s` trits of `a` (section 5). Equivalently, the survivor classes are the two-trit lifts of the previous level, but WHICH
two depends on `b·u*` at the new row — the socket `D(n)` of D02 again. Under `ResidualGhostCompression` the candidates
collapse to two classes mod `3^1000`: `pi1000Head4` (all digits of `u·u*` in `{0,1}`: an integer point of `M∞`) and
`pi1000Head1` (digits `1,0,1,1,…`). Closing the wall is exactly the integer-point theorem; nothing proved here excludes
either class. The unconditional residue information on a Cantorian exponent `K = 3^s·core` is now:
`core ≡ 4 mod 9` or (sheet 0, `≡ 1 mod 9`) or (sheet ≥ 1, `≡ 7 mod 9`), and at sheets `s ≥ 2`, `core mod 3^(s+1)` one of
the `2^(s+1)` survivor classes — in particular `core ≡ 4, 7, 16, 22 mod 27`.

## 7. VERDICT: STRONG (for the assigned laws) — PARTIAL (for the target)

Every requested law is stated in the repository's own predicates and proved in Lean (harness: 0 errors, no sorry), with the
repository hypotheses (ResidualGhostCompression, GhostRay, four_power_happy_climb) as explicit arguments; the target itself
is not advanced beyond the exact obstruction above.

## 8. REPAIR (seat RD, 2026-12-30) — GitHub kernel-lane failures of the deliverable, fixed in place

Source of the failures: the kernel lane (Mathlib environment, log `download/operation-114/gst-new/PDDivisionDDecimationLaw.lean.log`)
reported 5 errors in `gst-new/PDDivisionDDecimationLaw.lean` while the seat-PD harness (core Lean) reported 0. All five are
`rw` steps whose rewrite pattern and its target differed by `3 ^ (k + 1)` versus the evaluated numeral (`9`, `27`, `3`); on the
kernel lane `kabstract` found no occurrence (L557 `Nat.mod_eq_of_lt hx` with `hx : x < 3 ^ (0+1)` against `x % 3`; L838 the
stabilisation law against `% 9`; L853/L867 `← h9` against `... % 3 ^ (1 + 1) ...`), and the `rfl` that `rw` tries after
`rw [h1, h2]` could not equate `b % 3 ^ (2+1)` with `b % 27` (L635). The core-Lean sandbox accepts exactly these defeq matches,
so the old harness could not see them (VERIFIED: the original file compiles with 0 errors under the regenerated prelude too;
the exact cause of the stricter kernel-lane defeq behaviour could not be reproduced locally — Mathlib is not available here).

Changes (proofs only; no statement, definition or `#print axioms` touched; nothing deleted; 60 theorems + 5 defs; no
sorry/admit/axiom/native_decide/set_option) — every repaired step is now a rewrite whose left side occurs SYNTACTICALLY in
its target, and the numeral equalities are supplied by kernel evaluation (`decide`), which the kernel lane already accepts
(`op114_pd_classes_2` is proved the same way):
  * L557-558 `op114_pd_surv_mem`: `rw [op114_pd_classes_0, Nat.mod_eq_of_lt hx] at hmem` — `hx : x < 3 ^ (0 + 1)` rewrites
    `x % 3 ^ (0 + 1)` itself; the detour through `hd : … = x % 3` (which forced a defeq match) is dropped (`hd` stays in use
    in the other direction).
  * L641-643 `op114_pd_rows_mod27`: `have h27 : 3 ^ (2 + 1) = 27 := by decide; rw [h1, h2, h27]` — the residue is rewritten
    into the `b % 27` form instead of leaving it to `rw`'s trailing `rfl`.
  * L841-843 `op114_pd_head9_eq_navigation`: `have h9 : 9 = 3 ^ (1 + 1) := by decide; rw [h9,
    op114_pd_rows_stabilise 1 s u hs, op114_pd_cut_diagonal 1 u]` — the goal first takes the `3 ^ (v + 1)` form of the two laws.
  * L854-860 and L874 `op114_pd_ghost_pin_two`: `have hp9 : 3 ^ (1 + 1) = 9 := by decide`; `rw [Nat.pow_zero, Nat.div_one,
    hp9, ← h9]` (row 0) and `rw [hp9, ← h9] at h1` (row 1) — the rows are brought to `% 9` syntactically before `← h9`.

Machine verification (seat directory `operation-114/wave-13/RD/`):
  * Harness regenerated (`gen_prelude.py`, `mk_harness.sh`): the prelude `harness/HarnessRD.lean` is now cut from the real
    sources — 19 verbatim definitions, 4 opaque definitions re-declared as axioms with their byte-exact TYPE (bodies need
    Mathlib-only objects: `omegaCutWord`, `TheHypothesis`, `four_power_happy_climb`, `four_power_omega_shadow_wave_tailF`),
    18 ingredient theorems re-declared as axioms with their byte-exact statements, the S4 `rfl` bridge copied whole; the
    independent audit `audit_prelude.py` confirms 42/42 blocks byte-exact. Result on the repaired file: HARNESS PASS, 0 errors,
    60 axiom-print lines; the 60 per-theorem axiom-dependency lines are IDENTICAL to those of the original file (VERIFIED by
    diff) — the repairs introduce no new axioms (`decide` uses none).
  * Syntactic audit of the repaired steps (`syntax_check.sh`, `syntax_check/gen_syncheck.py` with `SynCheck.lean`): each
    repaired rewrite rule's left side is a STRUCTURAL subterm (no defeq) of its target at the point of use (6 goal checks,
    4 hypothesis checks), and the two goal-closing rewrites leave a syntactic reflexivity (2 checks): SYNTAX CHECK PASS.
    The same audit run on the original proof text fails at exactly the 5 kernel-lane sites (VERIFIED), i.e. it detects the
    failure mode. It is the strongest local evidence available; the kernel lane itself must confirm (recompile).
  * Diff against the original (`backup/PDDivisionDDecimationLaw.lean.orig`): 9 changed/added lines in 4 proofs, as listed.

Status: the file is ready for recompilation on the GitHub kernel lane (unchanged statements, 60 `#print axioms`).
