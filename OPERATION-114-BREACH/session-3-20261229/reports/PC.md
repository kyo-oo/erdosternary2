# Operation 114 — seat PC (Division C, infinite-family amplification, GST-only law builder) — wave 13

Seat directory: `operation-114/wave-13/PC/` (harness in `harness/`, probes in `scripts/`).
Deliverables: `gst-new/PROBESPC.lean`, `gst-new/PCDivisionCAmplificationLaw.lean` (855 lines, 49 theorems, 7 defs).
All mathematics is the repository's own (ErdosTernary2.lean, GSTBladeWave.lean, GSTClimbInfiniteFamily.lean,
GSTInfiniteFourPowerNavigation.lean, S4OdometerCutLaw.lean). No outside mathematics.

## 1. EXACT THEOREMS (every hypothesis named; names are those of the law file)

Vocabulary: `gstDigitS R p = R / 3^p % 3` (ErdosTernary2.lean L8993). Two new predicates on it:
`op114_pc_quiet_rowsS R K := ∀ p, p < R → gstDigitS (4^K) p ≠ 2` (rows 0..R-1 free of digit 2) and
`op114_pc_survivingS s a := op114_pc_quiet_rowsS (s+1) a` (the class a mod 3^s survives below row s+1).

A. UNIFORMITY (PROVED, `op114_pc_digit_periodicS`, `op114_pc_rows_below_levelS`): for all q, m, t and p ≤ q,
   `gstDigitS (4^(m + 3^q * t)) p = gstDigitS (4^m) p`. Ingredient: `GSTBladeWave.wave_digit_periodic` (L252).
B. ROW SHIFT (PROVED, `op114_pc_anchor_odometerS`): for all s, a, b,
   `gstDigitS (4^(a + 3^s * b)) (s+1) = (gstDigitS (4^a) (s+1) + b) % 3`. Ingredients: `op114_s4_odometer_law`
   (S4 L43), `op114_s4_trit_splitS` (S4 L59), A.
C. THE AMPLIFICATION LAW (PROVED, `op114_pc_amplificationS`): if `op114_pc_quiet_rowsS R a` and R ≤ s+1 then for
   EVERY b: `op114_pc_quiet_rowsS R (a + 3^s * b)` and, digit for digit, `gstDigitS (4^(a + 3^s*b)) p = gstDigitS (4^a) p`
   for all p < R. (`op114_pc_class_uniformityS`: below row s+n+1 the member a + 3^s·b depends only on b mod 3^n.)
D. THE CONVERSE / EXACT-TWO (PROVED): `op114_pc_quiet_lift_iffS`: for t < 3,
   `quiet_rowsS (s+2) (a + 3^s*t) ↔ quiet_rowsS (s+1) a ∧ gstDigitS (4^a) (s+1) + t ≠ 2`.
   `op114_pc_exactly_two_liftsS`: the anchor survives at level s iff among its three lifts exactly two survive at
   level s+1 (two named distinct survivors; every surviving lift is one of them). `op114_pc_no_lift_of_loud_anchorS`:
   a loud anchor has no surviving lift. `op114_pc_lift_countS`: the number of surviving trits is 2 if the anchor
   survives, else 0 (never 1, never 3).
E. THE COUNT (PROVED, `op114_pc_amplification_countS`): if `op114_pc_survivingS s a` then exactly 2^n classes
   β mod 3^n keep rows 0..s+n quiet: `((List.range (3^n)).filter (fun β => quietB (s+n+1) (a + 3^s*β))).length = 2^n`
   (membership `op114_pc_classes_memS`, length `op114_pc_classes_lengthS`, nodup `op114_pc_classes_nodupS`).
F. REPOSITORY FORM (PROVED, `op114_pc_quiet_rows_iff_noTernaryTwoS`):
   `op114_pc_quiet_rowsS R K ↔ noTernaryTwo (4^K % 3^R) = true`. Counterexample = `GSTClimbInfiniteFamily.CantorianPower K`
   (L390): `op114_pc_cantorian_iffS` (∀ R, quiet_rowsS R K), `op114_pc_cantorian_iff_no_twoS` (`noTernaryTwo (4^K) = true`),
   `op114_pc_target_iff_no_cantorianS` ((∀ K ≥ 5, noTernaryTwo (4^K) = false) ↔ ¬ ∃ K ≥ 5, CantorianPower K).
G. ONE COUNTEREXAMPLE FORCES THE FAMILY (PROVED, `op114_pc_cantorian_amplificationS`, `op114_pc_cantorian_branchS`): if
   CantorianPower K then for every s and b, rows 0..s of `4^(K + 3^s*b)` equal those of `4^K` and are quiet; and
   `op114_pc_survivingS s (K % 3^s)` at every level s. `op114_pc_cantorian_core_quietS`: if K = 3^s·core is Cantorian,
   the Navigation Constant `gstNavigationConstant s core` (L5102) has no digit 2 at any row.
H. SHARPNESS (PROVED): `op114_pc_prefix_is_maximalS`: for every a, s there is a trit b < 3 (the dead trit
   (5 − digit_{s+1}(4^a)) % 3) with `gstDigitS (4^(a + 3^s*b)) (s+1) = 2`; `op114_pc_quiet_prefix_maximalS`: for a quiet
   anchor that member is quiet in rows 0..s and loud at row s+1 — the shared prefix is maximal, the law cannot gain a row.
   `op114_pc_core_two_mod_three_loudS`: core ≡ 2 (mod 3) ⇒ digit_{s+1}(4^(3^s·core)) = 2 (s ≥ 1).
   `op114_pc_core_one_loud_next_scaleS`: digit_{s+2}(4^(3^s)) = 2 for s ≥ 1 (4^1 is quiet, 4^(3^s) is not).
   `op114_pc_unconditional_scale_familyS`: for all s, b, rows 0..s of `4^(3^s*b)` are quiet — with NO counterexample.
I. THE LAST STEP UNDER THE HAPPY CLIMB (PROVED, conditional on the named hypothesis
   `GSTInfiniteFourPowerNavigation.four_power_happy_climb`, L141): `op114_pc_climb_digit_above_prefixS` (rows 0..s quiet ⇒
   the digit 2 of 4^K, K ≥ 8, is at a row ≥ s+1), `op114_pc_climb_forbids_cantorianS` (no Cantorian K ≥ 8),
   `op114_pc_climb_no_two_falseS`, `op114_pc_climb_kills_family_above_prefixS` (every member ≥ 8 of the forced family of a
   counterexample has its digit 2 strictly above the shared prefix).

## 2. NEW CONSTRUCTION
The level-s family a + 3^s·b of an anchor a, its surviving classes β mod 3^n (`op114_pc_classesS`), the dead trit, and the
reading of a counterexample as a quiet Navigation core. The exact-two tree of the Command (lean-tree/quiet_tree.lean) is
re-derived inside the repository's vocabulary (gstDigitS, noTernaryTwo, CantorianPower) and generalized to every anchor.

## 3. DERIVATION
A: 4^(m + 3^q·t) with 3^q·t = 3^p·(3^(q−p)·t) is the blade wave's periodicity at sheet 0, row p. B: split b = 3(b/3) + b%3
(S4 L59), apply the odometer at level s to the trit b%3 and A at level s+1 to the base a + 3^(s+1)(b/3); (d + b%3)%3 = (d+b)%3.
C: p < R ≤ s+1 gives p ≤ s, then A. D: rows ≤ s of a lift are the anchor's rows (A); row s+1 is (d+t)%3 with d,t < 3, so
(d+t)%3 = 2 ↔ d + t = 2; the count by the three values of d (0,1,2 → dead trit 2,1,0). E: induction on n; the lift law at
level s+n with anchor a + 3^s·β (`op114_pc_lift_exponentS`: a + 3^s(β + t·3^n) = (a + 3^s·β) + 3^(s+n)·t); each surviving
class has exactly two lifts (D), classes are distinct (mod 3^n), so the lengths double. F: the truncated power has the digits
of 4^K below R (`op114_pc_truncated_digitS`, from Nat.mod_add_div / Nat.add_mul_div_left) and zero above; use
`noTernaryTwo_of_forall_digit` (GSTClimbInfiniteFamily L405) and `hasTernaryTwo_of_digit`, `has_two_imp_not_no_two` (L3414, L661).
G: K = K mod 3^s + 3^s (K/3^s) and A. H: B with the dead trit; for core ≡ 2 (mod 3) the anchor is 0 (rows of 4^0); for
core 1 use lte_identity (L371) 4^(3^s) = 1 + 3^(s+1)·c s, c s % 3 = 1 (L435), c s % 9 = 7 (L424): 4^(3^s)/3^(s+2) = c s / 3,
whose digit is 2. I: unfold the climb: HappyCell (carry4 (4^K) p) (digit3 (4^K) p) gives digit p = 2 with p ≥ 3.

## 4. MACHINE VERIFICATION
- Lean 4.33.0-rc2 core, harness technique (verbatim copies of the definitions + the ingredient statements as `axiom`
  stand-ins, seat directory only): `harness/harness_final.lean` = the law file with its import replaced by the header.
  Result: 0 errors, 0 `sorryAx`, 49 `#print axioms` (file `axioms_final.out`): every theorem depends only on
  propext / Quot.sound / Classical.choice (7 of the 49 theorems use choice, 1 uses no axioms at all) and on the
  ingredient stand-ins
  (wave_digit_periodic ×18, op114_s4_trit_splitS ×15, has_two_imp_not_no_two ×6, hasTernaryTwo_of_digit ×4,
  noTernaryTwo_of_forall_digit ×3, navigation_digit_is_power_digit, lte_identity, c_mod9, c_mod3, op114_s4_odometer_law).
  The law file itself contains no sorry/admit/axiom/native_decide/set_option (grep). NOT done: the compile-lane run of the
  real file (needs Mathlib); the `simp` calls (5 places, explicit lemma lists) are the only environment-sensitive spots.
- Exact integers (`python3 -I`, scripts/probe_pc.py, probe_pc2.py; outputs *.out): A: 28 000 digit identities, 0 violations
  (s ≤ 6, a < 40, b < 25). B: 7 000, 0 violations. D: 3 270 lifts (s ≤ 7, a < 3^min(s,5)+30), 0 violations; survivor-count
  histogram {0: 891, 2: 199, 1: 0, 3: 0}. C: 29 anchors, 5 800 members, 0 violations. E: 118 416 checks (anchors 0,1,4,13;
  R ≤ 9), class counts 2^(R−1−s) everywhere; quiet-tree sizes 2,4,…,512 for s = 1..9; anchor 4 at level 5: 1,2,4,8,16,32.
  H: dead trit 840 checks (a < 120, s ≤ 6), 0 violations; core ≡ 2 mod 3: 0 violations (cores 2..59, s ≤ 7); core 1:
  digit_{s+2}(4^(3^s)) = 2 for s = 1..12; c s % 9 = 7 for s = 1..6. G on the real Cantorian exponent K = 4: rows 0..s of
  4^(4 + 3^s·b) equal those of 4^4 for s ≤ 6, b < 100 (0 violations); members b = 1..9 at s = 5 die at rows 6..10.
  Climb content: every K in 8..3000 has a HappyCell (digit 2, carry 0 or 3) at a row ≥ 3 (0 exceptions); 664 of them also
  have one below row 3. Cantorian exponents K < 6000 (exact big-integer division): exactly 0, 1, 4.

## 5. COUNTEREXAMPLE SEARCH AGAINST MY OWN CLAIMS
- "The forced family is quiet beyond the shared prefix": FALSE and refuted by theorem H (the dead-trit member dies at
  row s+1) and by data (members of K = 4 at s = 5 die at rows 6..10).
- "A quiet three-free core stays quiet at the next scale": FALSE — 4^1 quiet, 4^3 = 2101_3 (theorem H, core 1); every
  core ≡ 2 (mod 3) is loud at every scale (theorem H). Data: first digit-2 rows of 4^(3^s·core) for core 1, 4, 13, 40, 121
  and s ≤ 7 are s+2, s+4 (s ≥ 3), s+3 (s ≥ 2), s+3 (s ≥ 2), s+3 (s ≥ 2) — the family with the same core never stays quiet.
- An earlier draft of the sharpness claim assumed digit_{s+1}(4^a) = 0 for the anchors 0, 1, 4 at every s ≥ 1; the data
  refuted it for a = 4 at s = 1 and s = 4 (digit 1), and the theorem was restated with the dead trit (no hypothesis).
- First draft of probe used an unbounded first-digit-2 search on the Cantorian exponents (infinite loop) — fixed with a cap.

## 6. WEAKEST REMAINING ASSUMPTION / PRECISE OBSTRUCTION
The low-end laws (odometer + periodicity) transfer quietness only of the rows at or below the scale. From one counterexample
K they force, at every scale s, the infinite family K + 3^s·b with the same quiet rows 0..s (theorem G) — and theorem H
shows this is exactly maximal. By theorem H (`op114_pc_unconditional_scale_familyS`) an infinite family quiet below every
row exists unconditionally (anchor 0), so the forced family carries no information beyond the single integer K on the
quiet branch. Hence the step "forced family ⇒ contradiction" is not a consequence of the low-end laws; by theorem F it is
the target itself (no Cantorian exponent ≥ 5). The repository hypothesis that completes the last step is
`GSTInfiniteFourPowerNavigation.four_power_happy_climb` (L141, unproved, "certified empirically at N = 1500"): with it,
theorem I gives that every member (≥ 8) of the family has its digit 2 strictly above the shared prefix and no Cantorian
exponent ≥ 8 exists (with the kernel base 5..500 this leaves exactly 0, 1, 4). The same step would follow from `hTailF`
(L18425: equivalent to the even conjecture — circular) or `FourPowerCreationMaster`; none of these is proved, and the
climb alone already implies the target, so the amplification adds no independent strength (confirms the OMEGA closure).

## 7. VERDICT: PARTIAL (STRONG as a law module; DEAD as an independent route).
The amplification law, its exact-two converse, the 2^n class count, the counterexample family and its sharpness are
proved in the repository's vocabulary (49 theorems, harness 0 errors); the universal amplification contradiction cannot
be reached from the low-end laws — the last step is the target, or the unproved happy climb.

## REPAIR (seat RC, 2026-12-30) — kernel-lane failures at L377 and L762
- **Failures (GitHub kernel lane log `download/operation-114/gst-new/PCDivisionCAmplificationLaw.lean.log`).**
  L377:8, inside `op114_pc_quiet_rows_zeroS`: `rw [Nat.div_eq_of_lt hlt]` looked for `1 / 3 ^ p` in the goal
  `4 ^ 0 / 3 ^ p % 3 ≠ 2`. L762:6, inside `op114_pc_rows_zero_aboveS`: the same rewrite against `4 ^ 0 / 3 ^ p % 3 = 0`.
  Because of the two errors the lane recorded `sorryAx` for 4 theorems: these two and their dependents
  `op114_pc_unconditional_scale_familyS` (L412) and `op114_pc_core_two_mod_three_loudS` (L791). Every other
  theorem passed on the lane.
- **Root cause (VERIFIED from sources; the lane environment itself is not reproducible here).** The lane compiles
  with Mathlib imported (ErdosTernary2.lean L33). Mathlib v4.33.0-rc2 supplies `Pow M ℕ` through
  `@[default_instance high] instance NPow.toPow [NPow M] : Pow M ℕ := ⟨fun x n ↦ NPow.npow n x⟩`
  (Mathlib/Algebra/Group/Defs.lean L506-508), so in that environment `4 ^ 0 : ℕ` is not an application of the
  core constant `Nat.pow`. `rw` finds its pattern by syntactic key matching plus `isDefEq` (`kabstract`,
  Lean/Meta/KAbstract.lean L49-55), and core's natural-number oracle only evaluates syntactic `Nat.pow a b`
  (Lean/Meta/WHNF.lean L1054-1068). Hence in the lane `4 ^ 0` is not identified with the literal `1`, while in
  core Lean alone (the harness) it is — which is why the harness passed and the lane failed. The seat PD lane log
  shows the same effect (`x % 3` not matched against the pattern `x % 3 ^ (0 + 1)`).
  The stand-ins were NOT the cause: all 21 stand-ins of the harness header are byte-exact (whitespace-normalized)
  copies of the real declarations (checker `wave-13/RC/check_standins.py`, output `wave-13/RC/standins_check.out`:
  21 checked, 21 exact, 0 differing; locations ErdosTernary2.lean L148/L195/L255/L371/L424/L435/L661/L3414/L5102/
  L8993/L12387, GSTCanonicalSevenAxisBridge.lean L22/L25, GSTU2DEventTransport.lean L11, GSTBladeWave.lean L252,
  GSTClimbInfiniteFamily.lean L390/L405, GSTInfiniteFourPowerNavigation.lean L141, S4OdometerCutLaw.lean L20/L43/L59).
- **Repair (in place; no statement changed, nothing deleted, no new tactic kinds).** Both proofs now use a purely
  syntactic chain, after the unchanged `unfold gstDigitS` and `hlt : (1:Nat) < 3^p := Nat.one_lt_pow (by omega) (by decide)`:
  `rw [Nat.pow_zero, Nat.div_eq_of_lt hlt, Nat.zero_mod]` — `4 ^ 0 → 1` (exactly the rewrite the lane already
  accepted at L25 of this file, `rw [Nat.pow_zero, Nat.div_one]`), then `1 / 3^p → 0` (the pattern now occurs
  syntactically), then `0 % 3 → 0`; the first proof ends with `decide` on `0 ≠ 2` (the form accepted at L374 on the
  lane), the second ends with `0 = 0`, closed by `rfl`. Diff against the pre-repair file: 2 tactic lines changed,
  3 comment lines added (`diff` recorded in wave-13/RC). The file still has 50 `theorem op114_pc_*` commands
  (the heading count "49" above is off by one), 50 `#print axioms`, and no sorry/admit/axiom/native_decide/set_option
  outside comments (grep).
- **Harness status.** `wave-13/PC/harness/harness_final.lean` = `harness_check.lean` (937 lines) = the harness header
  (byte-exact stand-ins, unchanged) followed by the repaired law file from its line 11 on. Compiled with core Lean
  4.33.0-rc2: **0 errors, 0 `sorryAx`, 50 `#print axioms`** (`check.out` = `axioms_final.out`; 7 theorems use
  Classical.choice, 1 uses no axioms). Pre-repair harness files are kept as `harness_final_pre_rc.lean`,
  `harness_check_pre_rc.lean`, `check_pre_rc.out`, `axioms_final_pre_rc.out`. Copy of the report before this
  section: `wave-13/RC/PC_before_repair.md`.
- **Residual risk, stated plainly.** This sandbox has no Mathlib, so the repaired file has not been compiled in the
  lane environment. Its two changed proofs rely on (a) `rw [Nat.pow_zero]` matching a `^ 0` term — the one rewrite of
  this kind already accepted by the lane in this very file (L25, L42) — and (b) syntactic matches afterwards.
  The harness cannot detect Mathlib-environment defeq effects; rule for later files: before a `rw`, make the goal
  syntactic (`Nat.pow_zero`, `Nat.pow_succ`, `Nat.add_comm` …) instead of relying on evaluation of `^`, `+` terms.
- **Verdict: REPAIRED (harness 0 errors); ready for recompilation on the kernel lane.**
