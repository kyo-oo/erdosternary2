# PA — Division A (nonlinear correction elimination), seat PA: FORCING LAWS (GST-only law builder)

Report path: operation-114/reports/PA.md. Seat directory: operation-114/wave-13/PA/.
Deliverables (in erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/):
`PROBESPA.lean` (probe file, compile lane), `PADivisionAForcingLaw.lean` (57 theorems + `#print axioms` each).
Repository mathematics only; every ingredient is a repository theorem with a line number below.

## Environment note (honest statement)

The task's pre-check said core Lean exists at `~/.elan/bin/lean`. It does not: no Lean toolchain, no elan, no
docker on this sandbox (`find / -name lean -perm -u+x` empty). I did NOT install anything under `$HOME`.
I downloaded the official release tarball of the repository's pinned toolchain (`leanprover/lean4:v4.33.0-rc2`,
the version in `lean-toolchain`) into a fresh `/tmp/pa-lean-dl` and extracted it into a fresh `/tmp/pa-lean`
(575 MB tarball, 2.9 GB extracted; `/tmp/pa-venv` holds only the `zstandard` module needed to unpack). The
binary used: `/tmp/pa-lean/lean-4.33.0-rc2-linux/bin/lean` (`lean --version` = 4.33.0-rc2). The repository
modules need Mathlib and were NOT built here; the deliverable file itself therefore still needs the CI lane.
Reproduce the harness check: `cat harness/header_harness.lean body.lean > harness/PADivisionAForcingLaw.harness.lean`
and run the binary above on it (1.8 s).

## 1. EXACT PROPOSED THEOREMS (all PROVED in the harness sense of §4; names are in `PADivisionAForcingLaw.lean`)

Repository predicates used (nothing new is defined except the theorem names `op114_pa_*`):
- "no physical 2": `CantorianPower K := ∀ p, 1 ≤ p → digit3 (4^K) p ≠ 2` (GSTClimbInfiniteFamily.lean L390);
  `noTernaryTwo n = true` (monolith L148); bounded rows: `noTernaryTwo (X % 3^(R+1)) = true` (§0 bridges).
- Navigation state `gstNavigationConstant s b = 4^(3^s·b)/3^(s+1)` (L5102); Ω∞ state `gstOmega s k m j` for the
  one-origin state `Nav(s, 1 + 3^k·m)` (L6870); `GSTOmegaInfiniteBadTrace s k m` (L7035); Ω packets
  `gstParadoxPast/Future` (L8279/L8276); complete bad-wave trace `GSTCompleteBadTrace` (L8484).

FORCING LAWS (quietness forces a configuration).
- FL1 `op114_pa_cantorian_complete_bad` : `CantorianPower (3^s * b) → GSTCompleteBadTrace (gstNavigationConstant s b)`
  (composition: S4 bridge L20 + `cantorian_no_two` L428 + `hasTernaryTwo_of_digit` L3414 + `has_two_imp_not_no_two` L661
  + `gst_complete_bad_of_no_navigation` L8495).
- FL2 `op114_pa_cantorian_omega_bad` : `1 ≤ s → CantorianPower (3^s * (1 + 3^k * m)) → GSTOmegaInfiniteBadTrace s k m`
  (`gst_omega_gate_zero_closes_parent` L6973, contrapositive). This is the repository's "nonlinear correction stream":
  the collision polynomial of the Ω∞ orbit is nonzero at every row.
- FL3 `op114_pa_cantorian_two_ceilings` : `CantorianPower K → (∀P, 24·(4^K % 3^P) + 5 ≤ 15·3^P) ∧ (∀P, … ≤ 21·3^P)
  ∧ (∀m, 4^K < 9^m → 8·4^K ≤ 7·(9^m − 1)) ∧ (∀P, 2·(4^K % 3^P) + 1 ≤ 3^P)` — the two ceilings of M6 law 5, sharpened.
- FL4 `op114_pa_quiet_past_packet_no22`, `op114_pa_quiet_past_packet_quiet`, `op114_pa_quiet_power_residue_of_origin_prefix`:
  a quiet Navigation state has a `22`-free, in fact quiet, Ω Past packet (`1 + Past = 1 + 3^(s+1)·(T % 3^K)`), and by S1
  the perfect-power residue `4^(3^s·(b % 3^K)) % 3^(s+1+K)` of the origin prefix is quiet (prefix stability of quietness).
  `op114_pa_quiet_future_packet`: the Future packet, in units of `3^(s+1+K)`, is the quiet suffix `T / 3^K`.
- FL5 `op114_pa_cantorian_forces_worldtrace_row_five` : `CantorianPower (1 + 3m) → digit3 (4 + 252·m + 15876·C(m,2)) 5 ≠ 2`
  (`wt_row_five_read`, GSTWorldtraceArithmetic.lean L229).
- Odometer × quiet (candidate (a)): `op114_pa_odometer_forces_lift`: `noTernaryTwo (4^(m + a·3^p)) = true →
  (digit_{p+1}(4^m) + a) % 3 ≠ 2` (S4 L43); `op114_pa_cut_forces_origin_trit`: quiet `Nav(s, a + 3^k·m)` →
  `(digit_k Nav(s,a) + m % 3) % 3 ≠ 2` (S4 L138); `op114_pa_cantorian_forces_core_trit`: `CantorianPower (3^a·core)
  → core % 3 ≠ 2` (S7 L131 + L123); `op114_pa_cantorian_no_gate_happy`.

CONFIGURATIONS FORBIDDEN BY NAMED GST LAWS (the principal question, affirmative part).
- F1 `op114_pa_cantorian_forbids_origin_two` : `1 ≤ s → 1 ≤ b → b % 3 = 2 → ¬ CantorianPower (3^s * b)`
  [`gst_origin_digit2_bad_impossible` L8519].
- F2 `op114_pa_cantorian_forbids_origin_one` : `2 ≤ s → ¬ CantorianPower (3^s * 1)` [`gst_origin_one_bad_impossible` L8531].
- F3 `op114_pa_cantorian_forbids_origin_four` : `1 ≤ s → ¬ CantorianPower (3^s * 4)`
  [`gst_residual_null_origin_one_bad_impossible_allS` L10653 through FL2].
- F4 `op114_pa_cantorian_forbids_second_trit` : `2 ≤ s → m % 9 = 4 → ¬ CantorianPower (3^s * (1 + 3*m))`, i.e. no Cantorian
  power with origin `≡ 13 (mod 27)` at level `s ≥ 2` [`gst_residual_null_second_trit_one_impossibleS` L10897 through FL2].
  Trit form `op114_pa_cantorian_second_trit_not_one`: under quietness the remaining origin `m` of a one-origin state
  cannot begin `1,1` (least significant trits first) at `s ≥ 2`.
- F5 `op114_pa_cantorian_forces_deeper_origin` : quiet one-origin state with `m ≡ 1 (mod 3)` forces `1 ≤ m / 3`
  [`gst_residual_null_bad_forces_deeper_originS` L10668].
- Each of F1–F4 also in digit form `∃ p, 1 ≤ p ∧ digit3 (4^(…)) p = 2` (`op114_pa_digit_two_of_*`).

CEILINGS OF THE NAMED GST LAWS ON THE FORCED CONFIGURATION (candidate (b)/(c)).
- `op114_pa_quiet_u_potential_bound` [`gst_bad_prefix_u_potential_boundS` L9458], `op114_pa_quiet_u_terminal_bound`
  [`gst_complete_bad_u_potential_terminal_boundS` L9506], `op114_pa_quiet_u_terminal_bound_seed_one` (the brief's
  `24·X + 15 ≤ 5·3^K`, L9525), `op114_pa_quiet_nine_power_bound` and `_suffix` [`gst_no22_nine_power_boundS` L12734,
  `gst_no22_div_three_powS` L12682].
- Sharpened by quietness: `op114_pa_quiet_carry_lt_three` (a quiet word never drives the affine carry to 3 — carry 3 needs
  a digit 2), hence `op114_pa_quiet_u_potential_bound_sharp`: `24·(X % 3^K) + q(D) ≤ 15·3^K` (repository constant: 21).
- `op114_pa_quiet_ceiling` (sharp, elementary): quiet `X < 3^K` ⇒ `2·X + 1 ≤ 3^K`; `op114_pa_quiet_ceiling_implies_u`
  and `op114_pa_quiet_ceiling_implies_no22`: the quiet ceiling implies both GST ceilings.

NON-FORBIDDENNESS (the negative half, PROVED).
- `op114_pa_quiet_navigation_states_exist`: `Nav(0,1) = 1`, `Nav(0,4) = 85 = 10011_3` are quiet Navigation states;
  `op114_pa_cantorian_one_and_four`: `CantorianPower 1 ∧ CantorianPower 4`;
  `op114_pa_forced_configuration_realized`: `Nav(0,4)` is simultaneously a complete bad-wave trace, a `22`-free word, a
  seeded bad trace for every seed, and witness-free; `op114_pa_ceilings_hold_on_quiet_power_four`: every ceiling holds on
  `4^4`. `op114_pa_bad_language_strictly_larger`: the bad-wave language accepts the ALT- digit-two cells (carry 1 or 2)
  that quietness excludes — the forced configuration is strictly larger than the quiet class.

## 2. NEW CONSTRUCTION / OPERATION

No new mathematical object is introduced. The new operation is the bridge from the physical predicate
`CantorianPower` to the two repository "bad" configurations (complete bad-wave trace, Ω∞ bad trace) and its
composition with the four residual-NULL / origin-descent laws of the monolith (L8519, L8531, L10653, L10897, L10668),
which were stated for the Ω∞ states and had not been read as statements about quiet powers. Also new: the observation
that the repository's "bad" ceilings (7/8 and 5/24 constants) are all implied by the sharp quiet ceiling, and the
sharpened U-constant 15 (from 21) for quiet words.

## 3. FULL DERIVATION / PROOF

Every theorem is a term-mode or short tactic composition of the cited repository theorems; the complete proofs are the
text of `PADivisionAForcingLaw.lean` (identical to `wave-13/PA/body.lean`). The logic of the principal chain:
1. `CantorianPower (3^s·b)` gives `noTernaryTwo (4^(3^s·b)) = true` (L428); a digit 2 at any row would give
   `hasTernaryTwo = true` (L3414) hence `noTernaryTwo = false` (L661); so no digit of `4^(3^s·b)` is 2.
2. By the S4 bridge (`gstDigitS (Nav s b) k = gstDigitS (4^(3^s·b)) (s+k+1)`) every digit of `Nav(s,b)` is ≠ 2.
3. A digit-two vertex is the only way to be a Navigation witness (`GSTNavigationWitness`, L5108), so the state is
   witness-free, hence a complete bad-wave trace (L8495): FL1.
4. For the one-origin state `Nav(s, 1+3^k m)` (`s ≥ 1`): if some Ω∞ gate polynomial vanished, `gst_omega_gate_zero_closes_parent`
   (L6973) would produce a witness; so the Ω∞ state is in the infinite bad orbit: FL2.
5. The residual-NULL laws state that this orbit is empty for `(s,1,1)` (`s ≥ 1`, L10653) and for `(s,1,m)` with
   `m ≡ 1 (mod 3)`, `(m/3) % 3 = 1` (`s ≥ 2`, L10897); the origin-descent laws state it for `Nav(s,b)`, `b ≡ 2 (mod 3)`
   (`s ≥ 1`, L8519) and `Nav(s,1)` (`s ≥ 2`, L8531). Composing with 4 gives F3, F4, F1, F2 as contradictions.
6. Ceilings: quiet ⇒ seeded bad trace for every seed (definition L9318) ⇒ L9458, L9506, L9525; quiet ⇒ `GSTNo22S`
   (definition L12669) ⇒ L12734 at every suffix (L12682). Sharpening: the affine carry recurrence (L9212) never reaches 3
   from a seed `< 3` when every digit is ≤ 1, so `q(carry) ≤ 15`.
7. Sharp quiet ceiling: induction on `K` on `X = 3·(X/3) + X % 3` with `X % 3 ∈ {0,1}` (digit shift L9042).
8. Non-forbiddenness: `4^1 = 11_3`, `4^4 = 100111_3` are Cantorian (`decide` on closed numerals, rows ≥ support are 0);
   FL1, FL3 and the ceilings instantiate on them.

## 4. MACHINE VERIFICATION

- Lean (core 4.33.0-rc2, harness): `harness/PADivisionAForcingLaw.harness.lean` = verbatim definitions (namespaces kept;
  `GSTOmegaState` trimmed to `parentCarry`, `parentDigit`; `Set {j | …}` and `Nat.choose` replaced by stand-ins with the same
  membership proposition / type) + 29 ingredient statements as `axiom` stand-ins + the law body verbatim.
  Result: **0 errors, 0 sorryAx, 0 warnings, 57 `#print axioms` lines**; every theorem depends only on ingredient stand-ins
  and the standard axioms `propext, Classical.choice, Quot.sound` (4 theorems depend on no axiom at all).
  The harness checks the composition proofs, not the ingredients (ingredients are repository theorems, kernel-checked on CI).
- NOT done: compiling `PADivisionAForcingLaw.lean` / `PROBESPA.lean` against the repository (needs Mathlib; CI lane).
  Residual risk for that lane: one `show` that relies on the definitional unfolding of `j ∈ GSTOmegaBadSet s k m`
  (Mathlib `Set` membership), and name resolution of the selective `open`s (all names were `grep`-verified; no `op114_pa_`
  name pre-exists in the clone).
- Exact-integer verification (`python3 -I scripts/verify_pa.py`, output `scripts/verify_pa.out`, 13 s; oracle
  `d_p(4^K) = pow(4,K,3^(p+1)) // 3^p % 3`):
  - Gate-row law (S7): 2800 checks (s = 0..6, core = 0..399), 0 mismatches; 1869 quiet-at-gate-row instances all with
    core % 3 ∈ {0,1}; 0 violations of "quiet ⇒ core % 3 ≠ 2".
  - Odometer (S4): 3600 digit checks (p = 0..7, m = 0..149, a < 3), 0 mismatches; 1200/1200 (p,m) pairs have exactly the
    lift `a = (2 − d) % 3` killed.
  - Navigation cut law + power-digit bridge: 96000 checks (s = 1..5, a < 80, k ≤ 3, m < 60), 0 mismatches.
  - `omegaCutWord a core = Nav(a,core)`: 300 checks, 0 mismatches. S1 Past-packet law: 960 checks, 0 mismatches.
    Ω∞ parent projection (digit and carry): 3240 checks, 0 mismatches.
  - No-22 ceiling on quiet words: all 4096 quiet words `< 3^12`, 9556 block checks, **0 violations**.
  - U-potential bound on quiet words: 40960 checks (all quiet `X < 3^10`, all seeds `D < 4`, `K ≤ 10`), **0 violations**;
    sharpened bound 40960 checks, 0 violations; terminal bound 4091 checks, 0 violations; carry 3 at depth ≥ 1: 0 instances.
    Max of `(24X + q(D))/3^K` over quiet `X` with `D + 4X < 3^K`: 5.0 (K = 2), → 4.0 as K grows.
  - Quiet words `< 3^14` (16384 words) violating terminal or no-22 ceiling: **0**.
  - Cantorian powers `K < 60`: exactly {0, 1, 4}; two-ceiling checks 129, 0 violations; the weaker hypothesis
    "no common two at a row ≥ 1" holds for 6 exponents `< 60`, 0 ceiling violations.
  - Bad-wave language vs quiet: words `< 3^10`: 1024 quiet, 6968 bad traces (seed 0) — strictly larger.
  - Worldtrace row 5: 2000 reads (m < 2000), 0 mismatches; 1330 instances with forced digit ≠ 2.
  - F3 (origin 4, `s = 1..6`): a witness (digit 2 with carry 0 or 3) exists at rows 10, 12, 11, 9, 10, 11.
  - F4 (origin ≡ 13 mod 27, `s = 2..5`, 60 origins each): 240/240 witnesses found, all at row `s + 3` (the NULL gate at
    Nav position 2).
  - Counterexample search against F1–F4: origins `b < 3000` whose power is quiet on rows `s+1..s+12`: 19, 23, 20, 25
    (s = 2..5); of these, **0** lie in a GST-forbidden class.

## 5. COUNTEREXAMPLE SEARCH AGAINST MY OWN ARGUMENT

- "Forced configuration is forbidden" — FALSE in general: `Nav(0,1)` and `Nav(0,4)` are quiet, realize the complete bad
  trace, the `22`-free language, the witness-free property and every ceiling (PROVED in Lean; 4^4 = 100111_3). Any GST
  law forbidding the forced configuration must therefore carry a level hypothesis (`s ≥ 1`, `s ≥ 2`), exactly as F1–F4 do.
- "GST ceilings forbid something for quiet words" — FALSE: 0 violations in 40960 + 4091 + 9556 checks; moreover
  `op114_pa_quiet_ceiling_implies_u/_no22` show the ceilings are consequences of the sharp quiet ceiling `2X + 1 ≤ 3^K`.
- "Quiet ⇒ bad trace" is strict: the bad-wave language accepts digit-2 cells with carry 1 or 2 (6968 vs 1024 words below
  3^10), so F1–F5 are the only places where GST laws actually bite, and only through their level hypotheses.

## 6. WEAKEST REMAINING ASSUMPTION / PRECISE OBSTRUCTION

The iteration asked for by the brief ("every cancellation generates a mandatory new constraint elsewhere; does it
terminate, amplify, or contradict?") runs as: quiet prefix at level `s` ⇒ Ω∞ bad trace at `(s,1,m)` ⇒ (L10668) the
remaining origin `m/3` is positive and (L10897) never begins `1,1` ⇒ the residual NULL step (L10419) regenerates the bad
trace at the smaller origin. The regeneration of the FULL bad trace at the deeper level is available in the monolith only
modulo the unproved bridge `GSTCanonicalResidualInfiniteSupportBridgeS` (L15941; M5 §C: "closes the residual face modulo
the bridge"). Hence: the constraint-generating iteration is PROVED for one step (F4, F5) and its base case (F3), and its
infinite descent is blocked exactly at the bridge hypothesis — the same obstruction as the repository's residual route.
The GST ceilings (candidate (b)/(c)) contribute nothing beyond quietness. Verdict on the principal question: YES for the
specific origin classes {2 mod 3 (s ≥ 1), 1 (s ≥ 2), 4 (s ≥ 1), 13 mod 27 (s ≥ 2)} and NO in general — the forced
configuration is realized by the quiet powers 4^1 and 4^4 and by 19–25 origins per level that are quiet on twelve rows.

## 7. VERDICT: PARTIAL

Strongest forcing laws built and harness-verified (57 theorems, 0 errors): quietness forces the complete bad-wave trace and
the Ω∞ bad trace, which named GST laws forbid for four origin classes; all GST ceilings are implied by the sharp quiet
ceiling, so they are not "forbidden configurations"; the descent iteration stops at the residual bridge hypothesis.

## Ingredients with lines

Monolith ErdosTernary2.lean: noTernaryTwo L148, hasTernaryTwo L195, hasTernaryTwo_of_digit L3414, has_two_imp_not_no_two
L661, GSTSpace L4759, gstCarry L4766, gstDigit L4769, gstSpaceAt L4778, GSTBadPair L4996, gstNavigationConstant L5102,
GSTNavigationWitness L5108, GSTOmegaState L6844, gstOmega L6870, GSTOmegaGatePolynomial L6939, gst_omega_parent_projection
L6925, gst_omega_gate_polynomial_zero_iff L6943, gst_omega_gate_zero_closes_parent L6973, GSTOmegaBadSet L7030,
GSTOmegaInfiniteBadTrace L7035, gst_omega_infiniteBadTrace_iff_seededAffine L7276, gstParadoxOrigin/Future/Past
L8274/L8276/L8279, GSTCompleteBadTrace L8484, gst_complete_bad_of_no_navigation L8495, gst_origin_digit2_bad_impossible
L8519, gst_origin_one_bad_impossible L8531, gstCarryS L8991, gstDigitS L8993, gstStepCarryS L8995, gstAffineMulCarryS
L8997, gst_seeded_affine_digit_shiftS L9042, gstAffineS_forward_exact_all L9212, GSTBadPairS L9318, gstHandwrittenUChargeS
L9381, gst_bad_prefix_u_potential_boundS L9458, gst_complete_bad_u_potential_terminal_boundS L9506,
gst_seed_one_complete_bad_u_boundS L9525, gst_prefix_one_omega_bad_u_potential_boundS L9579,
gst_prefix_one_omega_bad_u_terminal_boundS L9593, gst_residual_null_branch_reductionS L10419,
gst_residual_null_origin_one_bad_impossible_allS L10653, gst_residual_null_bad_forces_deeper_originS L10668,
gst_residual_null_second_trit_one_impossibleS L10897, GSTCanonicalResidualInfiniteSupportBridgeS L15941, GSTNo22S L12669,
gst_no22_of_seeded_badS L12673, gst_no22_div_three_powS L12682, gst_no22_nine_power_boundS L12734,
gst_seeded_bad_nine_power_boundS L12766.
Root files: GSTCanonicalSevenAxisBridge.lean digit3 L22, carry4 L25; GSTU2DEventTransport.lean HappyCell L11;
GSTClimbInfiniteFamily.lean noTernaryTwo_of_forall_digit L405, cantorian_no_two L428, CantorianPower L390;
GSTGraphV2OmegaWaveLaw.lean omegaCutWord L138, omega_cut_digit L187, omega_cut_happy_gate L228;
GSTGraphV2Production.lean residualGateRow L273; GSTGraphV2PerfectPowerBlockProbe.lean digit3_window L901;
GSTWorldtraceArithmetic.lean wt_row_five_read L229.
Law files: S1NavigationParadox.lean op114_s1_paradox_past_navigation_power_residueS L43; S4OdometerCutLaw.lean
op114_s4_digit3_eq_gstDigitS L14, op114_s4_navigation_digit_is_power_digit L20, op114_s4_odometer_law L43,
op114_s4_navigation_cut_law_via_odometerS L138; S7OmegaObservedDigitLaw.lean op114_s7_gate_row_eq_succ L123,
op114_s7_gate_row_cut_digit L131, op114_s7_gate_row_happy L146, op114_s7_window_prefix_nat L46.
Maps: M5 laws 5, 21 (ceiling compositions), M6 law 5 (two 7/8 ceilings), M7 F7 (window law).
