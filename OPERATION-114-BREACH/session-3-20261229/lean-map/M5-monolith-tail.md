# M5 — Lean map of the monolith tail (ErdosTernary2.lean L10001–18527), GSTTactic.lean, Main.lean, modules/, ErdosTernary2/

Repository vocabulary only. Every name and line number below is copied from the source (clone, branch astra/operation-114-session3).
Per-chunk notes with one line per declaration: `notes-10001-10500.md` … `notes-18001-18527.md` (17 files) and `tail-names.txt` (430 rows: line, kind, name) in this directory.
Scripts: `comments.py` (block-comment scan), `evidence.py`, `evidence2.py` (exact-integer evidence, run with `python3 -I`).

## 0. COVERAGE AND COUNTS (VERIFIED by script)
- READ line by line: ErdosTernary2.lean L10001–18527 in 17 consecutive chunks (10001–10500 … 17501–18000, 18001–18527); no range skipped.
- READ in full: GSTTactic.lean (160 lines), Main.lean (285 lines), ErdosTernary2/Basic.lean (56 lines), modules/0007_Challenge.lean, modules/0008_Solution.lean, modules/README.md, modules/0044_workbench_GREEN_PROVENANCE.md;
  declaration lists of modules/0030_GSTTactic.lean and the four workbench files 0046–0049 (SolOmegaAK, SolOmegaOccurrence, SolOmegaSurgery, SolOriginDescent); the five docs (0034–0038, 752–1384 lines each) by headings only.
  NOT read: the binary payloads (0014–0026 .gz.b64 / parts), handoff bundle/zip (0040, 0041), scripts/workflows (0001–0003, 0009–0013, 0016), 0039, 0045.
- Tail counts (script over M1's index, lines ≥ 10001): 430 declarations = 348 theorems, 76 defs, 2 structures, 1 inductive, 1 class, 0 instances, 0 axiom declarations (the two word hits at L15459, L16247 are prose inside doc comments), 0 `sorry`, 0 `admit`, 0 `native_decide`.
- Block comments in the tail: 52, ALL doc comments (`/-!` or `/- … -/` prose); 0 commented-out proof blocks. 35 live `#print axioms` commands at L18493–18527.
- Input hypotheses (unproved Props consumed as binders) in the tail: `hTailF`, `hTailE`, `hTail5`, `hTail4`, `hTail3`, `hTail2`, `hTail` (Ω-route, L17043–18349), `hShadow`, `hClosed` (L17003, L17017, L18243, L18261),
  `hClimb` (L16894–16996), `hMaster` (L16875, L16886), `hbridge : GSTCanonicalResidualInfiniteSupportBridgeS` (L15952, L15965), `hConj` (L18443). Vocabulary: "roof" occurs 0 times as a word (16 hits are the substring of "proof");
  "Worldtrace" 0 times in the monolith (it lives in GSTWorldtraceArithmetic.lean and Main.lean); "Paradox" once (L12071 `paradoxEnergy` field of GSTGraphV2OverlayS).

## A. INDEX OF THE TAIL (by attached block; full per-declaration tables in the notes files)
| lines | attached block (BEGIN/END ATTACHED markers) | declarations | content |
|---|---|---|---|
| 10004–10102 | InformationRegenerationScratch (ends 10103) | 8 thm | relative affine regeneration (L10004, L10013, L10021); seeded bad trace regenerates (L10064); seed after regeneration (L10076, L10083, L10091, L10098) |
| 10113–10335 | PrefixOneOriginPhaseRecursionScratch | 2 def, 13 thm | `GSTHardPrefixOneTailS` L10113 := z t + 4^(3^t) * Q (t+1) n; `GSTCanonicalBlockS` L10117 := 4^(3^t); recursions L10121, L10136, L10164; residues L10185 (origin-one → digit 0), L10199 (origin-two → digit 1); quotients L10217, L10236; badness regenerates L10261, L10283; fixed point L10308; binary fixed L10318 |
| 10354–10468 | ResidualNullBranchReductionScratch | 2 def, 9 thm | Nav is a canonical origin-energy map (L10354); `gstCanonicalPrefixOffsetS` L10360 := c t / 3; unit prefix L10363; offset ≡ 2 mod 3 (L10373); tail = hard tail (L10387, rfl); child recurrence L10395; **one residual NULL step** L10419 |
| 10484–10680 | ResidualNullTerminalScratch | 1 def, 12 thm | 4^(3^s) ≡ 1 mod 81 (L10484); Nav s 4 % 243 = 226 (L10496); `gstResidualNullTerminalS` L10530 := (Nav s 4 − 1)/9; % 27 = 25 (L10534); gates L10555 (pos 2, s ≥ 4), L10582 (s=1, pos 6), L10588 (s=2, pos 7), L10594 (s=3, pos 5), all levels L10601; terminal equality L10619; **bad impossible at n = 1** L10653; NULL forces deeper origin L10668 |
| 10694–10821 | NavigationResidueCutScratch | 8 thm | block ≡ 1 mod 9 / mod 3 (L10694, L10710); Q t 4 % 9 = 1 (L10726); Q s 13 % 27 = 19 (L10755); class b ≡ 13 mod 27 (L10789); **residue 19 = NULL gate at position 2** L10805 |
| 10838–10953 | ResidualNullPrefixFourCutScratch | 4 thm | Nav s 4 % 27 = 10 (L10838); Nav s (4+9u) % 27 = 19 for u ≡ 1 mod 3 (L10855); second trit one impossible (L10897); second trit 0 or 2 (L10941) |
| 10979–11106 | CanonicalOriginCutIntersectionScratch | 6 thm | carry at cut k depends only on prefix (L10979); multiplier ≡ 1 mod 3 (L11009); **Nav s m % 3 = m % 3 for all m** L11017; digit at cut = prefix digit + origin trit (L11037); witness constructor L11065; bad forbids cut shift L11096 |
| 11127–11297 | PurePowerBadAxisScratch | 11 thm | pure-power axis 3*D*(z+A*T)+(1+D) = A*E (L11127, L11138, L11152); prefix-one recurrence L11171; energy square L11183; prefix stripping L11204, L11217; child/parent energy state L11236, L11257, L11281 |
| 11315–11492 | OmegaSpacetimeScratch | 2 def, 10 thm | child gate embeds (L11315); phase-two boundary gate L11339; three-phase orbit L11380; `gstOmegaPressureEnergyS` L11403, `gstOmegaPressureTransferS` L11406; split/bound L11410, L11433; L11449; two above energy L11461; no unbounded twos L11481 (vacuous hypothesis: every Nat has finitely many ternary digits) |
| 11506–11749 | HandwrittenOmegaOperatorScratch | 11 def, 14 thm | transfer/future/past L11506, L11596, L11599; budget = perfect power L11541; energy split L11602; simultaneous transfer L11645; origin trit L11656; U factor conservation L11697–11743 |
| 11769–11902 | HandwrittenOmegaOriginCommutingSquareScratch | 5 thm | one-trit recurrence L11769; **Past of Nav = origin-prefix image** L11789; power fingerprint L11800; commuting step L11856; two axes same energy L11893 |
| 11917–12007 | RetainedOffsetUStateScratch | 3 thm | retained-offset step L11917; strict descent L11988; residual NULL state shape L11994 |
| 12031–12233 | GSTGraphV2Scratch | 1 inductive, 1 structure, 4 def, 13 thm | `GSTSpaceV2S`, `GSTSevenAxisVertexV2S`, `GSTGraphV2OverlayS`; residue-12 parent gate L12076–12123; micro outputs L12132–12160; seeded happy ⟺ common two L12176; bad ⟺ no common two L12199; local five-rotation L12216, L12222 |
| 12247–12370 | GSTResidueSpacetimeScratch | 2 def, 6 thm | prefixed residue tower; **digit two = +2 jump** L12288; double jump L12321, L12336, L12344, L12359 |
| 12387–12450 | GSTExponentLiftScratch | 4 thm | **exponent-trit odometer law** L12393, L12415, L12432 |
| 12464–12555 | CarryWordScratch | 2 def, 6 thm | strip quotient/carry as base-4 word L12464–12547 |
| 12564 | InformationCarryWordBridgeScratch | 1 thm | shared information = carry word (L12564) |
| 12669–12774 | BadLanguageMagnitudeScratch | 1 def, 5 thm | `GSTNo22S`; no-22 from bad (L12673); **8*X ≤ 7*(9^m − 1)** L12734, L12766 |
| 12788–12883 | PurePowerTailReductionScratch | 1 def, 4 thm | high bad trace; child/parent iff L12793, L12812; descent iff transfer L12833; strip input residue L12855 |
| 12896–12992 | StripConservationScratch | 2 def, 6 thm | wide carry for arbitrary multiplier; conservation L12962 |
| 13005–13153 | GSTGraphV2FluxScratch | 6 def, 9 thm | cell mass; SURVIVE/CREATE/DESTROY masses L13020, L13031, L13042; mass ×4 mod 11 (L13097); BIG2 species L13110–13135 |
| 13168–13229 | GSTGraphV2BlockScratch | 2 thm | block step L13168; block echo L13198 |
| 13243–13472 | PurePowerResidueGraphScratch | 1 def, 10 thm | residue tower; strip carry = power carry L13282; rectangle = shared carrier L13336, L13367; block channel L13384; conservation L13419; bad forbids sector L13435 |
| 13500–13602 | PhaseCycleInformationScratch | 5 thm | seeded commuting square L13500; phases 01/12/20 L13519, L13535, L13557; offsets inside L13579 |
| 13611–13677 | InformationLocalizationScratch | 4 thm | suffix/localization L13611–13656 |
| 13686–13792 | InformationFluxScratch | 3 thm | horizontal coordinate L13686; left/right endpoints L13719, L13760 |
| 13800–14002 | InformationForcing + Iteration | 1 def, 9 thm | `gstOutputDigitS`; regeneration L13809, L13835; localized gate forcing L13861; two endpoints L13944; coupled package L13967; gate realisation L13994 |
| 14016–14060 | FiniteSupportScratch | 2 def, 4 thm | no natural has infinite ternary support L14048; contradiction consumer L14056 |
| 14068–14172 | LastGateTrapScratch | 1 def, 5 thm | `GSTSeededHappyS`; last gate L14074, L14127; suffix after last gate is bad L14149 |
| 14191 | CanonicalTrapScratch | 1 thm | two-boundary trap L14191 |
| 14266–14498 | HandwrittenBigNOmega + SixUniverse | 11 def, 15 thm | x2/base-3 bridge (events 0,1,3,5,7,8; 6 absent); event balance 7d+3a; 6^k universe; 455 = 5·7·13 |
| 14534–14649 | HandwrittenKernelV2Scratch | 10 def, 10 thm | six-state rotate; kernel denominators 6−m; micro masses |
| 14665–14728 | PhysicalSixBridgeGateScratch | 1 def, 5 thm | Happy ⟺ micro pair (4,2) or (5,5) L14689, L14703 |
| 14764–14953 | HandwrittenBig1PathProjectorScratch | 3 def, 9 thm | BIG1-clear path forces all BIG2 (L14789); code 6^K − 1 (L14845); two-layer chord 35 |
| 14990–15158 | PrefixOneTwoDigitChordScratch | 1 def, 7 thm | `GSTPhysicalTwoDigitBig1ClearS`; right chord forces GST+ L15017; clear ⟺ carry 3 (L15074); not clear = NULL (L15090); **dichotomy** L15122 |
| 15183–15304 | PrefixOneRightChordLastGateScratch | 5 thm | hand-off at the child gate L15223; seed 3 ⟺ clear (L15274) |
| 15323–15672 | CanonicalPhaseCrossingSurgeryScratch | 4 def, 5 thm | crossing interface; trap Props; phase energies; crossing failure traps L15378; physical trap L15484; certificate L15605 |
| 15696–15761 | PrefixOneTerminalZScratch | 5 thm | strip prefix one: digit/carry shift; happy iff seed-one gate |
| 15792–15920 | CanonicalOriginTritForcingScratch | 3 thm | residual trit exact L15792; bad forbids trit shift L15801; good BIG2 prefix forces trit ≠ 0 L15901 |
| 15941–15977 | CanonicalResidualInfiniteSupportBridge | 1 def, 2 thm | **bridge hypothesis** L15941; consumers L15952, L15965 |
| 16005–16160 | RightChordCanonicalGateScratch | 1 def, 6 thm | scoped projector; high quarter L16079; plus trap L16108 |
| 16192–16360 | CanonicalRightChordTrapScratch | 2 def, 5 thm | right-chord trap L16228, constructed L16248, forgotten L16320, physical L16331 |
| 16388–16488 | HandwrittenSignedKernelFluxScratch | 7 def, 6 thm | signed kernel 2·7/(J−6): (J−6)·K2 = 14 (L16445); telescope L16471; decomposition L16482 |
| 16505–16713 | HandwrittenBigNBinaryFactorScratch | 2 def, 9 thm (2 private) | event word values; space charge; binary factorisation of the shared carrier L16601 |
| 16719–16745 | BIG-N adapters | 2 thm | seed-3 endpoint L16719; horizon L16736 |
| 16758–16996 | climb route | 2 def, 10 thm | Step-6 packet L16758; adapters L16860–16908; `GSTPowerTwoWave` L16914; `GSTTwoWaveBadTrace` L16921; **even universal (hClimb)** L16963 |
| 17003–17062 | Ω-route core | 3 thm | even universal omega (hShadow) L17003; **unconditional except shadow** L17017; tail → wave L17043 |
| 17076–18238 | weakening chain | 14 thm | tail2/tail3/tail4/tail5/tailE/**tailF** → wave; closed forms; receipts (iff) |
| 18243–18349 | final theorems | 8 thm | shadow/closed/tail/tail2/tail3/tail4/tail5/tailE/**of_tailF** L18344 |
| 18354–18491 | witness, identity, crowns | 8 thm | `no_two_false_digit_witness`; **terminal identity** L18425; crown of even conjecture L18443; reverse L18452; chokeholds L18466, L18480 |

## B. THE INPUT HYPOTHESES (exact text)
B1. The terminal theorem (L18344–18349), copied:
```
theorem erdos_ternary_2_universal_of_tailF
    (hTailF : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF)
    (n : Nat) (hn : 9 ≤ n) :
    noTernaryTwo (2^n) = false :=
  erdos_ternary_2_universal_shadow
    (four_power_omega_shadow_wave_of_tailF hTailF) n hn
```
The same binder `(hTailF : GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF)` is the only hypothesis of L18142, L18222, L18230, L18235, L18345, L18453, L18467, L18481.
B2. What `TailF` is (not in the monolith; defined in the root file GSTGraphV2OmegaWaveLaw.lean):
```
L3015 def four_power_omega_shadow_wave_tailF : Prop :=
L3016   ∀ K : Nat, 500 < K → omegaShadowTailF K → ∃ p : Nat, digit3 (4^K) p = 2
L2998 def omegaShadowTailF (K : Nat) : Prop :=
L2999   ∃ s core : Nat, K = 3^s * core ∧ ¬ 3 ∣ core ∧
L3000     (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7)) ∧
L3001     ((omegaCutWord s core) % 3^(s+2) < 2 * 3^(s+1)) ∧
L3002     (1 ≤ s → (core % 9 = 4 → 3^(s+2) ≤ (lteCoeff s * core) % 3^(s+3))) ∧
L3004     (1 ≤ s → (core % 9 = 7 → ((lteCoeff s * core) % 3^(s+3) < 3^(s+2) ∨ 2 * 3^(s+2) ≤ (lteCoeff s * core) % 3^(s+3)))) ∧
L3007     (s = 0 → ∀ j : Nat, 2 ≤ j → (omegaCutWord 0 core) % 3^(j+1) < 2 * 3^j) ∧
L3009     (∀ k : Nat, 3 ≤ k → k ≤ s+1 → (omegaCutWord s 1 * core) % 3^k < 2 * 3^(k-1))
L617  def omegaShadow (K : Nat) : Prop := ∃ s core : Nat, K = 3^s * core ∧ ¬ 3 ∣ core ∧ (core % 9 = 4 ∨ (s = 0 ∧ core % 9 = 1) ∨ (1 ≤ s ∧ core % 9 = 7))
L625  def four_power_omega_shadow_wave : Prop := ∀ K : Nat, 8 ≤ K → omegaShadow K → ∃ p : Nat, digit3 (4^K) p = 2
L2325 def four_power_omega_shadow_wave_closed : Prop := four_power_omega_shadow_wave
L138  def omegaCutWord (a core : Nat) : Nat := lteCoeff a * omegaGeoSum a core
```
In words: `hTailF` says every exponent K > 500 that is a shadow exponent (K = 3^s·core, core 3-free, core ≡ 4 mod 9, or sheet zero with core ≡ 1 mod 9, or sheet ≥ 1 with core ≡ 7 mod 9) whose cut word dodges the sheet gate, the second-sheet gate, every row of the sheet-zero row word and every tower level up to s+1, still has a digit 2.
B3. **THE TERMINAL IDENTITY (L18425–18427):** `(∀ K : Nat, 8 ≤ K → noTernaryTwo (4^K) = false) ↔ GSTGraphV2OmegaWaveLaw.four_power_omega_shadow_wave_tailF`. Hence the input of the terminal theorem is logically the even-exponent statement itself; the terminal theorem proves "even case ⇒ all n ≥ 9" and nothing more. The file says so itself (L18419–18424 "the input IS the terminal content"; L18437 "THE CROWN, WORN IN THE CONJECTURE'S OWN FACE").
B4. Other unproved inputs of the tail (exact binders):
- L16963 `erdos_ternary_2_even_universal (hClimb : GSTInfiniteFourPowerNavigation.four_power_happy_climb) (a : Nat) (ha : 5 ≤ a) : hasTernaryTwo (4^a) = true`; also L16894, L16904, L16950.
  `four_power_happy_climb` (GSTInfiniteFourPowerNavigation.lean L141): `∀ K : Nat, 8 ≤ K → ∃ p : Nat, 3 ≤ p ∧ HappyCell (carry4 (4^K) p) (digit3 (4^K) p)` — the HAPPY CLIMB ("certified empirically by the worldtrace simulation at N = 1500", L139–140).
- L16875/L16886 `(hMaster : GSTFourPowerOntologicalAdapter.FourPowerCreationMaster)`; `FourPowerCreationMaster : Prop := ∀ K : Nat, 5 ≤ K → K ≠ 7 → CreationCertificate (4^K)` (GSTFourPowerOntologicalAdapter.lean L20), with `CreationCertificate R := ∃ p, 1 ≤ p ∧ R / 3^p % 3 = 2 ∧ ((4 * (R % 3^p)) / 3^p % 3 = 0 ∨ ((4 * (R % 3^p)) / 3^p % 3 = 1 ∧ R / 3^(p+1) % 3 = 2))` (L12). This is the CREATION hypothesis of the head (M1's item 3, L3880) for all powers.
  L16899 uses `gst_four_power_creation_certificate_inline hClimb K hK5 hK7`: inside the monolith that name is QUARANTINED (L6412–6749, L6419); the live copy is GSTPrefixOneOntologicalEscape.lean L138. The monolith is therefore not a self-contained unit: its live tail refers to names of the root GST files.
- L15941–15948 `GSTCanonicalResidualInfiniteSupportBridgeS : Prop := ∀ s n, 1 ≤ s → 1 ≤ n → n % 3 ≠ 0 → GSTNavigationWitness (gstNavigationConstant (s+1) n) → GSTOmegaInfiniteBadTrace s 1 n → InfiniteTernarySupportS n` — defined, never proved in the tail; consumed by L15952, L15965.
- L17017 `erdos_ternary_2_unconditional_except_shadow (n : Nat) (hn : 9 ≤ n) (hcov : n % 2 = 1 ∨ ¬ GSTGraphV2OmegaWaveLaw.omegaShadow (n / 2)) : noTernaryTwo (2^n) = false` — hypothesis is a residue condition, not an unproved law.
- L18443 `(hConj : ∀ K : Nat, 8 ≤ K → noTernaryTwo (4^K) = false)`.
- Survival/creation vocabulary in the tail: SURVIVE = cell of mass 8 or 11 (L13020), event 8 (L14357), micro pair (5,5) (L14689); CREATE = mass 2 or 5, event 7; DESTROY = mass 9 or 10, event 5. No hypothesis named "survival" exists; the survival facts are theorems.
B5. Main.lean (L41–52) `the_monolith_wire` composes four items: `GSTClimbInfiniteFamily.tower_dust_empty` (no hypothesis: no three-free core has a never-firing multiplicative-three tower), `the_act_iff_no_cantorian`, `hTailF_of_no_cantorian` (hypothesis: no Cantorian exponent from 8 on), and `GSTTailFProof.hTailF_iff_even_conjecture`. The fourth-dimension file GSTTailFFourthDimension.lean L633 `tailF_of_row_and_tower (hRow : tailF_row_primitive) (hTower : tailF_tower_primitive) : four_power_omega_shadow_wave_tailF` decomposes `hTailF` into two unproved primitives (L612, L621).

## C. THE COMPLETE REDUCTION CHAIN (terminal theorem → base L3489; [C] = conditional on an input hypothesis)
1. [C hTailF] L18344 `erdos_ternary_2_universal_of_tailF (hTailF) (n) (hn : 9 ≤ n)` := L18243 with L18142.
2. [C hTailF] L18142 `four_power_omega_shadow_wave_of_tailF : …_tailF → …_wave` (residual handed to `hTailF` at L18191).
3. [C hShadow] L18243 `erdos_ternary_2_universal_shadow (hShadow)`: odd n → L553 `erdos_ternary_2_odd_universal` (unconditional); even n → `2^n = 4^(n/2)` (L18249–18252) → L661 `has_two_imp_not_no_two` → L17003.
4. [C hShadow] L17003 `erdos_ternary_2_even_universal_omega (hShadow) (a) (ha : 5 ≤ a)`: a ≤ 500 → **L3489 `modular_check_base a ha ha500`** (L17008, BASE, unconditional); a > 500 → `GSTGraphV2OmegaWaveLaw.omega_digit_two_coverage hShadow a` (L17009) → L3414 `hasTernaryTwo_of_digit` (L17011).
5. `omega_digit_two_coverage` (GSTGraphV2OmegaWaveLaw.lean L666) = case split L631 `omega_digit_two_cases`: exponent outside the Ω-shadow → digit two outright (unconditional gate classes: core ≡ 2 mod 3 at row s+1; core ≡ 1,5 mod 9 above sheet zero at row s+2; exponent ≡ 2 mod 3 row 1; ≡ 7 mod 9 row 2); exponent in the shadow → `hShadow`.
6. [C hTailF] shadow exponent K > 500, K = 3^s·core (L18151): sheet gate → row 2s+2 (`omega_sheet_gate_digit_two`, L18158); second-sheet gate → row 2s+3 (L18170/18173); row observer → row 1+j for sheet zero (`omega_row_level_digit_two`, L18181); tower observer → row s+k, 3 ≤ k ≤ s+1 (`omega_tower_level_digit_two`, L18189); otherwise → `hTailF K` (L18191–18192) with all six dodge clauses.
7. [C two primitives] GSTTailFFourthDimension.lean L633: `tailF_row_primitive` (L612) + `tailF_tower_primitive` (L621) ⟹ `hTailF`.
8. Identity L18425: `hTailF` ⟺ even conjecture; L18443 `erdos_ternary_2_universal_of_even_conjecture (hConj)`. Unconditional core: L17017 (odd n, and even n with half-exponent outside the Ω-shadow), with base L3489 at L17032 and `omega_digit_two_of_not_shadow` at L17033.
Second route (climb): [C hClimb] L16963 `erdos_ternary_2_even_universal`: a ≤ 500 → **L3489** (L16968); a > 500 → L16949 `gst_power_two_wave_large hClimb` → L16894 `gst_four_power_creation_master_inline hClimb` (→ `gst_four_power_ontological_navigation_of_master`, L16954) → L16860 → Or.inl (L16959); or `GSTNavigationWitness (4^(a-1))` → L4940 `gst_pure_lift_or_forced_cascade` (L16989) → L16937 `gst_four_pow_adjacent` → L3414 (L16996). [C hClimb] L16904 `gst_prefix_one_navigation_lift hClimb : GSTPrefixOneNavigationLift` → head L7944 `gst_navigation_witness_all_of_prefix_one` → L7951 `gst_full_power_navigation_of_constant`.
Navigation side of the tail (no terminal use): L10419 residual NULL step → L10653 base n = 1 → L10668 → L10941; L15952 [C hbridge] closes the residual face modulo `GSTCanonicalResidualInfiniteSupportBridgeS`; head L7066 then yields `GSTResidualNavigationLift` → L6013 → L7944. This chain is not connected to L18344.
Honest status: the only unconditional pieces are the odd case, the kernel base 5 ≤ a ≤ 500 (L3489), the non-shadow residue classes (GSTGraphV2OmegaWaveLaw L631), and the gate families peeled at L18152–18190. Everything else is input-bound.

## D. COMMENTED-OUT BLOCKS
None in the tail (L10001–18527): 52 block comments, all documentation (script `comments.py`). The only commented-out proof blocks of the monolith are in the head (M1: L6412–6749, L7347–7459, L7462–7589). One prose comment marks an open target: L16747–16754 "INLINE INTEGRATION TARGET … The only remaining mathematical transport is to force a parent SURVIVE occurrence from the canonical child gate."

## E. TACTICS AND SMALL FILES
- GSTTactic.lean (root, 160 lines; `import Mathlib` at L1 — note: the session environment is Lean core without Mathlib): lemmas `nat_lt_four_cases` L4, `nat_lt_three_cases` L9, `nat_succ_lt_or_eq` L14, `nat_lt_four_imp_eq_two` L19, `nat_lt_four_imp_one_or_two` L24, `gst_three_ne_zero` L29, `carry3_at_bridge_contradicts` L32; predicates `is_gst_positive` L38 (carry % 3 = 0), `is_alt_negative` L42, `is_null_space` L46 (carry = 0); `gst_or_alt` L55, `null_imp_gst_positive` L62; tactics: `gst_omega` L92 (decreasing-goal solver + simp/omega, no aesop), macros `gst_carry_cases`, `gst_digit_cases`, `gst_carry_eq_cases`, `gst_origin_residue_cases` L113–138, `gst_end` L143 (closing tactic: apply_assumption / absurd / simp+omega on the Ω∞ state). modules/0030_GSTTactic.lean (228 lines) is the older core-only variant (imports Lean.Elab.Tactic).
- Main.lean (285 lines): imports ErdosTernary2 and 11 root files; twelve "wires" L41–283 — `the_monolith_wire` L41, `the_construction_wire` L62, `the_blade_wave_wire` L81, `the_tower_fire_wire` L99, `the_tower_axis_wire` L124, `the_worldtrace_wire` L171 (dust power 4^(1+3m) ≡ 4 + 252*m + 15876*C(m,2) mod 729; Cantorian K % 2187 in a 64-class list), `the_worldtrace_wire_seven` L194 (quartic mod 19683), `the_pair_read_wire` L215, `the_general_fire_wire` L230, `the_descent_engine_wire` L247, `the_dust_window_wire` L261, `the_worldtrace_mahler_wire` L280 (hypothesis `T : GSTWorldtraceMahler.WorldtraceMahlerTheory`); `main` L141 prints status.
- ErdosTernary2/Basic.lean (56 lines): namespace ErdosTernary2, 9 elementary theorems (lt_three_cases L16 … isTernaryDigit_three L54).
- modules/: 44 files = chronological snapshot (README L5: "ErdosTernary2.lean, the 401KB / 0-sorries version"). Lean content: 0007 Challenge (`erdos_ternary_2` with `sorry`, the comparator statement), 0008 Solution bridge (L52–55 proves the challenge statement by `exact erdos_ternary_2_universal n hn` — a name that is NOT defined anywhere on this branch; the current monolith only has the `_of_tailF`/`_shadow`/… forms, so the comparator bridge does not type-check against the present file), 0030 GSTTactic (old), 0046–0049 workbench Sol*.lean = kernel-checked precursors of the head's Ω∞/Paradox section (GSTOmegaEvent, mirror, Active, GSTPrefixOneOmegaData, gstParadoxOrigin/Future/Past/Transfer, GSTCompleteBadTrace, origin descent), 0044 provenance (GitHub Actions run 31764333794, Lean 4.33.0-rc2; states the canonical file then had "one intentional sorry in gst_prefix_one_navigation_lift"); five docs (surgery plans, Ω∞ closure); payloads/handoff binaries.
- Every attached block of the tail opens with `set_option maxRecDepth 1000000` / `maxHeartbeats 10000000` (first at L10106–10107).

## F. COMBINABLE LAWS (compositions of tail declarations with head declarations (M1 index) or with each other; none is stated as such in the file. Label: PROPOSED — built by reading the statements, not elaborated in Lean; EVIDENCE where an exact-integer check was run, see evidence.py / evidence2.py.)
Alien compositions requested by Boss first.
1. [Paradox on Navigation states] L11789 + L11800 + L5220 + head L8279/L8319 → for T = Nav(t,n): ParadoxPast(t,T,K) = 3^(t+1)·(Nav(t, n % 3^K) % 3^K) = 4^(3^t·(n % 3^K)) % 3^(t+1+K) − 1: the past component of a Navigation state is the perfect-power residue of the origin prefix. EVIDENCE.
2. [Paradox on Navigation states] L11602 + L11645 + L10354 + head L8276/L8279 → the head's gstParadoxFuture/Past and the tail's gstOmegaNaturalFutureS/PastS are the same formulas; on T = Nav(t,n) each Ω step moves exactly the packet 3^(t+1+i)·digit_i(Nav) from future to past: the Ω∞ events of the orbit are the ternary digits of the Navigation constant.
3. [Paradox mirror] head L8066/L8083/L8293 + L13020 + L14357 + L14689 → the mirror-fixed active event (SURVIVE) is exactly the cell of mass 8 or 11 = event 8 = micro pair (5,5) at a digit-two row; CREATE (mass 2,5; event 7; pair (2,4)) and its mirror DESTROY (mass 9,10; event 5; pair (4,2)) are exchanged by the mirror and by the NULL realization (L15090).
4. [Worldtrace rows through tail laws] Main.lean L171 + L12288 → with E = 4^(1+3m) = 4 + 252·H, H = (64^m−1)/63 ≡ m + 63·C(m,2) (mod 729): the dust power has digit 2 at row q iff the Worldtrace polynomial's residue tower makes a +2·(252·3^q) jump — the Worldtrace rows are read as jumps of the residue tower. EVIDENCE (row 5, m < 200).
5. [Worldtrace rows through tail laws] GSTWorldtraceArithmetic.lean L761/L415 (no-22 of the dust prefix) + L12673 + L12734 → every 22-free dust prefix X = 4^(1+3m) % 3^(2q) satisfies 8·X ≤ 7·(9^q − 1): an Archimedean ceiling on the Worldtrace rows from the bad-language magnitude law. EVIDENCE (q = 3, m < 200: 152 prefixes, all satisfy).
6. [Worldtrace + odometer] GSTWorldtraceArithmetic.lean L1053 `window_row_two_dust` + L12432 → lifting the exponent K by a·3^H adds a to the trunk digit read at row H+1, so the dust window formula is the exponent-trit odometer seen one row higher.
7. [Blade wave + Navigation cut] Main.lean L86–88 + L11037 → two odometer laws of identical shape: digit_{p+1}(4^(m+a·3^p)) = digit_{p+1}(4^m) + a and digit_k(Nav(s, a+3^k·m)) = digit_k(Nav(s,a)) + (m % 3). EVIDENCE.
8. [Climb transported by mirrors] GSTInfiniteFourPowerNavigation.lean L141 + L16894 + L16875 + L16904 + head L7944 + L7951 → the happy climb, if true, gives every 4^(3^s·b) (s ≥ 1, 3-free b > 1 or s ≥ 2) a Happy Gate; by L15122 each such gate is a PLUS chord (55_6, event (8,8), U-jump −6) or a NULL chord (42_6, event (5,7), U-jump −8), i.e. a SURVIVE vertex or its mirror partner.
9. [Climb ⟹ target through the identity] L16963 + L18402 + L18425 + L18344 → `four_power_happy_climb` implies the full statement for all n ≥ 9 (even case by L16963, then the identity converts the even case into `hTailF`, then L18344); a second, independent route from the climb to the crown.
10. [Cardinal worlds] L13110 + L13097 + L13135 + L12222 → under the local re-coordinate the mass acts as x ↦ 4x (mod 11); the BIG2 species is one five-cycle {8,10,7,6,2} plus the fixed SURVIVE mass 11, the digit-0/1 cells form the other cycle {1,4,5,9,3} with fixed 0; every BIG2 cell reaches SURVIVE within four rotations. EVIDENCE (rotate^5 = id, mass law).
11. [Residues 21 and 63 in carry laws] head L5815 `Nav s (3*m) = 3 * Nav (s+1) m` + L10363/L10373 → Nav(s,3) ≡ 21 (mod 27) and Nav(s,9) ≡ 63 (mod 81) for every s ≥ 1: the residues 21 and 63 are the Navigation constants of origins 3 and 9 (the b ≡ 0 mod 3 branch), 63 = 2100_3 carries a digit 2 at position 3 with carry 1 — a creation-type two (the carry-1 branch of gst_duality's h_creation, head L3880), not a Happy Gate. EVIDENCE.
12. [Residue classes of the Navigation constant] L10789 + L10805 + L10363 + L10373 → for every s ≥ 2 and every b ≡ 8, 13 or 18 (mod 27), Nav(s,b) ≡ 19, 19, 18? — precisely: b ≡ 13 → 19; the NULL gate at position 2 holds for b ≡ 8, 13, 18 (mod 27), while b ≡ 3, 15, 20, 25 give digit 2 with carry 1 (loud, not Happy). EVIDENCE (s = 2..6). The residue map b mod 27 ↦ Nav mod 27 (s ≥ 2) is [0,16,5,21,10,26,15,4,20,9,25,14,3,19,8,24,13,2,18,7,23,12,1,17,6,22,11].
13. [Fourth dimension meets residual connectors] GSTTailFFourthDimension.lean L612/L621 + L2961/L2861 (GSTGraphV2OmegaWaveLaw) + L15941 + L14048 → the two all-depths dodge objects of `hTailF` (row word omegaCutWord 0 core, tower word omegaCutWord s 1 * core) are ordinary naturals; by L14037 their trits vanish above their own ceiling, so each dodge clause is a finite check for every K — the "infinite" residual is a finite residue computation per exponent.
14. [Residual connectors] L15952 [C hbridge] + L10419 + L10668 + L10653 → under the bridge, a residual bad trace with n ≡ 1 (mod 3) regenerates (seed 0, origin n/3 < n) and the origin-1 leaf is already impossible at every level; so the bridge closes exactly the NULL branch left open by L10941.
15. [Residual connectors] L15801 + L15901 + L11065 → a completely bad prefix-one parent whose prefix Nav(s, b mod 3^(q+1)) is a good BIG2 state at cut q+1 forces the q-th origin trit of n to be nonzero; with the cut witness L11065 the complementary trit produces a gate. Together with L14056: if good BIG2 prefixes occur at all cuts, the bridge hypothesis follows.
16. [Tail cuts × Navigation Constant] L11037 + L10185 + L10373 + L11096 → for b = a + 3^k·m with good carry at cut k and prefix digit 1, the origin trit m ≡ 1 (mod 3) is the unique trit forbidden by badness (it would expose digit 2); with prefix digit 0 the forbidden trit is 2, with prefix digit 2 the trit is 0.
17. [Tail cuts × Navigation Constant] L10496 + L10530 + L10534 + L10555 → for s ≥ 4 the first NULL regeneration of the origin-1 parent lands on the word (Nav s 4 − 1)/9 ≡ 221_3 (mod 27), a NULL gate at position 2; levels 1, 2, 3 have the gate at positions 6, 7, 5. EVIDENCE.
18. L10387 + L9999 + L12299 + L9561 → a prefix-one Ω∞ bad trace is exactly the absence of a common digit two between Nav(s+1,n) and 1 + 4·Nav(s+1,n) at every row.
19. L12176 + L12344 + L13336 + L16914 → SURVIVE of the canonical child is a simultaneous +2 jump of the residue towers of 4^K and 4^(K+1) at one row, i.e. the right branch of `GSTPowerTwoWave` (a gate shared by consecutive powers).
20. L16928 + L12321 → if R and 4·R are both Navigation-bad then E and 4E make no simultaneous +2 jump at any row: the two-wave bad trace is a "no double jump" statement about the exact energy E.
21. L12734 + L12793 + L12812 + head L9593 → the information tail of a bad seed-0/seed-1 trace is trapped below the top eighth of its base-9 block (8·X ≤ 7·(9^m−1)) and, by the head's U-bound, below 24·X + 15 ≤ 5·3^K: two independent ceilings on the same tail.
22. L11204 + L11217 + L15705 + L15715 + L10363 → every Happy Gate of the unit Navigation constant Nav(s,1) = 1 + 3·(c s / 3) above position 0 is a seed-one Happy Gate of the offset c s / 3, and conversely.
23. L11541 + L5220 + L11433 + L11570 → 1 + Σ_i 3^(t+1+i)·digit_i(Nav(t,n)) = 4^(3^t·n): the perfect power is the budget of all information packets of its Navigation state; each packet is ≤ the energy and packets vanish above row Nav(t,n).
24. L11769 + L5378 + L11721 → iterating the one-trit recurrence: Nav(t,n) = Σ_{j<K} 3^j·(4^(3^t))^(n mod 3^j mod 3)·Nav(t+j, …) collapses to Nav(t, n % 3^K) + 3^K·4^(3^t·(n % 3^K))·Nav(t+K, n / 3^K): the prefix/remaining factorization of the Navigation constant.
25. L11183 + L15345 + L15359 → the two phase energies of the prefix-one surgery are the two factors of one power: 4^(3^s·(1+3n)) = 4^(3^s) · 4^(3^(s+1)·n) with E1 = 1 + D + 3·D·(z + 4^(3^s)·T), D = 3^(s+1).
26. L15378 + L16248 + L15274 → the trap produced by a crossing failure carries the local chord: the retained child seed is 3 iff the last child gate is BIG1-clear, 2 iff it crosses BIG1; the parent suffix is bad in both cases.
27. L16079 + L13686 + L13760 → at a BIG1-clear child gate the shared carrier lies in [3A, 4A) and its base-4 coordinates are the strip carries of the power rectangle 4^K → 4^(K+N+1); the right chord is a statement about the carry word of consecutive powers.
28. L16445 + L16482 + L16471 + L12199 → along a physical row, Σ K2 = 14·(b_L − b_0) + 7·#{SURVIVE cells}; on a seeded bad trace (no common two) the row sum of twice the signed kernel is the pure boundary flux 14·(b_L − b_0).
29. L16560 + L16550 + L13020 → for seed D ∈ {0,3} the two-layer event word value is 2·(value R Y) + {0,4}: NULL and GST+ are the charge endpoints; at a digit-two cell of a bad trace the charge is one of the interior values 1, 3.
30. L16601 + L16692 + L16108 → in a plus trap (C = 3) the shared carrier factors through two x2 layers with the high child bit 1 and an intermediate remainder < A: the carrier of a right-chord trap has a binary midpoint.
31. L14127 + L14149 + L11570 + L16736 → the globally last child gate of Nav(s+1,n) lies below row Nav(s+1,n) + 1 and the suffix after it is a complete bad trace: the bad suffix of a canonical child is shorter than the Navigation constant itself.
32. L10838 + L10855 + L10941 + L10668 → at s ≥ 2 a residual bad trace with n ≡ 1 (mod 3) has n/3 ≥ 1 and n/3 ≡ 0 or 2 (mod 3): its origin begins (least significant first) 1 then 0 or 2, never 1,1.
33. L11017 + head L4996 + head L5209 → extended to all b (including b ≡ 0 mod 3 and b = 0): the origin vertex of Nav(s,b) is good iff b ≡ 2 (mod 3); for b ≡ 0 mod 3 the origin vertex is (carry 0, digit 0) and the gate moves to the next sheet via L5815.
34. L10154 + L10318 + L10113 → for odd n, 1 + 4·Hard t n ≡ Hard t n (mod Q t 2): the seed-one map is a fixed point of the hard tail modulo the binary quotient Q t 2 = Q t 1·(1 + 4^(3^t)).
35. L12250 + L13257 + L13282 + L13719 + L13760 → the horizontal carry word of the strip 4^K → 4^(K+N+1) at row s+2+q has the child carry as top coordinate and the seed-one parent carry as bottom coordinate, and every intermediate carry is an ordinary carry of a consecutive power column: one Ω step read as a carry word.
36. L17017 + L617 + L631 → the target holds unconditionally for every n ≥ 9 that is odd or whose half-exponent has 3-free core ≢ 4 (mod 9) (and ≢ 1 mod 9 at sheet zero, ≢ 7 mod 9 above sheet zero): the open set of the Ω-route is a union of residue families times powers of 3.
37. L15941 + head L7066 + head L7944 + head L7951 → `GSTCanonicalResidualInfiniteSupportBridgeS` is an alternative single input to the whole Navigation chain (different from `hTailF`): bridge ⟹ residual lift ⟹ every Nav(s,b) gate ⟹ every 4^(3^s b) gate.
38. L14068 + L14074 + L15074 → every seed-0 child with a gate has a last gate, and at that gate exactly one of "BIG1-clear" or "BIG1-crossing" holds; so for any child the retained seed after the last gate is decided by a three-digit word (digit ≠ 1, two micro outputs ≠ 1).
39. L12415 + L10789 + L6048 (head shift) → the classes b ≡ 13, 25 (mod 27) of the level-three gate (row s+3 of the power) correspond to Nav rows 2: residue 19 (NULL gate) and residue 22 (digit 2, carry 1).
40. L12682 + L11204 → the no-22 language is stable under every ternary cut, and so is the digit/tail reading of a prefixed word: a bad trace of a parent energy and of its stripped tail are the same statement at shifted rows (L12793/L12812 are the canonical instances).
41. L11893 + L11541 + L11683 → origin time and information position reconstruct the same perfect power: 4^(Σ_t 3^(t+r)·trit_r(n)) = 1 + Σ_i packet_i(Nav(t,n)) — the "Pi" and "Sigma" constructors of the handwritten operator coincide on Navigation states.
42. L15323 + L15378 + L15605 + L18425 [C hTailF-side] → an actual phase-zero double jump with no phase-one double jump produces the full certificate (bad parent, child gate with chord, physical trap); since the even conjecture implies `hTailF` and hence the wave, no shadow exponent above 500 can realize "phase-zero jump but no phase-one jump" — the certificate Prop is empty on canonical inputs modulo the conjecture.
43. L13168 + L13198 + L13384 → the block echo S_(q+k) = 4·c·U_q + (S_q + 4·U_q)/D holds for the physical wide carry of the power rectangle with k = s+1: sampling the Ω graph every s+1 rows gives an affine recursion on the carry word with echo coefficient 4·c.
44. L16719 + head L6346 + L13020 → if the carry of R is 3 at `start` and 1 at N > start then some row in between has digit ≠ 1; restricted to a seed-3 suffix after a PLUS chord (L15223) this forbids an all-ones run from the gate to any carry-1 row.
