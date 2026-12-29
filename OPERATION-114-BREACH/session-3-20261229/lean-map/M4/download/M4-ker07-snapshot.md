# M4 — Lean map of ker07-snapshot (Operation 114, session 3)

All numbers below are VERIFIED by `python3 -I` scripts saved in this seat directory (inventory.py, statements.py,
root_compare.py, catalogue.py); tables: inventory.tsv (774 rows), md5groups.txt, distinct.txt, duplicates.txt,
group_diffs.tsv, catalogue.tsv (715 exact statements), powers_of_four.tsv, flags.tsv, only_snapshot.txt,
notes-laws.md (laws copied by hand from the files read in full). Nothing below is PROVED unless labelled so.

## A. STRUCTURE

- 774 Lean files, 109,309 lines: branches/ 762 (19 sub-directories; 4 hold no Lean file), workbench/ 6, archive/ 2,
  and 4 at the top (Challenge.lean, Solution.lean, GSTTactic.lean, ErdosTernary2.lean). Branch sizes 37–69 files.
- IDENTICAL-COPY GROUPS: none by md5 — 774 distinct md5s. By theorem-name set: 91 groups, 68 with several members
  (largest = the branch copies of one scratch file, up to 15 copies). Statement level: 709 declared names
  (theorem/def/abbrev/axiom); every one of the 774 files is statement-identical to its group representative
  (the single hash difference is an artefact of a `let ... :=` default). So the copies differ only in comments,
  whitespace, proofs and git labels. 480 snapshot files have a same-named file at the root; 472 of those pairs have
  identical theorem-name sets (8 differ).
- Distinct files (new theorem-name sets, in the prescribed priority order): 90, totalling 13,682 lines
  (distinct.txt). The other 684 files add no theorem name.
- Token totals over raw text (comments included): def 1005, theorem 4890, lemma 4, axiom 106, sorry 6, native_decide 15.
  In code (comments blanked): theorem declarations 547, def 162, inductive 3, structure 3, axiom declarations 0,
  sorry 1, native_decide 0, admit 0.
- CORRUPTION (VERIFIED): exactly 5 files are invalid UTF-8 from line 381 — the snapshot copies of the monolith
  (ErdosTernary2.lean, archive/ErdosTernary2_7891_canonical.lean, archive/ErdosTernary2_8303_v2.lean,
  workbench/ErdosTernary2_SOL_INLINE_GREEN_CHECKPOINT.lean, workbench/ErdosTernary2_SOL_INLINE_SURGERY_EXPERIMENT.lean).
  Each has 16 theorems and stops mid-proof of `c_mod9_all`; lines 381–641 are binary junk. The other 769 files are clean.
  Their headers claim "8290 lines, 0 sorry, 0 native_decide", "PROVEN", "AXIOM AUDIT: [propext, choice, Quot.sound,
  unknown tactic]". None of erdos_ternary_2_universal / erdos_ternary_2_odd_universal / bridge_crossing_explicit /
  cascade_lift / tdt_mod3_2 / bounded_erdos_ternary_2 / modular_depth_60 is declared in any of the 774 files.
- Root comparison (everything outside ker07-snapshot on astra/operation-114-session3: 413 Lean files, 2866 theorem
  names): snapshot 547 names, shared 448, ONLY IN SNAPSHOT 99, only in root 2418. Snapshot def names 162, only-snapshot 46.
  The root monolith (git grep only, never read whole) is intact: 18,525 lines, 844 theorem declarations, 0 sorry,
  2 native_decide; `lte_identity` at its line 371 and `c_mod9_all` at 413 carry the same statements as the snapshot copy.
- 10-name sample (`git -C <clone> grep -n "^theorem <name>" -- <root file of the same basename>`; table root_sample10.txt):
  PRESENT at the root 7 — gst_two_two_forces_happy_gateS (InformationDescentScratch.lean:270), gstCarryS_forward_exact_all (:51),
  gst_shared_information_carry_equationS (:176), gst_local_rotate_fiveS (GSTGraphV2Scratch.lean:243),
  gst_seeded_bad_iff_no_common_twoS (:220), gst_residue_tower_stepS (PurePowerResidueGraphScratch.lean:51),
  gst_pure_power_residue_tower_exactS (:62); ABSENT at the root 3 — gst_four_pow_mod_threeS, gst_power_strip_survive_pair_iffS
  (root GSTPhaseCrossingCarrierScratch.lean), gst_phase1_seeded_bad_iff_no_double_jumpS (root GSTPhaseCrossingScratch.lean).
  So the root carries the scratch core of 02_sol_ancient and 07_sol_former, but dropped the phase-crossing carrier laws.
  The 99 live in 21 distinct files and none has an un-`S` twin at the root (VERIFIED by git grep on 6 names).

## B. THE DISTINCT LAWS (union of the snapshot, de-duplicated)

The complete catalogue with exact normalized statements is catalogue.tsv (547 theorems + 162 defs); the laws
below are the ones I read in full (25 of the 90 distinct files: the 4 top files, 4 workbench files, 17 branch files;
Challenge.lean also read). Vocabulary: `gstCarryS R p = (4·(R mod 3^p))/3^p` (carry), `gstDigitS R p = R/3^p mod 3`
(digit), `gstStepCarryS C d = (C + 4d)/3`, `gstAffineMulCarryS A z T p = (z + A·(T mod 3^p))/3^p` (seeded carry),
`gstWideCarryS B R p` (wide carry of B·R), `gstStripQuotientS`/`gstStripCarryS` (base-4 carry word of a residue strip),
spaces NULL (carry 0) / ALT- (carry 1,2) / GST+ (carry 3), a "Happy gate" = digit 2 with carry in {0,3}.

Top files
1. lte_identity (ErdosTernary2.lean:330) `(j) (hj : 1 ≤ j) : 4^(3^j) = 1 + 3^(j+1) * c j`, with the cascade cubic
   `c 0 = 7, c 1 = 7, c (j+2) = c(j+1) + 3^(j+2)·c(j+1)^2 + 3^(2(j+1)+1)·c(j+1)^3` and `c_recursion`, `lte_cubic_step`.
2. c_mod9_all (line 372) `∀ k, c (k+1) % 9 = 7` — statement present, proof cut off by the corruption.
3. carryAtPos_bound, carryAtPos_one_mod3_0/1/2, gst_decide_survival `(R) (h : R % 3 = 2) : hasTernaryTwo (4*R) = true`.
4. GSTTactic.lean: is_gst_positive/is_alt_negative/is_null_space (defs), gst_or_alt, null_imp_gst_positive,
   witness_is_gst_positive, cascade_is_alt_negative, bridge_is_null_space, carry3_at_bridge_contradicts.
5. Solution.lean: erdos_ternary_2 `∀ n, 9 ≤ n → noTernaryDigitTwo (2^n) = false` (by rewrite to erdos_ternary_2_universal).

Workbench (k=1 Ω layer; all import the monolith)
6. gst_omega_event_survive_iff_raw; gst_omega_active_mirror_fixed_iff_survive; gst_omega_active_nonfixed_iff_create_or_destroy.
7. gst_omega_prefix_one_parentCarry_lt_four `(s n j) (hs : 1 ≤ s)`; gst_omega_prefix_one_survive_implies_gate;
   gst_omega_prefix_one_gate_implies_survive; gst_omega_prefix_one_survive_iff_gatePolynomial_zero; ..._active_fixed_iff_gate_zero.
8. gst_prefix_one_bad_implies_no_survive `(s n) (hs) (hBad : GSTOmegaInfiniteBadTrace s 1 n) : ∀ j, gstOmegaEvent s 1 n j ≠ .survive`.
9. gst_prefix_one_omegaData (structure GSTPrefixOneOmegaData: childGate, energyExact `paradoxEnergy = 4^(3^(s+1)·n)`,
   energyConserved, omegaStepExact, echoExact); gst_prefix_one_bad_implies_active_free; gst_prefix_one_bad_active_is_create_or_destroy.
10. Paradox decomposition: gstParadoxOrigin = 1, gstParadoxFuture t T j = 3^(t+1+j)·(T/3^j), gstParadoxPast = 3^(t+1)·(T mod 3^j),
    gst_infinite_paradox_energy_split; GSTParadoxComponent.mirror involutive, fixed iff origin; gstParadoxTransfer = 3^(t+1+j)·gstDigit T j;
    gst_paradox_future_transfer / past_transfer / transfer_exact / transfer_pos_of_digit_two; gst_prefix_one_child_transfer_pos.
11. gstPrefixOneTail s n := c s / 3 + 4^(3^s)·gstNavigationConstant (s+1) n; gst_prefix_one_parent_output_is_seeded_mirror_digit;
    gst_prefix_one_survive_iff_shared_seeded_two `(event = .survive ↔ gstDigit tail j = 2 ∧ gstDigit (1 + 4·tail) j = 2)`.
12. gst_nat_lt_three_pow_succ, gstDigit_eq_zero_above_nat_ceiling, gst_prefix_one_no_child_gate_above_ceiling, gst_prefix_one_child_gate_below_ceiling.
13. GSTCompleteBadTrace R := ∀ j, GSTBadPair (gstCarry R j) (gstDigit R j); gst_no_navigation_of_complete_bad;
    gst_complete_bad_of_no_navigation; gst_origin_digit0_bad_descends `(hbad at (s, 3m)) → bad at (s+1, m)`;
    gst_origin_digit2_bad_impossible `(b % 3 = 2) → False`; gst_origin_one_bad_impossible `(2 ≤ s)`; gst_origin_digit0_parameter_decreases.

Branch files (02_sol_ancient / 06 / 07 / 10 / 14)
14. InformationDescentScratch: gstCarryS_forward_exact_all (carry odometer); gst_null_two_regeneratesS (0,d2 → carry 2);
    gst_plus_two_propagatesS (3,d2 → carry 3); gst_seeded_affine_carry_semigroupS; gst_seeded_affine_digit_shiftS;
    gst_child_carry_reindex_seededS; gst_child_gate_reindex_seededS; gst_affine_block_memoryS; gst_affine_tail_div_decompositionS
    `(z + A·T)/3^q = gstAffineMulCarryS A z T q + A·(T/3^q)`; gst_shared_information_carry_equationS; gst_affine_carry_lt_multiplierS;
    gst_gst_offsets_lt_multiplierS; gst_shared_information_null_low_quarterS / plus_high_quarterS; gstAffineS_forward_exact_all;
    gst_two_two_forces_happy_gateS (the word 22 is a universal synchronizer).
15. HandwrittenOmegaOperatorScratch: gst_omega_natural_transfer_prefixS / totalS / is_energyS; gst_handwritten_navigation_omega_budgetS
    `1 + Σ transfers = 4^(3^t·n)`; gst_handwritten_prefix_one_omega_budgetS; gst_omega_natural_energy_splitS; simultaneous transfer;
    gst_origin_phase_prefixS / totalS / reconstructs_energyS; gst_origin_simultaneous_mul_divS; gst_origin_prefix_remaining_U_conservationS; gst_origin_total_U_absorbedS.
16. HandwrittenBigNOmegaScratch: gst_binary_bridge_exactS; gst_binary_bridge_event_seven_balanceS (`Event + 9·NextCarry = 7d + 3a`);
    gst_binary_bridge_event_six_valuesS / ne_sixS; create↔7, destroy↔5, survive↔8; gst_binary_block_event_balanceS (factor 7 for B=2, 13 for B=4);
    gst_self_lt_three_powS; gst_navigation_self_horizon_zeroS; gst_omega_transfer_at_navigation_horizon_zeroS.
17. HandwrittenKernelV2Scratch: gstMicroRotate6S, gstHandwrittenKernelDenomS = 6 − m; rotate table, fixed iff m ∈ {0,5}, four-cycle;
    kernel denominators 2→4, 4→2, 5→1; create/destroy double, survive fixed; micro masses (2,4),(4,2),(5,5).
18. PrefixOneOriginPhaseRecursionScratch: GSTHardPrefixOneTailS, GSTCanonicalBlockS = 4^(3^t); gst_hard_tail_parent_navigationS;
    origin-one / origin-two recursions; gst_canonical_origin_two_repunitS `Q t 2 = Q t 1 + 4^(3^t)·Q t 1`; mod-3 digits 0 / 1;
    gst_bad_hard_tail_origin_one/two_regeneratesS; gst_seed_one_fixed_of_parent_divisorS `(M ∣ 1 + 3H) → (1 + 4H) % M = H % M`; gst_hard_tail_odd_origin_binary_fixedS.
19. GSTGraphV2Scratch: GSTSpaceV2S, seven-axis vertex, overlay; GSTParentHappyResidue12S; gst_parent_happy_iff_shared_residue12S;
    gst_parent_bad_iff_avoids_shared_residue12S; gst_parent_bad_at_child_two_residue12S (`S % 12 ≠ 0 ∧ ≠ 3`);
    phase-micro output laws 01/12/20/energy; gst_seeded_output_digit_exactS; gst_seeded_happy_iff_common_twoS; gst_seeded_bad_iff_no_common_twoS;
    gst_local_rotate_fiveS.
20. PurePowerResidueGraphScratch (powers of 4): gst_residue_tower_stepS; gst_pure_power_residue_tower_exactS
    `(E = 1 + 3DT) (E = 4^K) → 4^K % (3D·3^q) = 1 + 3D·(T mod 3^q)`; gst_residue_tower_modulus_canonicalS;
    gst_residue_strip_carry_is_exact_power_carryS; gst_residue_strip_quotient_is_exact_power_wide_carryS;
    gst_shared_state_is_pure_power_residue_stripS; gst_shared_state_is_exact_power_rectangleS; gst_exact_power_rectangle_is_shared_carrierS;
    gst_exact_power_block_channel_echoS; gst_exact_power_rectangle_conservationS; gst_pure_power_parent_bad_forbids_residue_sectorS.
21. HandwrittenKernelCanonicalLevelOneScratch: 4^(3^1) = 64; Q 1 1 = 7; z1 = 2; Q 1 1 − 1 = 6; Q 1 2 = 455;
    455 = 7·5·13 = (6²−1)(2·6+1) = 121212₃; 13 = 2·6 + 1.
22. HandwrittenUSpaceChargeScratch: charge +4 for GST+, −1 otherwise; gst_nonfixed_five_orbit_charge_zeroS; (3,2) → 20; (0,0) → −5; explicit orbit.
23. HandwrittenX6UPotentialChordScratch: X = 6 iff (C,d) ∈ {(0,1),(0,2)}; gst_handwritten_x6_u_jump_orientationS `UJump = 4 + 6·Z`;
    hidden +16 / exposed −8; negative iff exposed.
24. GSTEventWordValueScratch: gst_digit_prefix_valueS / totalS; gst_event_word_value_exactS `Σ 3^i·symbol = 13X + 3·seed`; factor-13 forms.
25. GSTPhaseCrossingCarrierScratch: gst_power_wide_carry_is_strip_quotientS; gst_four_pow_mod_threeS; gst_power_strip_digit_transportS
    `gstWideDigitS (4^i·R) p = (Q_i + gstWideDigitS R p) % 3`; gst_power_strip_digit_from_twoS; gst_power_strip_digit_two_iff_quotient_mod_three_zeroS;
    gst_power_strip_quotient_stepS `Q_{i+1} = 4Q_i + C_i`; gst_power_strip_survive_pair_iffS.
26. GSTPhaseCrossingTransferScratch: gst_power_wide_carry_commuting_squareS; gst_power_common_two_crosses_same_row_iffS;
    gst_power_common_two_failed_same_row_has_live_correctionS; gst_power_wide_correction_forwardS; gst_power_common_two_corrections_forwardS.
27. GSTPhaseCrossingScratch: gst_phase0/1_seeded_happy_iff_double_jumpS; gst_phase1_seeded_bad_iff_no_double_jumpS;
    def GSTPhysicalPhaseCrossingS; gst_physical_crossing_contradicts_parent_badS.
28. RightChordTwoDigitPayload (rc_* names): rc_bridge_exact; rc_bridge_event_seven_balance; rc_two_digit_orientation_table;
    rc_two_digit_big1_clear_forces_gst_plus (needs `≠ 1` at input/mid/output); rc_two_digit_right_chord_35; rc_aligned_36_state_chord; 6² − 1 = 35.
29. GlobalPrefixOneFluxSurgeryScratch (powers of 2): gst_physical_binary_carry_lt_twoS; gst_physical_binary_output_is_next_digitS;
    gst_physical_micro_big2_flux_exactS; gst_physical_micro_kernel_decomposeS; gst_physical_x4_endpoint_big2_kernel_chordS; gst_physical_x4_big1_clear_kernel_chordS (= 14).
30. RED targets: gst_canonical_prefix_one_phase_crossing_RED (PhaseCrossingSurgeryRED.lean:34) and
    gst_canonical_prefix_one_physical_crossing_red (CanonicalPhaseCrossingRed.lean:34) — exact statements in notes-laws.md.

THEOREMS ABOUT POWERS OF 4: 82 declarations mention `4^` with a variable exponent (powers_of_four.tsv lists them with exact
statements). Read in full: items 1, 2, 6–12 (energyExact, budgets), 15, 18, 20, 21, 25, 26, 27, 30 above. The others
(e.g. gst_pow4_mod3_oneS, gst_pow4_exponent_lift_one_digitS, gst_pow4_exponent_lift_two_digitS, gst_pow4_exponent_trit_lift_digitS,
four_pow_succ_lt_three_pow_doubleS, gst_canonical_prefix_recurrenceS, gst_canonical_prefix_one_energy_squareS,
gst_pure_power_origin_splitS, gst_pure_power_strip_input_residueS, gst_power_four_strip_conservationS) were NOT read; their
statements are in the catalogue only.

Names the task lists that have NO declaration in the snapshot: "Duality" (the phrase "True Duality Transcendence" occurs only in the
corrupt monolith's header comment), "Worldtrace" (the trace laws are GSTOmegaInfiniteBadTrace / GSTCompleteBadTrace),
"63" (no read law mentions it; "21" occurs as 7 mod 9 = 21₃ in the monolith header and c_mod9_all).

## C. AXIOMS, SORRIES AND OPEN HYPOTHESES

- `axiom` declarations: 0 (VERIFIED over comment-stripped text of all 774 files). The 106 `axiom` tokens are all in comments.
  `open scoped Classical` in ErdosTernary2.lean:88 and `Classical.choose` in SolOmegaAK.lean:73 (so choice is used, not declared).
- `sorry`: exactly 1 in code — Challenge.lean:27 `theorem erdos_ternary_2 : ∀ n : Nat, 9 ≤ n → noTernaryDigitTwo (2^n) = false := by sorry`.
  `native_decide`: 0 in code (15 tokens, all comments). `admit`: 0.
- LIMITS (VERIFIED): 739 of 774 files set `maxRecDepth`/`maxHeartbeats` — 732 files to 1000000 / 10000000, 12 files (monolith
  copies, SolOmegaSurgery.lean:25-26, SolOriginDescent.lean:22-23) to 10000000 / 100000000; all far beyond 10x the defaults.
  165 files `import Mathlib` (Challenge.lean, InformationDescentScratch.lean, HandwrittenKernelV2Scratch.lean, RightChordTwoDigitPayload.lean, ...).
- OPEN HYPOTHESES / UNFINISHED DECLARATIONS (exact text in notes-laws.md):
  1. GSTPhysicalPhaseCrossingS (GSTPhaseCrossingScratch.lean:79-81): `(∃ q, GSTDoubleJumpS (3*D) E0 q) → ∃ q, GSTDoubleJumpS (3*D) E1 q`
     — "deliberately a property, not an axiom or theorem claim".
  2. gst_canonical_prefix_one_phase_crossing_RED (PhaseCrossingSurgeryRED.lean:34-55): the file ENDS at line 55 inside the `by` block
     after `rw [hphase]`; no `sorry`, no closing term — an unfinished declaration.
  3. gst_canonical_prefix_one_physical_crossing_red (CanonicalPhaseCrossingRed.lean:34-46) proves the property by
     `gst_canonical_prefix_one_physical_crossing_transport`, which is declared in NO snapshot file (0 catalogue hits).
  4. erdos_ternary_2_universal, used by Solution.lean:42, is declared in no Lean file of the snapshot or of the branch
     (only as text inside two .github/workflows YAML files).
  5. Supplied hypotheses recurring through the branch laws (never discharged in the files I read): `GSTCanonicalOriginEnergyS Q`,
     `hunit : ∀ t, 1 ≤ t → Q t 1 = 1 + 3*z t`, `hz3 : ∀ t, 1 ≤ t → z t % 3 = 2`, `GSTNavigationWitness (gstNavigationConstant (s+1) n)`,
     and the scoped `I ≠ 1` hypotheses (hmid1, hout1) of rc_two_digit_big1_clear_forces_gst_plus.
  6. The `infinity` tactic macro (ErdosTernary2.lean:194-204) rewrites with `hasTernaryTwo_eq_struct` (marked REMOVED at line 157)
     and `hasTwoInFirstK_eq_struct` (not defined in the file).

## D. LAWS THAT EXIST ONLY IN THE SNAPSHOT (99 theorem names in 21 files; exact statements in catalogue.tsv, list in only_snapshot.txt)

HandwrittenKernelCanonicalLevelOneScratch (9): gst_level_one_block_eq_64S, gst_level_one_Q1_eq_7S, gst_level_one_z_eq_2S,
gst_handwritten_six_is_level_one_prefix_displacementS, gst_level_one_Q2_eq_455S, gst_level_one_455_canonical_factorS,
gst_level_one_455_six_world_factorS, gst_level_one_Q2_ternary_121212S, gst_level_one_event_factor_thirteenS.
GSTPhaseCrossingCarrierScratch (8): gst_power_wide_carry_is_strip_quotientS, gst_four_pow_mod_threeS, gst_power_strip_digit_transportS,
gst_power_strip_digit_from_twoS, gst_power_strip_digit_two_of_quotient_mod_three_zeroS, gst_power_strip_digit_two_iff_quotient_mod_three_zeroS,
gst_power_strip_quotient_stepS, gst_power_strip_survive_pair_iffS.
PrefixOneBig1TwoDigitKernel (8, unread). RightChordTwoDigitPayload (7): rc_bridge_exact, rc_bridge_event_seven_balance, rc_two_digit_orientation_table,
rc_two_digit_big1_clear_forces_gst_plus, rc_two_digit_right_chord_35, rc_aligned_36_state_chord, rc_world_projection_coefficient_two_digit.
GlobalPrefixOneFluxSurgeryScratch (7, all read): gst_physical_binary_carry_lt_twoS, gst_physical_binary_digit_lt_threeS,
gst_physical_binary_output_is_next_digitS, gst_physical_micro_big2_flux_exactS, gst_physical_micro_kernel_decomposeS,
gst_physical_x4_endpoint_big2_kernel_chordS, gst_physical_x4_big1_clear_kernel_chordS.
(The names gst_omega_childCarry_lt_four_right_chord and gst_omega_childDigit_lt_three_right_chord are also among the 99 but
belong to a file I did not read; their file is given in only_snapshot.txt.)
ScopedTwoDigitPhysicalBlockScratch (6), HandwrittenUSpaceChargeScratch (6): gst_v2_space_charge_tableS, gst_nonfixed_five_orbit_charge_zeroS,
gst_null_big2_five_orbit_charge_zeroS, gst_plus_survive_five_orbit_chargeS, gst_null_zero_five_orbit_chargeS, gst_null_big2_orbit_explicitS.
GlobalPrefixOneHistoricalSeamScratch (6), GlobalPrefixOneRenormalizationSurgeryScratch (5), GlobalPrefixOnePhaseMatrixScratch (5, incl. gst_four_pow_eq_two_pow_doubleS),
GSTPhaseCrossingTransferScratch (5), GSTEventWordValueScratch (5), PrefixOneRightChordHistoricalScratch (4), HandwrittenX6UPotentialChordScratch (4),
GSTPhaseCrossingScratch (4), PrefixOneTwoDigitChordScratch[13_sol_current] (3), SynchronizerScratch (2: gst_bad_trace_forbids_12102S, gst_word_1210_resetsS),
CanonicalPhaseCrossingSurgeryScratch (2), and one each in PhaseCrossingSurgeryRED, GSTPhaseCrossingTrapScratch, CanonicalPhaseCrossingRed.
(The remaining surgery_* / rc_two_digit_* names of the 99 belong to PrefixOneBig1TwoDigitKernel, PrefixOneTwoDigitChordScratch and the two Trap files — see only_snapshot.txt.)

## E. COMBINABLE LAWS — 32 candidate compositions (every one CONJECTURED: no proof was attempted here; "new" = not stated in any file read or in catalogue.tsv by name)

Ingredients are given as file:name; S = snapshot, R = root monolith (used by workbench files).
1. [Carrier: gst_power_strip_digit_two_iff_quotient_mod_three_zeroS + gst_power_strip_quotient_stepS + gst_four_pow_mod_threeS]
   → since 4 ≡ 1 (mod 3), Q_i ≡ Σ_{j<i} C_j (mod 3): digit of 4^i·R at a digit-two row p equals 2 iff the base-4 carry word of R mod 3^p sums to 0 mod 3. New: horizontal tail law for the carry word.
2. [Carrier: gst_power_strip_survive_pair_iffS + gst_power_strip_quotient_stepS] → a SURVIVE pair at (p,i) already forces digit two at column i+1 without inspecting C_{i+1} (because C_i ∈ {0,3} ≡ 0 and Q_{i+1} ≡ C_i). New: pair criterion collapses to one carry condition.
3. [InformationDescent: gst_two_two_forces_happy_gateS + GSTGraphV2: gst_seeded_bad_iff_no_common_twoS] → GSTSeededBadTraceS seed H (seed < 4) forbids the word 22 at every pair of consecutive rows. New: gst_seeded_bad_forbids_22.
4. [3 + GSTPhaseCrossing: gst_phase1_seeded_bad_iff_no_double_jumpS] → a completely bad seed-one parent has no double jump AND no 22 word; the two forbidden patterns are complementary descriptions of one trace.
5. [Workbench SolOmegaOccurrence: gst_prefix_one_survive_iff_shared_seeded_two + GSTPhaseCrossing: gst_phase1_seeded_happy_iff_double_jumpS]
   → gstOmegaEvent s 1 n j = .survive ↔ GSTDoubleJumpS (3·3^(s+1)) E1 j with E1 = 4^(3^s·(1+3n)) (the arithmetic c s = 1 + 3·(c s / 3) turns 4^(3^s)·E0 into the phase-one form; uses c_mod3 from R). New bridge: Ω layer ↔ physical double jump.
6. [Workbench SolOmegaSurgery: gst_prefix_one_bad_implies_no_survive + 5] → GSTOmegaInfiniteBadTrace s 1 n implies ∀ q, ¬ GSTDoubleJumpS (3·3^(s+1)) E1 q. New: Ω bad trace as a no-double-jump statement.
7. [GSTPhaseCrossingScratch: GSTPhysicalPhaseCrossingS + gst_physical_crossing_contradicts_parent_badS + 6] → if the crossing property holds for the canonical rectangle, a child Happy gate at level s+1 refutes GSTOmegaInfiniteBadTrace s 1 n. New: gst_child_gate_refutes_omega_bad_trace.
8. [GSTPhaseCrossingTransfer: gst_power_common_two_failed_same_row_has_live_correctionS + Carrier: gst_power_strip_digit_transportS]
   → a failed crossing at a common-two row forces the digit of 4^N·R at row p into {0,1} (Q_N ≢ 0 with base digit 2). New: failure exposes a non-two digit explicitly.
9. [Transfer: gst_power_common_two_corrections_forwardS + gst_power_wide_correction_forwardS] → after a common-two row the two live corrections are (Z_p + 2·4^N)/3 and (W_p + 2·4^N)/3; with 8 they are ≢ 0 mod 3 before the packet. New: one-step correction orbit under a common-two row.
10. [PurePowerResidueGraph: gst_exact_power_rectangle_conservationS + gst_exact_power_rectangle_is_shared_carrierS]
    → the affine shared carrier gstAffineMulCarryS (4·4^N) (1+4z) T obeys the vertical law carrier(p+1) = (carrier(p) + 4·4^N·digit)/3. New: vertical law for the affine carrier (the information layer inherits the odometer).
11. [10 + InformationDescent: gstCarryS_forward_exact_all] → carrier of the rectangle and gstCarryS of 4^(K+N+1) satisfy the same step function at row s+2+q; a commuting-square statement for odometers. New: odometer commutes with the rectangle.
12. [InformationDescent: gst_shared_information_null_low_quarterS / plus_high_quarterS + GSTGraphV2: gst_parent_bad_at_child_two_residue12S]
    → at a digit-two child row a bad parent has shared carrier S with S mod 12 ∉ {0,3} AND the coupled state in the low or high quarter according to the child carry. New: quarter-plus-residue classification of bad parents.
13. [12 + PurePowerResidueGraph: gst_pure_power_parent_bad_forbids_residue_sectorS] → for E = 4^K = 1 + 3DT the strip quotient S = gstStripQuotientS (4^K mod 3D·3^q) avoids 0 and 3 mod 12; equivalently a residue condition on 4^K modulo 36·3^q. New: forbidden-residue law for powers of 4.
14. [ErdosTernary2: lte_identity + c_mod9_all] → with Q t 1 = c t (t ≥ 1): the unit Navigation constant of every level has low ternary digits 21 (Q t 1 ≡ 7 mod 9). New: gst_navigation_unit_low_digits_21 (relies on the root's complete c_mod9_all).
15. [14 + PrefixOneOriginPhaseRecursion: gst_canonical_origin_two_repunitS] → Q t 2 ≡ 5 (mod 9) for all t ≥ 1 (4^(3^t) ≡ 1 mod 9 for t ≥ 1, 7·2 = 14 ≡ 5; 455 mod 9 = 5 checks). New: residue of the two-origin block.
16. [HandwrittenKernelCanonicalLevelOne: gst_level_one_Q2_ternary_121212S + gst_two_two_forces_happy_gateS] → the two-origin block 121212₃ has no 22 and so is a candidate complete seeded-bad word at level 1; combined with 3 it is a bad-trace witness candidate for seed 0. New: a level-one bad word.
17. [HandwrittenOmegaOperator: gst_handwritten_navigation_omega_budgetS + gst_omega_natural_transfer_zero_above_ceilingS] → the budget sum for 4^(3^t·n) has at most Q t n + 1 nonzero transfers, so 4^(3^t·n) − 1 is a sum of at most Q t n + 1 terms 3^(t+1+i)·d_i. New: sparse transfer representation of 4^(3^t·n).
18. [17 + HandwrittenOmegaOperator: gst_origin_prefix_remaining_U_conservationS] → transfer budget of 4^(3^t·n) = budget of the consumed prefix 4^(3^t·(n mod 3^K)) + budget of the remainder. New: additivity of the Ω budget over the origin split.
19. [Workbench SolOmegaAK: gst_paradox_future_transfer + HandwrittenOmegaOperator: gst_omega_natural_future_transferS] → the two "future transfer" laws are the same identity in two vocabularies (identical defining formulae). New: vocabulary bridge gst_paradox_future_eq_omega_natural_future (definitional).
20. [Workbench SolOmegaAK: gst_paradox_transfer_pos_of_digit_two + Carrier: gst_power_strip_digit_two_iff_quotient_mod_three_zeroS] → the past component of column i grows by 2·3^(t+1+p) exactly at the rows where Q_i ≡ 0 mod 3. New: past-energy increments of a power column.
21. [Workbench SolOmegaOccurrence: gst_prefix_one_child_gate_below_ceiling + gst_paradox_transfer_pos_of_digit_two] → 3^(t+2) ≤ 3^(t+1+j)·2 ≤ past-component increment ≤ 3^(t+1)·T for every child gate. New: gate transfer bounded by the total transfer.
22. [HandwrittenUSpaceCharge: gst_nonfixed_five_orbit_charge_zeroS + GSTGraphV2: gst_local_rotate_fiveS + gst_null_two_regeneratesS/gst_plus_two_propagatesS]
    → gstLocalRotateS is the (carry, digit) automaton ((C+4d)/3, (C+4d) mod 3), so the five-cycle is the period of the GST edge law on the 12 legal cells; every nonfixed cycle contains exactly one GST+ reading. New: gst_local_rotate_eq_step_output (definitional identification) and "one GST+ per cycle".
23. [22 + gst_two_two_forces_happy_gateS] → every nonfixed five-cycle contains a Happy gate (digit 2 with carry in {0,3}); checked on the explicit orbit (0,2)→(2,2)→(3,1)→(2,1)→(2,0) only. New: Happy gate in every nonfixed cycle (EVIDENCE on 1 orbit, CONJECTURED in general).
24. [GSTEventWordValue: gst_event_word_value_exactS + GlobalPrefixOneFlux: gst_physical_binary_output_is_next_digitS] → the event word of physical column i (X = 2^i·R, seed = its binary carry < 2) has value 13·2^i·R + 3·carry_i. New: exact value of a physical-column event word.
25. [HandwrittenBigNOmega: gst_binary_block_event_balanceS (B = 4) + 24] → summing the x4 balance over all rows telescopes to the event word value 13X + 3·seed (the row law and the word law are the same identity). New: telescoping bridge between the local balance and the global word value.
26. [HandwrittenBigNOmega: gst_binary_bridge_event_ne_sixS + RightChordTwoDigitPayload: rc_two_digit_big1_clear_forces_gst_plus + gst_physical_binary_output_is_next_digitS]
    → if three adjacent physical power columns 2^i R, 2^(i+1) R, 2^(i+2) R all have digit 2 at row p, the x4 cell at column i is the GST+ SURVIVE/SURVIVE realization with masses (5,5) and kernel denominators 1, 1 — provided its carry is < 4 and no micro output equals 1. New: gst_physical_three_two_columns_force_survive_cell.
27. [26 + HandwrittenX6UPotentialChord: gst_handwritten_x6_negative_iff_exposedS] → the forced (3,2) cell has X = 10 ≠ 6, so its U-jump is not on the singular fibre; the pole x = 6 is reached only by NULL cells (0,1),(0,2). New: pole fibre is NULL-only.
28. [RightChordTwoDigitPayload: rc_two_digit_right_chord_35 + GSTGraphV2: gst_parent_happy_iff_shared_residue12S (r = 2)] → in the forced GST+ cell D = 3, so the shared carrier S = 3 + 4Z is ≡ 3 (mod 12) iff 3 ∣ Z; the Happy condition at a digit-two child row becomes 3 ∣ Z. New: divisibility form of the GST+ Happy gate.
29. [PrefixOneOriginPhaseRecursion: gst_seed_one_fixed_of_parent_divisorS + gst_hard_tail_odd_origin_binary_fixedS + gst_level_one_455_canonical_factorS]
    → at level 1 with odd n the seeded tail 1 + 4·Tail is fixed modulo 455 = 7·5·13; combining with 3 (no 22) restricts the ternary word of the tail. New: fixed-point law of the seed-one tail modulo 121212₃.
30. [Workbench SolOriginDescent: gst_origin_digit2_bad_impossible + gst_origin_digit0_bad_descends + PrefixOneOriginPhaseRecursion: gst_hard_tail_origin_one_mod3S/two_mod3S]
    → origin trit 2 kills complete badness, origin trit 0 descends to the next level, origin trit 1 gives tail digit 0 mod 3 and origin trit 2 gives digit 1 mod 3: a complete case split on the first non-zero trit. New: gst_complete_bad_requires_all_trits_zero_or_one (the descent's missing terminal step; CONJECTURED, this is the residual).
31. [HandwrittenKernelV2: gst_micro_rotate6_four_cycleS + HandwrittenUSpaceCharge: gst_plus_survive_five_orbit_chargeS] → the fixed GST+ cell (3,2) is the unique cell of positive total charge (20) and fixed kernel denominator 1; all other cells have zero or negative charge. New: charge characterisation of the SURVIVE cell.
32. [PurePowerResidueGraph: gst_residue_tower_stepS + gst_residue_tower_modulus_canonicalS + Workbench SolOmegaAK: gst_paradox_past_transfer] → 4^K mod 3^(s+2+q) − 1 = 3·D·(past component of T) grows by exactly 3D·3^q·d_q per row: the residue tower of a power of 4 is the past component of its origin tail. New: tower-equals-past bridge.

## Files NOT read in full (65 of the 90 distinct files; their exact statements exist only in catalogue.tsv)
ResidualNullTerminalScratch, GSTGraphV2FluxScratch, PurePowerBadAxisScratch, HandwrittenBig1PathProjectorScratch, OriginTransducerScratch,
HandwrittenBigNBinaryFactorScratch, InformationGeometryScratch, InformationRegenerationScratch, OmegaSpacetimeScratch,
HandwrittenUniversalParadoxPotentialScratch, PrefixOneBig1TwoDigitKernel, HandwrittenSignedKernelFluxScratch, HandwrittenSixUniverseScratch,
PrefixOneTwoDigitChordScratch (14_sol_modern), CarryWordScratch, GSTResidueSpacetimeScratch, NavigationResidueCutScratch, StripConservationScratch,
CanonicalOriginCutIntersectionScratch, CanonicalOriginModulusScratch, CanonicalPhaseCrossingSurgeryScratch (07), HorizontalTrapWidthDescentScratch,
ResidualNullBranchReductionScratch, GlobalPrefixOneHistoricalSeamScratch, ScopedTwoDigitPhysicalBlockScratch, BadLanguageMagnitudeScratch,
InformationIterationScratch, InformationStateScratch, LastGateTrapScratch, PhaseCycleInformationScratch, HandwrittenOmegaOriginCommutingSquareScratch,
PhysicalSixBridgeGateScratch, PrefixOneTerminalZScratch, GlobalPrefixOnePhaseMatrixScratch, GlobalPrefixOneRenormalizationSurgeryScratch,
CanonicalRightChordTrapScratch, PrefixOneRightChordLastGateScratch, RightChordCanonicalGateScratch, CanonicalPhaseCrossingSurgeryScratch (16),
AtomicPrefixOneReductionScratch, CanonicalCausalityScratch, FiniteSupportScratch, GSTExponentLiftScratch, InformationLocalizationScratch,
PurePowerCarrierScratch, PurePowerTailReductionScratch, ResidualNullPrefixFourCutScratch, PrefixOneRightChordHistoricalScratch, CanonicalPrefixScratch,
InformationFluxScratch, InformationForcingScratch, InformationQuotientScratch, SynchronizerScratch, PrefixOneTwoDigitChordScratch (13),
OmegaUPotentialBridgeScratch, RetainedOffsetUStateScratch, CanonicalOriginTritForcingScratch, GSTGraphV2BlockScratch, InformationBadTraceScratch,
CanonicalResidualInfiniteSupportBridgeScratch, CanonicalTrapScratch, ComparatorSmokeChallenge, InformationCarryWordBridgeScratch,
GSTPhaseCrossingTrapScratch, PrefixOneBig1ClosureScratch (the full authoritative list is distinct.txt minus the 25 read).
Reason: step budget. Not done at all: Lean compilation of any file (not requested); the 5 unread D-files' statements were not transcribed by hand.

## VERDICT: PARTIAL — the snapshot's law content is fully inventoried (715 exact statements, 0 axioms, 1 sorry, 99 snapshot-only laws),
but its headline proof does not exist in the snapshot (corrupt monolith, undeclared universal theorem), and 65 distinct files remain unread in full.
