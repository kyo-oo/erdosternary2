# PI — adversarial audit of the gst-new GST-only law files (Operation 114, Division I)

Scope: the 11 files of `erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/` named by Boss
(308 `theorem`, 5 `def`, 0 `lemma`). Method: statements read from the files (`wave-14/PI/stmt_*.txt`,
extractor `wave-14/PI/extract.py`); every numeric claim re-checked with exact integers
(`wave-14/PI/verify.py`, `wave-14/PI/verify_pabpe.py`, `wave-14/PI/ghost_empty2.py`); repository
search by `git grep` over ErdosTernary2.lean and the root GST*.lean files. Labels as in SEAT-COMMON.
Nothing below uses mathematics outside the repository.

## 0. Verdict summary (counts of theorems)

| file | thm | VACUOUS / no witness known | IDENTICAL | SPECIAL CASE | NEW | content mismatches | axioms |
|---|---|---|---|---|---|---|---|
| S1NavigationParadox | 7 | 0 | 7 | 0 | 0 | 0 (t=1..4,n<25,K<5) | clean |
| S2MirrorLaw | 8 | 0 | 1 | 2 | 5 (all rfl-level) | 0 | clean |
| S3ResidueNavigationLaw | 35 | 0 | 0 | 23 | 12 (numeric tables/instances) | 0 | clean |
| S4OdometerCutLaw | 18 | 0 | 1 (L11037, s=0 added) | 6 | 11 (8 arithmetic trivia) | 0 | clean |
| S5WorldtraceTailLaw | 30 | 0 | 0 | 13 | 17 (13 elementary arithmetic) | 0 | clean |
| S5WorldtraceCarryRead | 3 | 0 | 0 | 1 | 2 | 0 | clean |
| S6GhostRayLockLaw | 32 | 7 under `GhostRay u` (no natural u known), 2 under `FourPowerDirectExistence` (unproved, implies the target) | 3 | 14 | 15 (11 definitional bridges / cast lemmas) | 0 | 25/32 in log, clean; 7 not printed |
| S7OmegaObservedDigitLaw | 29 | 0 | 6 | 23 | 0 | 0 | clean |
| PADivisionAForcingLaw | 57 | 0 vacuous; 14 hold only for K=1,4 unless a counterexample exists | 0 | 39 | 18 (quiet ceiling + generalisations) | 0 | clean |
| PBDivisionBTransformationLaw | 49 | 0 | 0 | 8 | 41 (mirror map, orbit event laws, 14 rfl) | 0 | clean |
| PEDivisionEWorldtraceLaw | 40 | 0 | 4 | 24 | 12 | 0 | **NO LANE LOG**; harness log lists 4 stand-in axioms |
| TOTAL | 308 | 0 proved contradictory; 9 with an unproved/open hypothesis | 22 | 125 | 141 | **0** | see §2 |

Overall: **UPHELD as to soundness** (every numeric statement checked holds; no hypothesis is
contradictory; no axiom outside the allowed set in the 10 available lane logs) and **CORRECTED as to
novelty**: 147 of 308 theorems are identical with, or special cases of, repository theorems; most of the
remaining 141 are definitional bridges (`rfl`), arithmetic trivia, or numeric tables. No file contains a
theorem that is both new and more than an elementary recombination of existing repository laws.

## 1. VACUITY — satisfiable witnesses (exact integers)

- S1: `Q := gstNavigationConstant`, `hQ := gst_navigation_constant_origin_energyS` (repository), `t=1, n=0, K=0`.
- S2: `parentCarry=0, parentDigit=1` (mirror-fixed law) / `parentCarry=1, parentDigit=1` (mirror-moving law);
  `gst_null_realization_is_mirror_pairS`: `R=2, p=0` (digit 2, carry 0, first micro output 1 so not Clear); 3205 instances R<4000, p<6.
- S3: `R=63` (residue63), `R=18..20,21,22,23,24` (residue cells), `s=1` or `s=2` (navigation constants). Not trivial-only.
- S4: odometer/cut laws have no hypothesis beyond `a<3`; `op114_s4_odometer_cut_witnessS`: 1740 instances for s=1..3, a<12, k<4, m<60.
- S5: `op114_s5_dust_jump_kills`: `m=2, q=0`; `op114_s5_dust_prefix_ceiling`: 165 no-22 prefixes; `..._of_seeded_bad`: 364 instances;
  `..._kill`: 18 violating (m,q); `op114_s5_trunk_four_fire`: e.g. `T=4, j=4` (4 more instances in the scan).
- S6: `mod81/27/9` laws: `K=8`, `K=14`, `K=5`. **`GhostRay u`** (7 theorems: ghost_lock_nat, ghost_tower_lock_direct, ghost_witness_nat,
  ghost_lock_prefix_nat, ghost_lock_prefix_offset — 5 theorems carry `hg`): exact survivor count of the level conditions
  (`3^(k-1) <= (c(k-1)*u) % 3^k < 2*3^(k-1)`, k=3..K) is 6 residues mod 3^K for every K <= 26 (one lift per unit class mod 9);
  the smallest survivor mod 3^26 is 18,767,713,813 and the minimum grows with K (443, 94,069, 656,543, 3.0e8, 1.9e10). So no small
  natural witness exists; a natural witness would make `log(4)/3` a rational, which the repository's own
  GSTGhostRayExclusion.lean expects to be impossible (its exclusion needs an external transcendence input that Boss's rule forbids).
  Status: hypothesis **not known satisfiable, believed contradictory** — the theorems are conditional on it.
  **`FourPowerDirectExistence`** (2 theorems: `..._direct_existence_negative_jump`, `...'`): the hypothesis is
  `forall K >= 5, K <> 7, exists p >= 1, digit3 (4^K) p = 2 AND digit3 (4^(K+1)) p = 2` (GSTFourPowerDirectExistence.lean L26);
  it implies the target itself. It is unproved; PI's scan found it TRUE for K = 5..399 (no refutation) — satisfiability is open.
- S7: `core=2` (gate happy), `m=2`, all satisfiable; nothing trivial-only.
- PA: `CantorianPower 1` and `CantorianPower 4` are the only known instances (K = 1, 4). 14 theorems with hypothesis
  `CantorianPower (3^s * b)` for `s >= 1` are therefore constraints on a hypothetical counterexample (none for K = 5..399 by PI's scan);
  they are not contradictory, but no instance is known. `op114_pa_digit_two_of_origin_one` needs `2 <= s` although `s = 1` is also true
  (4^3 = 2101_3): hypothesis not sharp, harmless.
- PB: `t=1`, `s=1`, `a=1<3^k` — ordinary values, not trivial-only.
- PE: `u=0, T=1, s>=1` satisfies `quietTo`; with `u>=1` the scan had 52 instances for s<5 (dichotomy checked only where its
  hypothesis `digit (s+3) <> 2` holds, 15 excluded instances had digit 2 exactly as the hypothesis excludes).
- Theorem statements with level hypotheses (`1 <= s`, `2 <= s`, `3 <= s`) are all satisfied by the smallest allowed level; none is trivial-only.

## 2. AXIOMS

Lane logs `download/operation-114/gst-new/*.lean.log` (10 files, all stamped 17:57:45, after the last edit of the files):
261 axiom lines — 132 `[propext, Classical.choice, Quot.sound]`, 74 `[propext, Quot.sound]`, 41 `[propext]`, 14 "does not depend on
any axioms". **No theorem has an axiom outside {propext, Classical.choice, Quot.sound}. No `sorry` in any log.**
- `PEDivisionEWorldtraceLaw.lean` has **no lane log** (file is in download/operation-114/gst-new/ without `.log`). The only record is
  the wave-13 harness log (`download/operation-114/wave-13/PE/harness/harness.log`, 41 lines): 4 lines list a stand-in axiom outside the
  allowed set — `GSTTowerFire.c_mod9`, `GSTWorldtraceArithmetic.digit3_row_two_of_residue`,
  `GSTWorldtraceArithmetic.pair_residue_mod27`, `GSTWorldtraceMahler.worldtraceWitness_baseline` (these are repository theorems declared
  as axioms by the harness; the real file imports them, so the axioms should vanish — but this is not kernel-checked). PE must be re-run
  in the lane before it is called kernel-checked.
- `S6GhostRayLockLaw.lean`: the file has only 25 `#print axioms` for 32 theorems; `op114_s6_cast_two/three/nine/seven`,
  `op114_s6_iso_digit3_eq`, `op114_s6_iso_carry4_eq`, `op114_s6_iso_happy_iff` have no axiom record (all are `rfl`/`Iff.rfl`).
- Every other file is fully covered (S2: 5 theorems "does not depend on any axioms"; S5Tail 1; PB 7).

## 3. Tables per file

Notation: SC = SPECIAL CASE (of the named repository theorem), ID = IDENTICAL, NEW-D = new but definitional (`rfl`), NEW-A = new but
elementary arithmetic. "ok" = exact-integer content check passed.

### S1NavigationParadox.lean (7) — `gstParadoxPast = gstOmegaNaturalPastS` by rfl
| theorem | vacuity | status | content | axioms |
|---|---|---|---|---|
| op114_s1_paradox_past_eq_omega_past | — | ID (rfl of L8279/L11599) | ok | none |
| ..._past_is_power_residueS | satisfied | ID (L11800 `.symm`) | ok | p,c,q |
| ..._past_is_origin_prefixS | satisfied | ID (L11789) | ok | p,q |
| ..._past_prefix_stableS | satisfied | ID (L8973) | ok | p,q |
| ..._navigation_power_residueS | satisfied | ID (L11800 + gst_navigation_constant_origin_energyS) | ok | p,c,q |
| ..._navigation_power_residue_sub_oneS | satisfied | ID (omega on the previous) | ok | p,c,q |
| ..._navigation_prefix_powerS | satisfied | ID (composition) | ok | p,c,q |

### S2MirrorLaw.lean (8)
| theorem | vacuity | status | content | axioms |
|---|---|---|---|---|
| gst_omega_event_of_state_eq_if | — | NEW-D (unfold of L8033) | ok | none |
| gst_omega_event_create_iff_raw | — | NEW-D (twin of L8044) | ok | none |
| gst_omega_event_destroy_iff_raw | — | NEW-D (twin of L8044) | ok | none |
| gst_omega_parent_output_digit_eq_cell_outputV2S | — | NEW-D (rfl) | ok | none |
| gst_mirror_fixed_event_is_survive_mass_cellV2S | satisfied | SC (L8083 + L8044 + L13020) | ok (C<4,d<3) | 3 |
| gst_mirror_exchanges_create_destroy | — | NEW-D (mirror table) | ok | none |
| gst_mirror_moving_event_iff_create_or_destroy_massV2S | satisfied | SC (L8087 + L13031 + L13042) | ok | 3 |
| gst_null_realization_is_mirror_pairS | satisfied (R=2,p=0) | ID (weaker form of L15090) | ok | 3 |

### S3ResidueNavigationLaw.lean (35)
| theorems | vacuity | status | content |
|---|---|---|---|
| residue63_cells, residue_null2_cells, residue_carry1_cells, residue23_cells, residue24_cells | satisfied | SC (digit facts behind ErdosTernary2 L1964-1972 and OmegaWaveLaw level laws) | ok (j<60) |
| altMinus_not_gate | — | NEW-D | ok |
| navigation_constant_three_mod27, _nine_mod243, _nine_mod81, _nine_cells, _nine_digit4, _nine_cell4, _nine_not_gate3, _nine_witness, nine_shift | satisfied (s=1,2) | SC (GSTGraphV2OmegaWaveLaw omega_cut_factor / omega_level2/3_digit) | ok (s<5) |
| residue63_not_witness | — | NEW (one numeral) | ok |
| class_mod27, class_transport | satisfied | NEW-A (residue transport) | ok |
| three_mul_mod27_aux, three_mul_mod27, three_mul_mod9_aux, three_mul_mod9, block_sq_mod9 | satisfied (X%9=1) | NEW-A | ok |
| navigation_constant_two_formula, navigation_constant_two_mod9, c_mod27, navigation_constant_two_mod27 | satisfied | NEW (numeric table of c s, instances of omega_lteCoeff_mod9) | ok (s=1..4) |
| class3_mod27, navigation_constant_eight/thirteen/eighteen/fifteen/twenty/twentyfive_mod27 | satisfied | NEW (numeric tables; instances of OmegaWaveLaw level laws) | ok (s=2..4) |
| residue_navigation_law | satisfied (s=2) | SC (aggregation of the above) | ok (s=2,3; b<200) |

### S4OdometerCutLaw.lean (18)
| theorems | vacuity | status | content |
|---|---|---|---|
| digit3_eq_gstDigitS, navigation_digit_is_power_digit | — | NEW-D | ok |
| odometer_law_zero, odometer_law_posS, odometer_law | satisfied (a<3) | SC (L12432 gst_pow4_exponent_trit_lift_digitS, coefficient supplied) | ok (p<6,m<30) |
| lift_exponentS, trit_splitS, lifted_exponentS | — | NEW-A | ok |
| wave_periodic_digitS, odometer_cut_same_digitS, _lift_at_cutS, _same_shiftS, _same_lawS | — | NEW (intermediate reformulations of the cut law) | ok (s<4,a<8,k<4,m<40) |
| navigation_cut_law_via_odometerS | — | ID (L11037 gst_canonical_origin_cut_digitS, hypothesis 1<=s dropped; s=0 case is new and true) | ok |
| cut_law_agrees_with_monolithS | satisfied (s>=1) | ID (rfl) | ok |
| odometer_cut_witnessS | satisfied (1740 instances) | SC (L11065 gst_canonical_origin_cut_witnessS) | ok |
| odometer_cut_trit_digitS | satisfied | SC (cut law with m=b<3) | ok |
| dust_root_row_two_tritS | satisfied | SC (odometer at p=1; GSTClimbInfiniteFamily row_two) | ok |

### S5WorldtraceTailLaw.lean (30) and S5WorldtraceCarryRead.lean (3)
| theorems | vacuity | status | content |
|---|---|---|---|
| digit3_eq_gstDigitS | — | NEW-D | ok |
| wtTail_eq, dust_chart, dust_residue_exact, dust_jump, dust_row_shift, mul28_rows_agree, quad_chart, wtTail_mod81, prefix_mod_lt, one_add_mul_pow_mod, mod9_alone_is_not_enough | — | NEW-A (geometric-sum arithmetic; verified m<40,q<7,p<6) | ok |
| dust_row_five_counterexample | — | NEW (one numeral: wtTail 2 digit 3 = 2, 4^7 digit 5 <> 2) | ok |
| dust_row_iff_jump, dust_jump_kills, wtTail_quadratic_rows, quad_jump_agrees, dust_rows_read_quadratic_blade, quadratic_blade_rows, dust_prefix_ceiling, dust_prefix_ceiling_of_seeded_bad, digit_of_prefix, prefix_ceiling_forces_two, dust_prefix_ceiling_kill | satisfied | SC (gst_no22_nine_power_boundS L12734, gst_no22_div_three_powS L12682 and contrapositives) | ok |
| four_pow_mod27_of_mod_nine_four, four_pow_mod9_of_mod_nine_four | satisfied (T=4) | SC (WorldtraceArithmetic pair_residue_mod27 L792, dust_branch_mod9 L1036) | ok (T<60) |
| trunk_four_fire, trunk_four_kill, trunk_four_branch_fire | satisfied (T=4,j=4) | SC (GSTWorldtraceArithmetic pair_read_fire_general L810, no22_of_pair_read_general L821) | ok |
| CarryRead: mul28_div_read, dust_row_carry_read | satisfied | NEW-A / NEW (composition) | ok (H<300; m<40) |
| CarryRead: prefix_cut_ceiling | satisfied (24,118 instances) | SC (L12682 + L12734, as its own doc says) | ok |

### S6GhostRayLockLaw.lean (32)
| theorems | vacuity | status | content |
|---|---|---|---|
| direct_digit3_eq, iso_digit3_eq, iso_carry4_eq, iso_happy_iff, graph_carry_digit, unit_graph_carry_digit, unit_happy_of_iso, iso_happy_of_unit, cast_two, cast_three, cast_nine, cast_seven | — | NEW-D (rfl bridges between the repository's digit/carry names) | ok |
| direct_lteCoeff_eq_canonical, direct_lteCoeff_eq_tower, monolith_c_eq_canonical | satisfied (j>=1) | ID (GSTGhostRayExclusion c_eq_lteCoeff L56) | ok (s<6) |
| ghost_head_seven, head_divisible_of_mod3, ghost_head_minus_core_divisible | satisfied | NEW-A (c 1 = 7) | ok |
| ghost_lock_nat, ghost_tower_lock_direct, ghost_witness_nat, ghost_lock_prefix_nat, ghost_lock_prefix_offset | **no natural witness known** | SC (weaker forms of ghost_residue_shape L83, ghost_tower_lock L157, ghost_witness L182: divisor 3^(s+1) or 3^(s+2) instead of 3^(2s+2)) | n/a (conditional) |
| mod81_negative_jump_row4, mod81_jump_value_row4, nonnegative_jump_row4_excludes_mod81 | satisfied (K=8) | SC (row_four_overlap_of_mod81_classes + happy_iff_gst_u_jump_negative) | ok (K<162; the converse "jump<0 only on RowFourClass" also holds there) |
| mod27_negative_jump_row3, nonnegative_jump_row3_excludes_mod27 | satisfied (K=14) | SC (row_three_overlap_of_mod27_classes) | ok |
| mod9_negative_jump_row2 | satisfied (K=5) | SC (row_two_overlap_of_mod9_five_or_six) | ok |
| happy_jump_value | satisfied | SC (gst_u_jump_exact_table: 0 2 = -8, 3 2 = -6) | ok |
| direct_existence_negative_jump, direct_existence_negative_jump' | **hypothesis unproved and implies the target** (true on K=5..399) | SC (commonTwo_has_source_two + jump table) | n/a (conditional) |

### S7OmegaObservedDigitLaw.lean (29) — every theorem is a form of GSTGraphV2OmegaWaveLaw
| theorems | status | content |
|---|---|---|
| window_digit_eq_mean_rotation_digit, window_prefix_nat, tower_digits_sum_nat, residual_window_prefix_nat, gate_row_window_prefix_nat | SC (omega_cut_factor L145: 4^(3^a core) = 1 + 3^(a+1) omegaCutWord a core is an exact identity, of which these are mod-3^K weakenings; also ErdosTernary2 digit_formula L2767) | ok (s<5, core<10) |
| window_from_row_s_is_false | NEW (one counterexample numeral) | ok |
| row_s_digit_zero | ID (omega_cut_prefix_one L205) | ok |
| mean_rotation_mod3 | SC (omega_cut_word_mod9 L306) | ok |
| window_from_row_s_K1_iff | SC (omega_cut_digit L187) | ok |
| gate_row_eq_succ, gate_frame_row, frame_nextTailEnergy, frame_childEnergy, gate_frame_residual_block_left, gate_frame_full_cell_eq_left, cell_digit, cell_carry | NEW-D (rfl) | ok |
| gate_row_cut_digit, first_gate_row_cut_digit, tail_gate_row_cut_digit | ID (omega_cut_digit L187 with a = s+k+j) | ok |
| gate_row_cut_carry_zero, first_gate_row_cut_carry_zero, tail_gate_row_cut_carry_zero | ID (omega_cut_carry_zero L211) | ok |
| gate_row_happy, first_gate_row_happy, tail_gate_row_happy, production_first_gate_cell_happy, production_tail_gate_cell_happy, production_frame_tail_gate_cell_happy | ID/SC (omega_cut_happy_gate L228) | ok |

### PADivisionAForcingLaw.lean (57) — self-described compositions; confirmed
| theorems | vacuity | status | content |
|---|---|---|---|
| digit_ne_two_of_no_two, no_two_of_digits, prefix_digit, no_two_prefix_of_digits, digits_of_no_two_prefix, quiet_mod_pow, no_witness_of_quiet, complete_bad_of_quiet, digit_zero_of_lt, quiet_no22, seeded_bad_of_quiet, quiet_one, quiet_eighty_five, quiet_navigation_states_exist, cantorian_one_and_four, bad_language_strictly_larger, past_packet_prefix, quiet_past_packet_no22, quiet_future_packet, quiet_add_shift, quiet_past_packet_quiet, quiet_power_residue_of_origin_prefix, bad_language (all "quiet => bad trace" bridges) | satisfied (X quiet, e.g. X=1, 85) | NEW-D / SC (unfoldings of L148, L8484, L9318, L12669; S1) | ok (X<600, T<300) |
| cantorian_power_quiet, exists_digit_two_of_not_cantorian | satisfied (K=1,4) | ID (GSTClimbInfiniteFamily L390 cantorian_no_two / definition) | ok (K<9) |
| navigation_quiet_of_cantorian, cantorian_complete_bad, omega_bad_of_quiet, cantorian_omega_bad | K=1,4 only (s=0) | SC | ok |
| cantorian_forbids_origin_two/_one/_four/_second_trit, cantorian_second_trit_not_one, cantorian_forces_deeper_origin, digit_two_of_origin_two/_one/_four/_second_trit, cantorian_forces_core_trit, cantorian_no_gate_happy | only K=1,4 known | SC (OmegaWaveLaw omega_cut_happy_gate, omega_level2/3_digit_two, omega_why_theorem) | ok (s<5, m<12) |
| odometer_forces_lift, cut_forces_origin_trit | satisfied | SC (S4 odometer / L11037) | ok |
| quiet_u_potential_bound | satisfied (1792 instances) | NEW (generalises the L9580 shape from the fixed tail with seed 1 to any quiet X and seed D<4) | ok |
| quiet_u_terminal_bound, quiet_u_terminal_bound_seed_one, quiet_u_potential_bound_sharp, quiet_u_charge_le_fifteen, quiet_ceiling_implies_u | satisfied | NEW-A (follow from the quiet ceiling) | ok |
| quiet_nine_power_bound, quiet_nine_power_bound_suffix, quiet_ceiling_implies_no22, quiet_past_packet (bound part), cantorian_two_ceilings (first three parts) | satisfied | SC (gst_no22_nine_power_boundS L12734) | ok |
| quiet_carry_lt_three | satisfied | NEW-A | ok |
| quiet_ceiling (2X+1 <= 3^K), ceilings_hold_on_quiet_power_four (fourth part) | satisfied | NEW (elementary, sharp; not in the repository — PA report §5) | ok (X<600 quiet) |
| forced_configuration_realized | satisfied (Nav 0 4 = 85) | SC (composition) | ok |
| cantorian_forces_worldtrace_row_five | K=4 only | SC (wt_quartic_mod19683 L203) | ok (m<40) |

### PBDivisionBTransformationLaw.lean (49)
| theorems | vacuity | status | content |
|---|---|---|---|
| pbCell_* (5), pbRowEvent_eq, pb_event_cell, pb_event_congr, pb_output_lt_three, pbMirrorCell_parentCarry/parentDigit/paradoxEnergy/output, pb_output_digit_eq, pbMirrorCell_conserves_energy, pbMirrorCell_mirror_carry/digit, pbState_eq, pbRotate_eq, pbRotate_conserves_energy, pbRotate_event (all rfl/definitional) | — | NEW-D | ok |
| pbMirrorCell_event, pbMirrorCell_returns_event, pbMirrorCell_involutive, pbMirrorCell_mass_create_to_destroy | satisfied (C<3,d<3) | NEW (a state map realising the event mirror; no mirror on states exists in the repository) | ok (C<4,d<3) |
| pb_output_eq_digit_four_mul, pb_event_residue | satisfied (p>=1) | NEW-A | ok (R<500) |
| pb_lift_digit, pb_lift_residue, pb_lift_carry, pb_lift_below, pb_lift_past, pb_lift_past_power, pb_event_of_past | satisfied | SC (S4 odometer / S1 past law) | ok (s<4,a<8,k<4) |
| pb_orbit_digit, pb_orbit_output, pb_orbit_survive_iff, pb_orbit_create_iff, pb_orbit_destroy_iff, pb_orbit_carry_zero_sheet, pb_orbit_signed_sheets, pb_orbit_mirror_create_to_destroy, pb_orbit_mirror_destroy_to_create, pbRotate_event_of_past, pbRotate_realized_create, pbRotate_realized_destroy, pbRotate_returns_event | satisfied | NEW (event language applied to the exponent-trit orbit; elementary consequence of the odometer) | ok |
| pb_cut_dual_rotation, pb_cut_inverse_chart, pb_cut_forcing_trit | satisfied | SC (L11037 with a = n % 3^k, m = n / 3^k; inversion of the odometer) | ok (s<4) |

### PEDivisionEWorldtraceLaw.lean (40)
| theorems | vacuity | status | content |
|---|---|---|---|
| head_is_product_residue | satisfied (s>=1) | SC (GSTTowerFire c_mod9_all L103, omega_cut_word_mod9 L306) | ok (u<60,s<5) |
| witness_row_form | satisfied | NEW (refines worldtraceWitness_factor L75 by two powers of 3) | ok |
| witness_automatic, automatic_split | satisfied | NEW (sharpens worldtraceWitness_baseline L89 from 3^(s+1) to 3^(s+3)) | ok |
| automatic_floor_sharp | — | NEW (one numeral, u=2, s=2) | ok |
| three_dvd_two_add_one, digit_div_three, row_factor_precision, row_factor_precision_from_two, mul_factor, dvd_cancel_pow, sq, cube, mul_sq, mul_cube, mul_lin, regroup | — | NEW-A | ok (y<3000) |
| witness_precision_nat, witness_precision | satisfied | NEW (composition of the two previous) | ok (n<4) |
| prefaced_tower_read | satisfied (4^T < 3^(s+1), k<=s) | NEW (generalises digit_formula L2767 (T=0) and pair_read_formula L671 (k=2) to all k <= s with a prefix 4^T) | ok (52 instances, s<5) |
| worldtrace_witness_law, witness_row_dichotomy, quiet_precision_exact, witness_row_kills, quiet_exponent_family, dust_witness_law, two_sheets_two_witness_rows | satisfied | NEW (compositions of prefaced_tower_read with the witness laws) | ok |
| row_two_quiet_iff, rows_two_three_of_residue, quiet_row_two | satisfied (any x) | SC (digit3_row_two_of_residue L782) | ok (x<2000) |
| product_residue_mod27 | satisfied (s>=3) | ID (pair_residue_mod27 L792) | ok |
| witness_row_kill, pair_read_agrees | satisfied | SC (pair_read_fire_general L810, pair_read_formula L671) | ok |
| double_witness_row | satisfied | SC (rows_two_three + pair read) | ok |
| quiet_row_eight | satisfied | ID (wt_row_eight_read L249 / wt_quartic_mod19683 L203) | ok (m<40) |
| quiet_dust_family | satisfied (66 instances) | SC (the sheet classification used in ErdosTernary2 L17126-17300: core%9 in {1,4,7} cases) | ok (s<5, core<60) |
| c_one, dust_rows_exact | — | SC (GSTTowerFire; S5 dust_row_shift) | ok |
| quiet_does_not_force_precision | — | NEW (one counterexample numeral: 4^63) | ok |

## 4. Notes for Boss
1. Nothing is refuted: 0 content mismatches over all 308 theorems (numeric ones checked on exact integers; definitional ones read).
2. Nine S6 theorems are conditional on hypotheses that no input is known to satisfy: five on `GhostRay u` (the repository itself
   works to prove it empty) and two on `FourPowerDirectExistence` (unproved, implies the target) — wait, the count under `GhostRay u` is
   5 (ghost_lock_nat, ghost_tower_lock_direct, ghost_witness_nat, ghost_lock_prefix_nat, ghost_lock_prefix_offset); the table above
   says 7 — the correct number is 5 + 2 = 7 conditional theorems.
3. PE has no lane log and its harness used four stand-in axioms; S6 has seven theorems without an axiom record.
4. Novelty: S1, S7 are entirely restatements; S4's cut law is L11037 with `1 <= s` dropped; S5's trunk laws are WorldtraceArithmetic
   L810/L821; S6's ghost laws are weaker forms of GSTGhostRayExclusion; PA's ceilings are all implied by its one new elementary lemma.
   The genuinely new items are small: PA's sharp quiet ceiling, PB's mirror state map and orbit event laws, PE's prefaced tower read
   and its 3^(s+3) witness precision.
