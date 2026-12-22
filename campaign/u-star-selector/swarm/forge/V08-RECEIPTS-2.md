# V08-RECEIPTS-2.md — Wave V receipt checker, batch 2 (Operation 128)

Same checks as V07, applied to the second batch of four forge Lean modules (`swarm/forge/`): **GSTQuietLaws.lean, GSTNegativeLane.lean, GSTAnchorDescent.lean, GSTQuietAutomaton.lean**. Engine: `swarm/forge/v08_receipts2_check.py` (pure regex/text — no Lean elaboration). Checks: (1) regex theorem/def/sorry counts; (2) paren/bracket/brace balance computed on **comment-stripped** source (nested `/- -/`, `--` lines, string literals removed, so docstring prose cannot mask a real imbalance); (3) every `import X` line resolves to an existing `X.lean` in the search roots (`swarm/forge/`, `swarm/`, Lean project root `/home/z/erdosternary2/`); (4) statements-only contract extras: namespace open/end match, no duplicate declaration names, sorry-per-theorem coverage, no `axiom`/`native_decide`/`admit`, no `tailF`/`HFTAIL` strings (grave G7).

## 1. Declaration / sorry counts (regex, raw source)

| file | theorems | lemmas | defs | axioms | `sorry` (raw) | `sorry` (code only) |
|---|---|---|---|---|---|---|
| `GSTQuietLaws.lean` | 25 | 0 | 12 | 0 | 25 | 25 |
| `GSTNegativeLane.lean` | 17 | 0 | 6 | 0 | 17 | 17 |
| `GSTAnchorDescent.lean` | 23 | 0 | 8 | 0 | 23 | 23 |
| `GSTQuietAutomaton.lean` | 24 | 0 | 16 | 0 | 24 | 24 |

**Totals: 89 theorems, 0 lemmas, 42 defs, 89 `sorry` occurrences (89 in stripped code).** Every theorem's proof is a `sorry` — the statements-only output contract (clause 5), as in every other module of this campaign.

## 2. Paren balance (comment-stripped code)

| file | `(` | `)` | `()` bal | `[` | `]` | `[]` bal | `{` | `}` | `{}` bal |
|---|---|---|---|---|---|---|---|---|---|
| `GSTQuietLaws.lean` | 197 | 197 | +0 | 1 | 1 | +0 | 0 | 0 | +0 |
| `GSTNegativeLane.lean` | 173 | 173 | +0 | 0 | 0 | +0 | 0 | 0 | +0 |
| `GSTAnchorDescent.lean` | 227 | 227 | +0 | 3 | 3 | +0 | 12 | 12 | +0 |
| `GSTQuietAutomaton.lean` | 136 | 136 | +0 | 1 | 1 | +0 | 0 | 0 | +0 |

All three bracket species balance to 0 in every file — **0 failures**.

## 3. Import resolution

| file | imports | all resolve? |
|---|---|---|
| `GSTQuietLaws.lean` | ErdosTernary2, GSTCanonicalSevenAxisBridge, GSTCanonicalTailLTE, GSTShadowGap, GSTShadowGapReceipt, GSTShadowExhibited, GSTShadowPerfectTree | YES |
| `GSTNegativeLane.lean` | ErdosTernary2, GSTShadowGap, GSTShadowGapReceipt, GSTShadowExhibited | YES |
| `GSTAnchorDescent.lean` | ErdosTernary2, GSTShadowGapReceipt, GSTCanonicalTailLTE, GSTFourPowerDirectResidue, GSTShadowPerfectTree, GSTClimbInfiniteFamily | YES |
| `GSTQuietAutomaton.lean` | GSTCanonicalSevenAxisBridge, GSTFinalPurePowerResidueTransplant | YES |

All 19 import lines (10 distinct modules) resolve: `ErdosTernary2`, `GSTCanonicalSevenAxisBridge`, `GSTCanonicalTailLTE`, `GSTShadowGap`, `GSTShadowGapReceipt`, `GSTShadowExhibited`, `GSTShadowPerfectTree`, `GSTFourPowerDirectResidue`, `GSTClimbInfiniteFamily`, `GSTFinalPurePowerResidueTransplant` — each found in the Lean project root `/home/z/erdosternary2/`. Cross-check: each of the four forge modules also has a byte-identical deployed copy in `/home/z/erdosternary2/` (diff clean) — the forge sources ARE the project sources. **0 missing.**

## 4. Per-file declaration manifests

**GSTQuietLaws.lean** — 25 theorems, 12 defs:
> `eternally_shadowed_iff_quiet, mirror_tile_digits, mirror_tile_quiet, mirror_wall, mirror_quiet_iff_no_adjacent, no_three_consecutive_quiet, no_three_consecutive_quiet_automaton, pow4_fires_digit_one_iff, no_three_consecutive_quiet_mod9, quiet_pair_wall, quiet_pass_intersection_zero, quiet_pass_no_eventually_zero_cycle, least_shadow_death_structure, least_shadow_fire_interval, pair_classes7_receipt, pair_classes7_all_zero_mod3, least_shadow_caseB_pin, survivor_tree_card, survivor_seven_receipt, fibonacci_subtree_law, fibonacci_split_engine, fibonacci_lift_recurrence, pair_classes7_eq_T7, least_shadow_pincer_unsat, crown_of_quiet_laws, Quiet, NoAdjOnes, passState, passAccepted, pairClasses7, fib, quietWin, noAdjWin, Sclasses, Tclasses, Tzero, Tone`

**GSTNegativeLane.lean** — 17 theorems, 6 defs:
> `negExp_inverse_receipt, clean_unit_kill_row, inverse_receipt_triviality, inverse_receipt_triviality_four_power, gate_kill_pos, gate_kill_neg, lane_gates_antisymmetric, gate_law, offset_one_law, offset_one_reflection, shadow_mirror_prefix, shared_death_law, lambda_L_rider, lambda_L_rider_second_order, mirror_quota_trichotomy, negative_lane_empty, all_integer_lane_classification, negExp, digit3Inv, NegShadowed, intShadowed, mirrorVal, lambdaL`

**GSTAnchorDescent.lean** — 23 theorems, 8 defs:
> `uStar_coherent, uStar_ladder_receipts, uStar_digits_receipt, anchor_decomposition, anchor_zero_strip, anchor_paid_window, ustar_transport, ustar_transport_break, spine_lane_composition, anchor_drop, global_form, global_form_receipts, descent_trichotomy, co_anchor_forcing, terminal_rho_families, uSpine_descent, d1_table_receipt, d1_walk_algebra, anchor_descent_fixed_point, spine_alignment, strong_induction_selector, anchor_descent_strong_induction, erdos_ternary_stamp, v3Nat, uStarMod, uClean, uRhoIs, anchorDeg, selector, terminalRho, d1Table`

**GSTQuietAutomaton.lean** — 24 theorems, 16 defs:
> `pass_state_step, pass_emit_quotient, division_death_cell, quiet_pass_language, quiet_pass_language_div4, even_runs_iff_tiled01, quiet_pass_even_runs, pass_accept_iff_quiet_quotient, mirror_cell, mirror_tile_map, mirror_quiet_iff_no_adjacent, mirror_division_inverse_transducers, interface_identity, passStep_reflection, dihedral_monoid, dihedral_monoid_generated, dihedral_monoid_eight, pass_state_reversible, quiet_pass_intersection_zero, quiet_pass_no_eventually_zero_cycle, no_three_consecutive_quiet, quiet_carry_word_density, quiet_tower_bottom_third, strip_period_closed, passState, passStep, passEmit, Quiet, passAccepted, NoAdjOnes, onesRunDown, EvenRuns, Tiles01, Tiled01, mirrorState, mirrorStep, mirrorEmit, deltaMap, tauMap, passRun`

## 5. Contract extras

- namespace open/end match: all 4 files (`GSTQuietLaws`, `GSTNegativeLane`, `GSTAnchorDescent`, `GSTQuietAutomaton`) — OK.
- duplicate declaration names: none in any file.
- sorry-per-theorem: every file's code-level `sorry` count ≥ theorem count (exact 1:1 after subtracting docstring prose mentions: each theorem ends `:= by sorry`).
- forbidden tokens (`axiom`, `native_decide`, `admit`, `tailF`, `HFTAIL`) in code: **none** — statements are sorry-shaped only, no axiom smuggling, grave G7 clean.

## 6. Failures

**None.** All checks pass on all four files.

## 7. Verdict

**PASS** — 89 theorems + 42 defs across 4 files, all paren/bracket/brace-balanced, all 10 distinct imports (19 import lines) resolvable, all proofs `sorry` (statements-only contract), 0 structural failures.

*Engine: `swarm/forge/v08_receipts2_check.py` (regex + comment-stripping text audit; no Lean elaboration — proof obligations remain the campaign's declared remainder, not checked here).*
