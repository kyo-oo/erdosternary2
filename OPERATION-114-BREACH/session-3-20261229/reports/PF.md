# PF — Division F: unified equations and carry geometry (Operation 114, session 3, wave 13)

Seat PF. GST-only law builder. Repository mathematics only (ErdosTernary2.lean and the root files it
imports). Lean 4.33.0-rc2, core tactics. Deliverables:

- `erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/PFDivisionFCarryGeometryLaw.lean` (45 theorems, 583 lines)
- `erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new/PROBESPF.lean` (compile-lane probes)
- seat directory `operation-114/wave-13/PF/` (harness, scripts, copy of the law file)

Label summary: all laws below are PROVED (Lean composition proofs, harness-checked at 0 errors; the file
itself awaits the Mathlib compile lane) and VERIFIED by exact integers before the Lean was written.

## 1. EXACT PROPOSED THEOREMS (every hypothesis named)

Vocabulary of the repository: `digit3 R p = R / 3^p % 3` and `carry4 R p = (4 * (R % 3^p)) / 3^p`
(GSTCanonicalSevenAxisBridge.lean L22, L25); the ×4 carry automaton `outDigit C d = (C + 4*d) % 3`,
`nextCarry C d = (C + 4*d) / 3` (GST2DMixedEmergence.lean L20, L23); `HappyCell C d := d = 2 ∧ (C = 0 ∨ C = 3)`
(GSTU2DEventTransport.lean L11); cell mass `gstCellMassV2S C d = C + 4*d` (ErdosTernary2.lean L13005).
A cell is the pair `(carry4 R p, digit3 R p)` at row `p` of the sheet `R`; "quiet" means digit ≠ 2.
The theorems hold for every natural `R`; the power form is `R = 4^K`.

- **F-A (unified cell equation).** For all `R p`: `carry4 R (p+1) = (carry4 R p + 4 * digit3 R p) / 3`
  (`op114_pf_cell_vertical`), `digit3 (4*R) p = (carry4 R p + 4 * digit3 R p) % 3` (`op114_pf_cell_horizontal`),
  and the charter's vertical balance at `h = 1`: `carry4 R p + 4 * digit3 R p = digit3 (4*R) p + 3 * carry4 R (p+1)`
  (`op114_pf_cell_mass`, from `gst_cell_mass_conservationV2S`).
- **F-B (quiet move table).** Hypothesis `digit3 R p ≠ 2`. Conclusion: the next carry is `0`, `1` or `2`
  (never `3`), and exactly: `0` for cells `(0,0),(1,0),(2,0)`; `1` for `(3,0),(0,1),(1,1)`; `2` for `(2,1),(3,1)`
  (`op114_pf_quiet_move_table`). CREATE read: `digit3 (4*R) p = 2 ↔ (carry, digit) ∈ {(2,0),(1,1)}` (masses 2, 5;
  `op114_pf_quiet_create_iff`, from `gst_cell_create_iff_massV2S`).
- **F-C (carry-three entry law).** For all `R p`: `carry4 R (p+1) = 3 ↔ (digit3 R p = 2 ∧ carry4 R p ≠ 0)`
  (`op114_pf_carry_three_entry`); `carry4 R (p+1) = 2 ↔ ((digit3 R p = 1 ∧ 2 ≤ carry4 R p) ∨ (digit3 R p = 2 ∧ carry4 R p = 0))`
  (`op114_pf_carry_two_entry`); `carry4 R (p+1) = 0 ↔ (digit3 R p = 0 ∧ carry4 R p ≠ 3)` (`op114_pf_carry_zero_entry`).
- **F-D (the four-cell quiet band — the carry-geometry law).** Hypothesis `hQ : ∀ q ≤ P, digit3 R q ≠ 2`.
  Conclusions: (i) for every `p ≤ P`, `carry4 R p ≤ 1 ∧ digit3 R p ≤ 1` — the visited cells are among
  `(0,0), (1,0), (0,1), (1,1)` (masses 0, 1, 4, 5); the cells `(2,0), (3,0), (2,1), (3,1)` are never visited below a
  digit two (`op114_pf_quiet_band`); (ii) **the quiet-prefix unified equation** `carry4 R (p+1) = digit3 R p` for every `p < P`:
  the carry of the next row IS the digit of the current row (`op114_pf_quiet_carry_is_previous_digit`); (iii) the four listed
  moves `(0,0) ↦ 0, (1,0) ↦ 0, (0,1) ↦ 1, (1,1) ↦ 1` (`op114_pf_quiet_cells_and_moves`). Power form for `R = 4^K`:
  `op114_pf_power_quiet_band`.
- **F-E (geometry of the first digit two).** Hypotheses `digit3 R p = 2` and `∀ q < p, digit3 R q ≠ 2`.
  Conclusions: `carry4 R p ≤ 1`, and for `0 < p`, `carry4 R p = digit3 R (p-1)` (`op114_pf_first_two_carry`). Species of the
  first digit-two cell (`op114_pf_first_two_species`): `carry = 0 ↔ digit3 (4*R) p = 2` (SURVIVE, mass 8),
  `carry = 1 ↔ (digit3 (4*R) p = 0 ∧ carry4 R (p+1) = 3)` (DESTROY, mass 9, carry three enters), and
  `HappyCell ↔ carry = 0`. For `p ≥ 1` the species is decided by the row below (`op114_pf_first_two_species_of_row_below`):
  digit `0` below ⟹ SURVIVE, digit `1` below ⟹ DESTROY.
- **F-F (the 22 word).** Hypotheses `digit3 X p = 2`, `digit3 X (p+1) = 2`. Conclusion: `HappyCell` at row `p` or at row `p+1`
  (`op114_pf_two_two_forces_happy`), derived from F-C alone; and the conclusion is literally that of the repository's
  `gst_two_two_forces_happy_gateS` (L9220) at seed 0 (`op114_pf_two_two_repository_form`).
- **F-G (failed relocation forces a fourth-species cell; M6 combinable law 11).** Hypotheses `1 ≤ p`,
  `digit3 (4^K) p = 2`, `digit3 (4^(K+1)) p = 2`, `¬ CommonTwo (K+1)` (`CommonTwo` = GSTFourPowerDirectExistence.lean L19).
  Conclusions for the cell of `4^(K+1)` at row `p+1`: mass `= 3 ∨ = 7`; it is neither SURVIVE nor CREATE nor DESTROY (the
  three mass-sector laws); `digit3 (4^(K+2)) (p+1) = digit3 (4^(K+1)) (p+1)` (the two does not survive the ×4 step);
  `carry4 (4^(K+1)) (p+2) = digit3 (4^(K+1)) (p+1) + 1` (`op114_pf_failed_relocation_fourth_species`). Companion:
  `binaryCarry (4^(K+1)) (p+1) = 1 ∧ carry4 (4^(K+1)) (p+1) = 3 ∧ carry4 (4^(K+1)) (p+2) = digit3 (4^(K+1)) (p+1) + 1`
  through the repository's own two-step law (`op114_pf_failed_relocation_binary_carry`); `binaryCarry R q = 1 ↔ carry4 R q = digit3 R (q-1) + 1`
  (`op114_pf_binary_one_iff`).
- **F-H (strip laws; snapshot → root names).** `gstWideCarryS (4^N) (4^(K+1)) p + 4^N * carry4 (4^K) p = carry4 (4^(K+N)) p + 4 * gstWideCarryS (4^N) (4^K) p`
  — the commuting square of wide carries on powers of 4 (`op114_pf_power_wide_carry_square`; general form
  `op114_pf_wide_carry_square` from `gst_seeded_shared_information_equationS` L13500). Strip additivity:
  `gstWideCarryS (4^(N+1)) (4^K) p = gstWideCarryS (4^N) (4^(K+1)) p + 4^N * carry4 (4^K) p` (`op114_pf_power_wide_carry_additive`);
  both sides of the square equal it (`op114_pf_power_wide_carry_square_both_sides`). The strip conservation of the snapshot at `N = 0`
  IS the cell mass law: `4 * digit3 R p + carry4 R p = digit3 (4*R) p + 3 * carry4 R (p+1)` (`op114_pf_strip_conservation_root`,
  `op114_pf_strip_conservation_eq_cell_mass`).

## 2. NEW CONSTRUCTION OR OPERATION

No new definition beyond the cell reading `(carry4 R p, digit3 R p)` of the repository's two coordinates. The new statement is the
geometry: (a) below the first digit two the carry is a *delayed copy of the digit* (F-D ii), so the four-cell band is closed under the
automaton and carry two/three are unreachable there; (b) carry three is entered only through a digit-two row of nonzero carry and is a
fixed carry under digit two (F-C, F-E); (c) the first digit-two cell is `(0,2)` or `(1,2)`, so its species is read off the row below (F-E);
(d) the three event species of the repository leave exactly the six neutral masses `0,1,3,4,6,7`, and a failed relocation lands in
the two of them with carry three (`3` and `7`), which F-C shows can only be entered from a digit-two row — the "fourth species" is the
neutral carry-three cell (F-G).

## 3. FULL DERIVATION / PROOF

Every theorem is a composition of repository theorems with the nine `rfl` bridges of section 0 of the file (the repository's carry and digit
vocabularies — `GSTCanonicalSevenAxisBridge`, `gstCarryS`/`gstDigitS`, `gstWideCarryS 4`/`gstWideDigitS`,
`directCarry4`/`GSTFourPowerDirectResidue.digit3`, `outDigit`/`nextCarry` vs `gstCellOutputV2S`/`gstCellNextCarryV2S`/`gstStepCarryS` —
are the same functions). Skeleton:

- F-A: `carry4_forward_exact` (SevenAxisBridge L52) and `digit3_mul_four_exact` (L67) with `nextCarry`/`outDigit` unfolded; the mass
  law is `gst_cell_mass_conservationV2S` (L13012) after these two rewrites. The strip law at `N = 0` is `gst_power_four_strip_conservationS 0 R p`
  (L12978) verbatim, since `4^(0+1)` reduces to `4` and `gstWideCarryS 4 = carry4` by `rfl`.
- F-B, F-C: case analysis by `omega` on `(carry4 R p + 4 * digit3 R p) / 3` with the bounds `carry4 R p < 4` (`directCarry4_lt_four`,
  AdditionCarry L25) and `digit3 R p < 3` (`digit3_lt_three`, L20); the CREATE read uses `gst_cell_create_iff_massV2S` (L13031).
- F-D: induction on `p`. Base `carry4 R 0 = 0` (`R % 1 = 0`). Step: `carry4 R p ≤ 1` and `digit3 R p ≤ 1` give `(carry + 4*digit)/3 = digit`,
  hence `carry4 R (p+1) = digit3 R p ≤ 1`; `digit3 R (p+1) ≠ 2` and `< 3` give `≤ 1`.
- F-E: the band up to `P = p - 1` gives `carry4 R (p-1) ≤ 1`, so `carry4 R p = digit3 R (p-1)`; the species are
  `gst_cell_survive_iff_massV2S` (masses 8, 11) and `gst_cell_destroy_iff_massV2S` (masses 9, 10) evaluated at `mass = carry + 8` with `carry ≤ 1`.
- F-F: if `carry4 X p = 0` the cell at `p` is Happy; otherwise F-C gives `carry4 X (p+1) = 3` and the cell at `p+1` is Happy.
- F-G: `failed_relocation_forces_equal_non_two_row` (FailedRelocationState L59) gives carry `3` and digit `< 2` at row `p+1`;
  mass `= 3 + 4*digit ∈ {3, 7}`; the three sector laws exclude SURVIVE/CREATE/DESTROY; the output and the next carry follow from F-A
  (`(3 + 4*d) % 3 = d`, `(3 + 4*d)/3 = d + 1` for `d < 2`). The companion composes `failed_relocation_forces_post_witness_state` (L25) with
  `carry_three_non_two_state_next_carry` (L142).
- F-H: `gst_seeded_shared_information_equationS A 0 0 0 0 R p` with the commutation `A * (4 * R) = 4 * (A * R)` proved by
  `Nat.mul_assoc`/`Nat.mul_comm`; `4^(K+1) = 4 * 4^K` and `4^N * 4^K = 4^(K+N)` by `Nat.pow_add_one'`/`Nat.pow_add`. Additivity:
  `(4 * B * r) / 3^p = (B * s + 3^p * (B * c)) / 3^p` with `4 * r = 3^p * c + s`, split by `Nat.add_mul_div_left`.

## 4. MACHINE VERIFICATION

**Exact integers** (`operation-114/wave-13/PF/scripts/verify_pf.py`, `python3 -I`, output `verify_pf.out`, TOTAL FAILS 0):
- bounds, unified equation, mass conservation, carry-three entry: 3071 values of `R` (3000 random below `3^40`, `0..10`, `256`,
  `4^K`, `K ≤ 59`) × 42 rows = 128,982 cells.
- quiet band (mass < 8, six-cell form at rows ≥ 1, moves in the table): 6762 cells; first-digit-two geometry: 3062 rows; 22 words: 13,396.
- powers of 4, `K = 2..399` except the two quiet exponents `K = 1` (`4 = 11_3`) and `K = 4` (`256 = 100111_3`): 1190 rows below the first
  digit two; visited cells exactly `{(0,0),(0,1),(1,0),(1,1)}`; moves exactly `{(0,0)↦0,(1,0)↦0,(0,1)↦1,(1,1)↦1}`; max first digit-2 row 15;
  first digit-two cells `{(0,2): 125, (1,2): 272}` — never carry 2 or 3.
- strip laws (square, additivity, conservation at `N = 0` and general `N`): `K ≤ 29`, `N ≤ 5`, `p ≤ 11`: 2160 checks.
- F-G instance search: 125 pairs `(K, p)` with a digit two on sheets `K` and `K+1` at the first digit-2 row of `4^K`; in 124 of them
  `CommonTwo (K+1)` holds (hypothesis fails); in exactly one the hypothesis is realized: **K = 6, p = 2** (`4^6 = 12121201_3`,
  `4^7` rows 13..0 = `00000211110211`, i.e. digit two at row 2), `4^8` has no two at row 2 or 8). The forced cell of `4^7` at row 3 is `(3, 0)`, mass 3, output 0 on
  `4^8`, next carry 1 — as F-G states.

**Lean harness** (`operation-114/wave-13/PF/harness/`, `build.sh`): core Lean 4.33.0-rc2, header_harness.lean (verbatim definitions +
ingredient statements as `axiom` stand-ins, in the seat directory only) + body.lean → **0 errors**, 45 theorems, 45 `#print axioms`.
The same body is concatenated after header_real.lean (`import ErdosTernary2` only) into the deliverable; `diff` confirms the body is identical.
PROBESPF.lean (compile-lane `#check`s of every ingredient and nine `example : ... := rfl` coincidence checks) also compiles at 0 errors
against the harness. Axiom footprints in the harness: 10 theorems use no stand-in (the nine `rfl` bridges and `carry4_zero`); the rest
depend only on the listed stand-ins plus Lean's `propext`/`Classical.choice`/`Quot.sound` (omega and by_cases); no `sorry`, `admit`, `axiom`,
`native_decide`, `set_option` in the deliverable.

**Ingredients (real declarations, read in the sources; all reachable from `import ErdosTernary2`, transitive imports checked by grep:
GSTFinalPurePowerResidueTransplant → GSTGraphV2InfiniteControl → GSTCanonicalSevenAxisBridge; GSTPrefixOneOntologicalEscape →
GSTFourPowerDirectFailedRelocationState):**

| ingredient | file : line |
|---|---|
| `digit3`, `carry4` (defs) | GSTCanonicalSevenAxisBridge.lean L22, L25 |
| `carry4_forward_exact`, `digit3_mul_four_exact` | GSTCanonicalSevenAxisBridge.lean L52, L67 |
| `outDigit`, `nextCarry` (defs) | GST2DMixedEmergence.lean L20, L23 |
| `HappyCell` (def) | GSTU2DEventTransport.lean L11 |
| `digit3_lt_three`, `directCarry4_lt_four`, `binaryCarry_lt_two` | GSTFourPowerDirectAdditionCarry.lean L20, L25, L69 |
| `directCarry4`, `binaryCarry` (defs) | GSTFourPowerDirectAdditionCarry.lean L11, L16 |
| `digit3` (def), `CommonTwo` (def) | GSTFourPowerDirectResidue.lean L9; GSTFourPowerDirectExistence.lean L19 |
| `failed_relocation_forces_post_witness_state`, `failed_relocation_forces_equal_non_two_row`, `carry_three_non_two_state_next_carry` | GSTFourPowerDirectFailedRelocationState.lean L25, L59, L142 |
| `gstDigitS`, `gstCarryS`, `gstStepCarryS`, `gstAffineMulCarryS` (defs) | ErdosTernary2.lean L8993, L8991, L8995, L8997 |
| `gst_two_two_forces_happy_gateS`, `gst_seed_zero_affine_carry_eq_physicalS` | ErdosTernary2.lean L9220, L15183 |
| `gst_cell_mass_conservationV2S`, `_survive_/_create_/_destroy_iff_massV2S` | ErdosTernary2.lean L13012, L13020, L13031, L13042 |
| `gstWideCarryS`, `gstWideDigitS` (defs), `gst_power_four_strip_conservationS` | ErdosTernary2.lean L12896, L12899, L12978 (attached StripConservationScratch.lean) |
| `gst_seeded_shared_information_equationS`, `gst_carryS_lt_four_allS` | ErdosTernary2.lean L13500, L14671 |

**Snapshot → root restatements (coincidence verified by grep):** `gstWideCarryS B R p := (B * (R % 3^p)) / 3^p` (L12896) at `B = 4` and
`gstWideDigitS R p := R / 3^p % 3` (L12899) are syntactically the bodies of `carry4` (SevenAxisBridge L25) and `digit3` (L22), and of
`gstCarryS`/`gstDigitS` (L8991/L8993) and `directCarry4`/`GSTFourPowerDirectResidue.digit3` (AdditionCarry L11 / Residue L9);
`outDigit`/`nextCarry` (MixedEmergence L20/L23) are the bodies of `gstCellOutputV2S`/`gstCellNextCarryV2S` (L13007/L13009) and
`gstStepCarryS` (L8995). Restated: `gst_power_four_strip_conservationS` at `N = 0` (F-H, = cell mass law; this proves M8 combinable law 8,
listed there as CONJECTURED) and the snapshot-only `gst_power_wide_carry_commuting_squareS` (ker07-snapshot
GSTPhaseCrossingTransferScratch.lean L36; grep count in the monolith: 0) as F-H on powers of 4.

## 5. COUNTEREXAMPLE SEARCH AGAINST MY OWN ARGUMENT

Two of my first formulations were wrong and were rejected by the exact check before any Lean was written:
1. I first stated the carry-three entry as "digit 2 and carry ∈ {1, 3}"; the data refuted it — the cell `(2,2)` (mass 10) also produces carry 3.
   Correct law: digit 2 and carry ≠ 0 (F-C).
2. From the repository's 22-word law I first concluded "carry at the first two is 0 or 3 and the next carry is 2 or 3 accordingly"; refuted —
   with carry 1 or 2 the next carry is 3, which is itself a Happy carry, so the repository's disjunction is satisfied through its second member.
   Correct reading: F-F.
3. "carry 0 at row p ⟺ digit 0 at row p-1" is false in general (the cell `(3,0)` gives carry 1); it holds below the first digit two, where
   carry 3 cannot occur (F-E). The general form `carry 0 ↔ digit 0 ∧ carry ≠ 3` is `op114_pf_carry_zero_entry`.
The Lean proofs themselves were corrected only for syntax (anonymous constructors on nested `Or`, `rw` under `≠`, rewrite order); no
statement was weakened after the exact check. Not done: the snapshot-only `gst_power_strip_survive_pair_iffS` (needs `gstStripQuotientS`/
`gstStripCarryS`) and the residues 21/63 (Division A/B territory, S3ResidueNavigationLaw) were not attempted.

## 6. WEAKEST REMAINING ASSUMPTION / PRECISE OBSTRUCTION

The file needs the repository's Mathlib build; only the composition was checked here (core Lean, stand-ins with the exact real statements).
Mathematically the laws are unconditional (F-A..F-F, F-H) or conditional on the failed-relocation hypothesis (F-G), which is realized at `K = 6`.
None of them decides the target: the quiet band says the carry before the first digit two is a delayed copy of the digit, but the digits
themselves are still free; the obstruction remains the location of the first digit two of `4^K`.

## 7. VERDICT: STRONG

A new, unconditional carry-geometry law (four-cell quiet band with `carry_{p+1} = digit_p`, carry-three entry, first-digit-two species) plus
the fourth-species law and the strip laws restated with root names — all composed from repository theorems, harness-checked at 0 errors,
exact-integer verified; no progress on the target itself.
