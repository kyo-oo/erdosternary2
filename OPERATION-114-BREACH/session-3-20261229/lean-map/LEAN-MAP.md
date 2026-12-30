# LEAN MAP OF BRANCH astra/operation-114-session3 — status after the first mapping pass (Boss's order: repository mathematics only)

1 187 Lean files on the branch. Four reports: M1-monolith.md, M2-root-A-G.md, M3-root-G-Z.md, M4-ker07-snapshot.md
(each with a per-declaration index, exact statements, and 30–44 candidate compositions of the repository's own laws).

| Part | Files | Lines | Read line by line | Machine-indexed only |
|---|---|---|---|---|
| ErdosTernary2.lean (monolith) | 1 | 18 527 | lines 1–10 000 | lines 10 001–18 527 |
| GSTTactic, Main, modules/, ErdosTernary2/ | ~10 | — | first declarations only | rest |
| root files, sorted 1–100 (M2) | 100 | 36 362 | 50 | 49 (GSTFourPower*, GSTGhostRayExclusion, GSTGraphV2*) |
| root files, sorted 101–123 (annex, M3) | 23 | 6 964 | 0 | 23 |
| root files, sorted 124–203 (M3) | 80 | 17 552 | 61 | 16 |
| ker07-snapshot | 774 | 109 309 | 25 of 90 distinct contents | 65 |

## Facts established by the mapping (exact, from the sources)
- Monolith: 1 023 live declarations (844 theorems, 168 defs, 6 structures, 4 inductives, 1 class); 0 `axiom`; 0 `sorry`.
  The target is the theorem `erdos_ternary_2_universal_of_tailF` with an input hypothesis `hTailF`; three large proof blocks,
  including the former unconditional `erdos_ternary_2_even_universal`, are commented out and not live.
- The single open hypothesis across the root files is `four_power_happy_climb` (every K ≥ 8 has a Happy cell on 4^K);
  three files fail to compile because they apply a theorem without that argument.
- Reduction chain as far as read: even exponents above 500 reduce to a Happy Gate on the Navigation Constant
  `gstNavigationConstant s b = 4^(3^s·b)/3^(s+1)`; the residual lift would follow from `GSTResidualOmegaTermination`,
  whose only proof is inside a quarantined comment; the open face is `GSTResidualBoundary`.
- ker07-snapshot: 774 files, 91 distinct contents by theorem-name set, 99 theorem names that exist only in the snapshot;
  all five copies of the monolith there are invalid UTF-8 from line 381; the seven headline theorems their headers
  advertise are declared in none of the 774 files; `Solution.lean` relies on `erdos_ternary_2_universal`, declared nowhere.
- `GSTResidualOmegaRevival.lean` declares an unconditional `the_act` and `full_erdos` but imports two files that do not
  compile: that claim is not machine-checked on this branch.
- GitHub build with Mathlib: 167 standalone files compile (none uses `sorry`), 20 have genuine errors, 16 are blocked.

## Not done
- The remaining lines/files in the table above; the 30–44 candidate compositions per report are CONJECTURED, none is proved.
- No new GST-only Lean law has been written yet. The compile lane for them exists (`.github/workflows/operation-114-gst-new.yml`,
  directory `OPERATION-114-BREACH/session-3-20261229/gst-new/`, helper `scripts/gst_compile.sh`) and is empty.
- The 100+ seat runs under the repository-maths-only rule have not been made; four mapping seats ran in this pass.

## Second pass (M5–M8)
- M5: ErdosTernary2.lean lines 10 001–18 527 read line by line; GSTTactic, Main, ErdosTernary2/Basic read in full. 430 declarations, 0 axioms, 0 sorry.
  KEY: `erdos_even_conjecture_iff_tailF` (L18425) proves that the terminal theorem's input hypothesis `hTailF` is EQUIVALENT to
  "every 4^K with K ≥ 8 has a digit 2"; so the terminal theorem shows that the even case implies the full statement for n ≥ 9 and
  does not advance the even case. `hTailF` reduces (GSTTailFFourthDimension.lean L633) to two unproved primitives:
  `tailF_row_primitive` and `tailF_tower_primitive`. Unconditional content: the odd case, the base 5 ≤ a ≤ 500, non-shadow classes.
- M8: all 64 remaining distinct snapshot files read; 99 snapshot-only laws with exact statements; a hidden `exact ?_` in
  CanonicalPhaseCrossingSurgeryScratch (07) L310–313; `PrefixOneBig1ClosureScratch.lean:39` uses a name declared nowhere.
- M6: the 50 root files at sorted positions 51–100 read in full (9 049 lines, 508 declarations, 0 sorry); 11 open hypotheses listed; 42 candidate compositions.
- M7: the 42 remaining root files read in full (10 489 lines, 397 theorems, 119 defs, 0 sorry); repair notes for every failing file; 32 candidate compositions.
- RESULT: every Lean file of the branch is now read line by line except (i) the root files' duplicates already covered by M2/M3, (ii) long docs and binary payloads under modules/. The table in "Not done" above is superseded by this line.

## First GST-only law files (compiled on GitHub; verdicts in ROUNDS.md)
- S1NavigationParadox.lean: the Paradox Past of a Navigation state equals the perfect-power residue of the origin prefix minus 1 (7 theorems).
- S2MirrorLaw.lean: mirror-fixed event = cell of mass 8 or 11; the mirror exchanges CREATE and DESTROY; NULL realization (6 theorems).
Both are compositions of monolith theorems only (lines listed in reports/S1.md and reports/S2.md).

## Kernel-checked GST-only law files (GitHub, Mathlib + repository modules; 0 errors; no sorry)
- S1NavigationParadox.lean — Paradox Past of a Navigation state = perfect-power residue of the origin prefix − 1.
- S2MirrorLaw.lean — mirror-fixed event = cell of mass 8 or 11; mirror exchanges CREATE and DESTROY; NULL realization.
- S4OdometerCutLaw.lean — Navigation cut digit = exponent-trit odometer digit; unconditional odometer.
- S7OmegaObservedDigitLaw.lean — corrected window law; gate rows as LTE cuts.
Not yet passing: S3ResidueNavigationLaw.lean (14 errors), S5WorldtraceTailLaw.lean (10 errors). Not yet compiled: S6GhostRayLockLaw.lean.
