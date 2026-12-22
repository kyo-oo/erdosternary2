# V13 — CROSS-FILE COHERENCE AUDIT (Operation 128, Wave V)

**Scope:** all 11 `.lean` files in `/home/z/my-project/swarm/forge/` vs the repo
`/home/z/erdosternary2` at **HEAD `5dba1ba`** (branch `astra/u-star-selector`).
**Method:** `f13_v13_coherence_audit.py` (this dir) — decl/namespace extraction,
import-closure computation, 150+ citation lookups (name **and** line pin) against
the actual repo files, lakefile root cross-check. V12's uncommitted lakefile edit
(+11 roots) and the 11 identical `.lean` copies now sitting untracked in the repo
root are included in the audit.

---

## (1) NAME COLLISIONS ACROSS FORGE FILES — 10 duplicate bare names, 0 real collisions

Every forge file declares its own unique namespace (`no two files share a namespace`),
so **no Lean-level collision exists**. The 10 duplicated bare names:

| Name | Files | Content |
|---|---|---|
| `Quiet` | GSTQuietAutomaton:87, GSTQuietLaws:89 | identical def |
| `NoAdjOnes` | GSTQuietAutomaton:93, GSTQuietLaws:94 | identical def |
| `passState` | GSTQuietAutomaton:77, GSTQuietLaws:99 | identical def |
| `passAccepted` | GSTQuietAutomaton:90, GSTQuietLaws:103 | identical def |
| `quiet_pass_intersection_zero` | GSTQuietAutomaton:311, GSTQuietLaws:219 | identical statement (W6, A09-repaired) |
| `quiet_pass_no_eventually_zero_cycle` | GSTQuietAutomaton:322, GSTQuietLaws:236 | identical statement (W7) |
| `no_three_consecutive_quiet` | GSTQuietAutomaton:330, GSTQuietLaws:160 | identical statement (W4) |
| `mirror_quiet_iff_no_adjacent` | GSTQuietAutomaton:216, GSTQuietLaws:151 | identical statement (W3) |
| `anchor_decomposition` | GSTAnchorDescent:98, GSTUSTARSpine:155 | **DIFFERENT strength** (see note) |
| `uStarMod` | GSTAnchorDescent:55, GSTUSTARSpine:87 | identical def (`lteCoeff n % 3^n`) |

* The 8 Quiet-pair duplicates are two **parallel formalizations of the same
  I08/I24+A09 lineage** (F13 automaton file vs I24 laws file). They are
  statement-identical today; hazard is future drift of one without the other.
* `anchor_decomposition` is the one **real divergence**: GSTUSTARSpine's is the
  plain I29-T5 existence form; GSTAnchorDescent's is the audit-corrected STACK
  form (adds the descent disjunct `j < m ∨ (row-one fire)`). Same name, two
  strengths — recommend renaming GSTUSTARSpine's to `anchor_decomposition_basic`
  (or importing the Spine's from the AnchorDescent file once proofs land).
* **File ⟷ namespace mismatch (1):** `GSTSixExclusions.lean` declares
  `namespace GSTMahlerSix` (all 10 other files match file name = namespace).
  Legal and deliberate (continuity with the old swarm draft
  `GSTMahlerSixExclusions.lean`, same namespace), but it is the only forge file
  where module name ≠ namespace.

**No forge file declares anything in the root namespace.** ✅ namespaces distinct.

---

## (2) IMPORT GRAPH — acyclic (trivially), 1 dangling import (BUILD BREAKER)

**No forge file imports any sibling forge file** (0 internal edges → **acyclic by
construction**; 0 reverse edges — no repo file imports a forge module). All 55
import lines target repo-root modules. Resolution against `5dba1ba`:

| Forge file | Imports (all repo modules) | Status |
|---|---|---|
| GSTAnchorDescent | ErdosTernary2, GSTShadowGapReceipt, GSTCanonicalTailLTE, GSTFourPowerDirectResidue, GSTShadowPerfectTree, GSTClimbInfiniteFamily | ✅ all at HEAD |
| GSTClassKernelDispatch | ErdosTernary2, GSTShadowGap, GSTShadowGapReceipt, GSTShadowSeparationAttack, GSTShadowPerfectTree, GSTClimbInfiniteFamily | ✅ all at HEAD |
| GSTDropLaw | ErdosTernary2, GSTCanonicalTailLTE, GSTShadowGapReceipt, GSTShadowSeparationAttack, GSTShadowPerfectTree | ✅ all at HEAD |
| GSTNegativeLane | ErdosTernary2, GSTShadowGap, GSTShadowGapReceipt, GSTShadowExhibited | ✅ all at HEAD |
| GSTParityStaircase | ErdosTernary2, GSTFourPowerDirectResidue, GSTGraphV2OmegaWaveLaw, GSTClimbInfiniteFamily | ✅ all at HEAD |
| GSTQuietAutomaton | GSTCanonicalSevenAxisBridge, GSTFinalPurePowerResidueTransplant | ✅ all at HEAD |
| GSTQuietLaws | ErdosTernary2, GSTCanonicalSevenAxisBridge, GSTCanonicalTailLTE, GSTShadowGap, GSTShadowGapReceipt, GSTShadowExhibited, GSTShadowPerfectTree | ✅ all at HEAD |
| GSTSeamLift | ErdosTernary2 | ✅ |
| **GSTSixExclusions** | ErdosTernary2, GSTTowerFire, GSTCanonicalTailLTE, GSTGhostRayExclusion, GSTWorldtraceMahlerRelativePrecision, **GSTHypothesisKill**, GSTTheAct, GSTClimbInfiniteFamily | ❌ **GSTHypothesisKill MISSING at HEAD 5dba1ba** |
| GSTUSTARSocket | ErdosTernary2, GSTCanonicalTailLTE, GSTClimbInfiniteFamily, GSTShadowPerfectTree, GSTShadowGapReceipt, GSTWorldtraceMahlerRelativePrecision | ✅ all at HEAD |
| GSTUSTARSpine | ErdosTernary2, GSTCanonicalTailLTE, GSTNavigationUnitTail, GSTFourPowerDirectResidue, GSTShadowGapReceipt | ✅ all at HEAD |

### ❌ MISMATCH 2.1 (the one HARD failure)
`GSTSixExclusions.lean:6` — `import GSTHypothesisKill`. The file **does not exist
at HEAD 5dba1ba**; it exists **only on `origin/main`** (`origin/main:GSTHypothesisKill.lean`,
with `ghost_lock_thin`, `lte_cube_law`, `wave_word_freeze`, `tower_candidate_wall`).
The file's own docstring admits this ("exists on origin/main only… assembles against
the origin/main lineage"), **but V12's lakefile edit registers `GSTSixExclusions`
as a root of `GSTLocalClosure` in THIS checkout** → `lake build` now fails on the
unresolvable import.

**Exact fix (pick one):**
1. *Recommended (matches the file's stated intent):* bring the module into this
   lineage — `git checkout origin/main -- GSTHypothesisKill.lean` in
   `/home/z/erdosternary2`, keep `import GSTHypothesisKill`, commit together with
   the lakefile (transitive imports of roots build fine without being roots).
2. *Minimal local fix:* delete line 6 of `GSTSixExclusions.lean` — verified the
   module's **Lean statements use nothing from GSTHypothesisKill** (the three
   names appear in prose only); apply to BOTH copies
   (`swarm/forge/GSTSixExclusions.lean` and the repo-root copy) and update the
   environment note in the docstring (lines 50–53).

### ✅ namespace-`open` resolution check (verified)
Three files `open GSTCanonicalSevenAxisBridge (digit3)` **without importing it
directly** (GSTSixExclusions, GSTUSTARSocket, GSTParityStaircase). Verified
transitively available via
`ErdosTernary2 → GSTPrefixOneU2DCollisionProof → GSTGraphV2InfiniteControl → GSTCanonicalSevenAxisBridge`. ✅ legal.

---

## (3) CROSS-REFERENCES — 150+ citations verified; sibling names ALL match exactly; 10 docstring defect sites

**Sibling-forge citations (the audit's key question) — ALL EXACT:**

| Citing file | Cited name | Target forge file | Result |
|---|---|---|---|
| GSTParityStaircase:39,221 | `head1Row` | GSTSixExclusions | ✅ def :91 |
| GSTParityStaircase:227 | `head4Row` | GSTSixExclusions | ✅ def :78 |
| GSTParityStaircase:292 | `ThinSolution` | GSTSixExclusions | ✅ def :73 |
| GSTParityStaircase:295 | `fires_mm7_head1` | GSTSixExclusions | ✅ thm :168 |
| GSTParityStaircase:295 | `fires_mm1_head4` | GSTSixExclusions | ✅ thm :160 |
| GSTParityStaircase:247,34 | `kj_class_kernel_fires` | GSTClassKernelDispatch | ✅ thm :124 |

**Repo citations verified exact (sample of the line-pinned ones, all ✅):**
`pow4_mod_window_class` (GSTShadowGap:105), `digit3_mod_window` (GSTShadowGap:80),
`digit3_shift` (GSTShadowGap:65), `pow4_generator_surj` (GSTShadowGap:119),
`four_pow_129_mod` (GSTClimbInfiniteFamily:915), `four_pow_174_mod` (:911),
`pin_of_113`/`pin_of_113'` (:882/:894), `tower_dust_empty` (:1090),
`never_firing_fire_deepA/_deepB` (:947/:1019), `pair_law` (:70),
`prefaced_window_law`/`every_row_is_read` (:149/:215), all nine `omega_*` pins in
GSTParityStaircase (GSTGraphV2OmegaWaveLaw:2827/395/931/2861/2401/508/335/800/1706),
`survivor_table7_receipt`/`survivor7_count_receipt`/`killed7_count_receipt`/
`level_seven_reach` (GSTShadowPerfectTree:353/359/365/421), `shadow_two_children`
(:115), `shadow_perfect_binary_tree` (:208), `shadow_child_top` (:105),
`survivor7` (:349), `EternallyShadowed` (GSTShadowGapReceipt:105),
`THE_REMAINING_CONTENT` (:122), `comparator_iff_even_digit_two` (:77),
`eternally_shadowed_iff_no_digit_two` (:108), `shadow_below_eight`/
`crown_of_shadow_set` (GSTShadowExhibited:173/:199), `shadow_zero/one/four`,
`not_shadow_two/three` (GSTShadowExhibited:121/126/132/138/144),
`digit3_mul_four_exact`/`carry4_forward_exact` (GSTCanonicalSevenAxisBridge:67/:52),
`stripQuotient`/`stripQuotient_succ_div4` (GSTFinalPurePowerResidueTransplant:25/:72),
`gst_no22_nine_power_boundS` (BadLanguageMagnitudeScratch:103), `lteCoeff`
(GSTFourPowerDirectResidue:14), `lteCoeff_step_mod`/`lteCoeff_mod243`
(GSTNavigationUnitTail:36/:60), every one of GSTSeamLift's ET2 pins (6013/6004/
5974/6870/6890/7076/5964/3061/3086/5775/4996/6925/5628/5102/5108/5127/371/461/4766/4769),
`GhostRay` (GSTGhostRayExclusion:46, ns GSTGhostRay), `MahlerSharp`/
`ResidualGhostCompression` (GSTWorldtraceMahlerRelativePrecision:48/:57, ns
GSTWorldtraceMahler), `CantorianPower` (GSTClimbInfiniteFamily:390),
`full_erdos_of_the_act` (GSTTheAct:82), `noTernaryTwo` (ErdosTernary2:148),
`v3` (ErdosTernary2:2537), `powMod` (ErdosTernary2:262), `c` (ErdosTernary2:255 /
GSTTowerFire:50), `survivorClasses` (GSTShadowSeparationAttack:502,
`noncomputable def`).

### ❌ MISMATCHES FOUND (all docstring/prose level except 2.1)

**3.1 Stale FILE-NAME citations in GSTParityStaircase.lean (5 sites) — the names
match, the file paths don't:**
* Lines 35 & 248 cite **`A23RefutationFamilyDead.lean`** — that's the old swarm
  draft (`/home/z/my-project/swarm/A23RefutationFamilyDead.lean`, ns
  `A23RefutationFamilyDead`); the forge file is **`GSTClassKernelDispatch.lean`**
  (ns `GSTClassKernelDispatch`). Fix: replace both with `GSTClassKernelDispatch.lean`.
* Lines 39, 220 & 293 cite **`swarm/GSTMahlerSixExclusions(.lean)`** — old draft
  (`/home/z/my-project/swarm/GSTMahlerSixExclusions.lean`, ns `GSTMahlerSix`);
  the forge file is **`GSTSixExclusions.lean`** (same namespace `GSTMahlerSix`,
  same names). Fix: replace all three with `GSTSixExclusions.lean`.

**3.2 Wrong-file provenance, GSTQuietAutomaton.lean:**
* Line 1 import comment claims `outDigit`/`nextCarry` come from
  GSTCanonicalSevenAxisBridge — they are **defined in `GST2DMixedEmergence.lean:20/:23`**
  (only *used inside* SevenAxisBridge's proofs). Fix comment; also re-point the
  "(= banked `nextCarry`)" / "(= banked `outDigit`)" prose at lines 187/190.
* Lines 226/364 cite banked `carryWord_eq_stripQuotient` as if from the
  GSTFinalPurePowerResidueTransplant import — it lives in
  **`GSTCanonicalBoundaryRigidity.lean:29`**. Fix: cite that file.

**3.3 Origin/main-only banked name, GSTAnchorDescent.lean:238:** `tower_candidate_wall`
(the `[5, 3^997]` wall) — **not at HEAD**; banked at
`origin/main:GSTHypothesisKill.lean:710`. Fix: annotate "(origin/main lineage)" as
GSTSixExclusions does, or bank it with Mismatch 2.1's fix.

**3.4 Stale pointer, GSTSeamLift.lean:18:** "never `omegaShadowTailF` (the
quarantined `:7066` route)" — `omegaShadowTailF` is defined at
**GSTGraphV2OmegaWaveLaw.lean:2998**; ET2:7066 is a different theorem
(`gst_residual_navigation_lift_of_omega_termination`). Fix: cite the real location.

**3.5 Grouped-citation provenance, GSTSixExclusions.lean:47:** "entry via
`the_act_iff_no_cantorian` + `modular_check_base` + `full_erdos_of_the_act`" —
first is **GSTClimbInfiniteFamily.lean:439**, second is **ErdosTernary2.lean:3489**
(only the third is GSTTheAct.lean:82). All are imported ✓ (no build issue); fix the
implied provenance by naming the files.

**3.6 Line drift (2, off-by-one/two):**
* GSTClassKernelDispatch.lean:22 cites `survivorTable7` at "GSTShadowPerfectTree:334"
  — the `def` is at **:335** (334 is its docstring). Note GSTUSTARSocket:394 already
  cites :335 correctly.
* GSTSeamLift.lean:15 cites `gst_omega_paradoxEnergy_succ` at ":7094" — the `theorem`
  is at **ET2:7092**.

*Non-issues confirmed:* `omega_survivor_two_children` (GSTParityStaircase:115) is a
**local def at :135** of the same file (forward self-reference, fine);
`omega_lane_stable_read` (:104) is explicitly tagged "I30's" (unbanked external);
`gstNavigationWitness` resolves as `GSTNavigationWitness` (ET2:5108).

---

## (4) LAKEFILE.TOML — V12 DID edit it (uncommitted): +11 roots, exact match

`git diff 5dba1ba -- lakefile.toml`: 11 roots appended to `GSTLocalClosure`
after `GSTShadowExhibited`:

`GSTUSTARSpine, GSTClassKernelDispatch, GSTSixExclusions, GSTParityStaircase,
GSTQuietLaws, GSTNegativeLane, GSTAnchorDescent, GSTDropLaw, GSTUSTARSocket,
GSTQuietAutomaton, GSTSeamLift`

* All 11 root strings **exactly match** the 11 forge file names (mod `.lean`) ✅,
  and identical copies of all 11 files sit in the repo root (verified byte-for-byte).
* Full root set (133) audited: **every root has a corresponding `.lean` file** —
  no broken roots. The 122 pre-existing roots are committed files ✅.
* ⚠️ **Coherence risk:** the lakefile edit is `M` (uncommitted) and the 11 `.lean`
  files are **untracked**. Committing/pushing the lakefile without the files (or
  vice versa) breaks the lib. Fix: one commit containing `lakefile.toml` + the 11
  `.lean` files (+ `GSTHypothesisKill.lean` if Mismatch 2.1 is fixed by merge).
* Consequence of the registration: `GSTSixExclusions` is now a build root, which
  **promotes Mismatch 2.1 from dormant prose to a hard `lake build` failure**.

---

## VERDICT

The forge set is coherent at the Lean level — distinct namespaces (0 real
collisions), a trivially acyclic import graph with all-but-one imports resolving
at 5dba1ba, and every sibling/repo theorem-name citation matching exactly — but it
is **NOT buildable as registered**: one dangling import (`GSTHypothesisKill`,
origin/main-only) now sits under a lakefile root, plus 10 docstring-level defect
sites (5 stale file-name citations, 2 wrong-file provenances + 1 grouped
provenance, 1 origin/main-only banked name, 1 stale pointer, 2 line drifts) and one
uncommitted lakefile/file pairing.

**Required actions (in order):**
1. Fix Mismatch 2.1 (merge `GSTHypothesisKill.lean` from origin/main — preferred —
   or delete `GSTSixExclusions.lean:6`, whose statements need nothing from it).
2. Commit `lakefile.toml` + the 11 `.lean` files (+ `GSTHypothesisKill.lean`)
   together as one atomic change.
3. Patch the 5 stale file citations in `GSTParityStaircase.lean` (lines 35, 39,
   220, 248, 293) and the provenance/line fixes 3.2–3.6 (docstring-only, no build
   impact).
4. Optional hygiene: rename GSTUSTARSpine's `anchor_decomposition` (weaker twin of
   GSTAnchorDescent's) and keep the 8 Quiet-pair duplicates in sync (identical today).

*Audit script: `f13_v13_coherence_audit.py` (this directory); rerunnable, prints
every check above with lines.*
