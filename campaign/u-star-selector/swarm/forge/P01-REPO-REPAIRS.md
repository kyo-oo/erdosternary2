# P01 — THE REPO REPAIR SEAT (Operation 128, Wave P)

**Repo:** `/home/z/erdosternary2`, branch `astra/u-star-selector`, HEAD `5dba1ba`.
**Scope:** land the 12th module, kill the build breaker (V13 Mismatch 2.1),
apply V02's T5 repair diff, patch V13's docstring defects. All four duties
done. Every edit applied to the repo-root copy AND mirrored byte-identically
to the `swarm/forge/` copy (V13's convention: the two copies never drift).

---

## (1) THE 12TH MODULE — `GSTShadowSelector.lean` LANDED ✅

* `swarm/forge/GSTShadowSelector.lean` (511 lines, the V01-reforged selector,
  namespace `GSTShadowSelector`, own `anchorOf`/`anchorOf_spec`/`CoveredAnchor`
  — imports only committed HEAD modules: GSTShadowGap, GSTShadowGapReceipt,
  GSTShadowSeparationAttack, GSTShadowPerfectTree, GSTGraphV2OmegaWaveLaw,
  GSTTowerFire, GSTShadowExhibited) copied to the repo root.
* **Counted V12's roots first (read-before-write):** the pre-edit lakefile
  carried exactly **11** new roots appended after `GSTShadowExhibited` —
  GSTUSTARSpine, GSTClassKernelDispatch, GSTSixExclusions, GSTParityStaircase,
  GSTQuietLaws, GSTNegativeLane, GSTAnchorDescent, GSTDropLaw, GSTUSTARSocket,
  GSTQuietAutomaton, GSTSeamLift. Added `"GSTShadowSelector"` after
  `"GSTSeamLift"` → **the full 12**, `GSTLocalClosure` now at **134 roots**.
* Validated (python/tomllib): TOML parses; **every root has a corresponding
  `.lean` file**; all 12 wave modules registered + present; **zero dangling
  imports across all 12 modules**.

## (2) THE BUILD BREAKER — `GSTSixExclusions.lean:6` (V13 Mismatch 2.1) FIXED ✅

**Method: grep-first, as ordered.** Swept the file for every
`GSTHypothesisKill`-exported name (`GSTHypothesisKill.`, `ghost_lock_thin`,
`lte_cube_law`, `wave_word_freeze`, `tower_candidate_wall`): every hit is
inside a docstring (module header note :50–52, `rider_window` docstring :112,
ASSEMBLY 1 chain prose :208) — **no def, statement, tactic or proof skeleton
uses anything from that module** (the local `ghost_lock_thin_of_six_exclusions`
is this file's OWN theorem). The only code occurrence was the import itself.

**⇒ Transplant NOT needed; V13's minimal fix applied:**
* removed `import GSTHypothesisKill` (old line 6);
* rewrote the environment note (now :50–57) to state the module is
  prose-cited only and the file **assembles at HEAD 5dba1ba with no
  origin/main dependency** (the `ghost_lock_thin` chain link stays a named
  prose citation until that lineage lands);
* applied to **both** copies.
* Pre-fix sync: the repo copy predated V03's rescope — it was missing the
  V03 same-socket note in the `full_erdos_of_six_exclusions` docstring
  (forge :229–239). The repo copy was first brought to the current forge
  text, then the breaker fix applied to both. Post-fix: `grep -r "import
  GSTHypothesisKill" *.lean` → **0 hits in the repo root**; import-resolution
  check over all 12 modules → **no dangling imports** (the registered-root
  build failure is gone). No compile run: no `lake`/`lean` toolchain in this
  sandbox — verification is structural, the same class V13's audit ran.

## (3) V02's T5 REPAIR — 6/6 EDITS APPLIED to `GSTUSTARSpine.lean` ✅

Exactly the §2 diff of `V02-T5-REPAIR.md`, statements-only contract preserved
(every `sorry` keeps its TODO receipt):

1. **REPLACE 1** — module docstring Section 3 bullet → the COVERED priority
   form with the seam caveat (raw maximizer UNPAID on `m ≡ 4 [MOD 9]`,
   `v₃ (m − 4) < 5` — 21,398 m < 2·10⁵, first 13).
2. **REPLACE 2** — `anchor_decomposition` → **`covered_anchor_decomposition`**:
   existence + the explicit three-way covered-priority disjunct (`c = 4` when
   `v₃ (m−4) ≥ 5`, else `c = 1` when `v₃ (m−1) ≥ 1`, else `c = 0`).
3. **REPLACE 3** — the FALSE `anchor_decomposition_unique` (raw argmax over
   ALL anchors) → **`covered_anchor_unique`**: ∃! with maximality restricted
   to covered anchors (`deg c' ≤ v₃ (m−c')` guard on the rival quantifier).
4. **REPLACE 4** — `anchorOf` docstring → flags the covered FALLBACK arm
   (`def` body byte-identical, as V02 §2 mandates).
5. **INSERT 5** — new **`anchorOf_deepest_covered`**: the selector realizes
   the covered uniqueness (lands in the set, clears its `deg`, dominates
   every covered rival); inserted after the `anchorOf` def, before
   `anchorOf_spec`.
6. **REPLACE 6** — `anchorOf_spec` TODO re-pointed to
   `anchorOf_deepest_covered` (statement untouched — TRUE as written,
   199,995/199,995).

Rename safety verified: **no file imports `GSTUSTARSpine`** and the old
names appear nowhere outside the file itself (grep: `import GSTUSTARSpine`,
`GSTUSTARSpine.anchor`, `anchor_decomposition_unique` → only the spine's own
now-removed lines). V02 §4 collateral holds: GSTAnchorDescent keeps its own
I23 descent-form `anchor_decomposition` (own namespace, TRUE as written);
GSTUSTARSocket's quantifier was always all-representations.

## (4) V13's DOCSTRING DEFECTS — §3.1–3.6 ALL FIXED (12 sites; V13's header said 10, its §3 itemization counts 12) ✅

| § | File:line | Fix applied |
|---|---|---|
| 3.1 | GSTParityStaircase.lean:35, :248 | `A23RefutationFamilyDead.lean` → `GSTClassKernelDispatch.lean` |
| 3.1 | GSTParityStaircase.lean:39, :220, :293 | `swarm/GSTMahlerSixExclusions(.lean)` → `GSTSixExclusions.lean` |
| 3.2 | GSTQuietAutomaton.lean:1 | import comment: `outDigit`/`nextCarry` re-homed (transitive, `GST2DMixedEmergence.lean:20/:23`) |
| 3.2 | GSTQuietAutomaton.lean:186–187, :190–191 | "(= banked `nextCarry`/`outDigit`)" prose re-pointed to GST2DMixedEmergence.lean:23/:20 |
| 3.2 | GSTQuietAutomaton.lean:226, :364 | `carryWord_eq_stripQuotient` provenance → `GSTCanonicalBoundaryRigidity.lean:29` |
| 3.3 | GSTAnchorDescent.lean:238 | `tower_candidate_wall` annotated "(origin/main lineage, GSTHypothesisKill.lean:710)" |
| 3.4 | GSTSeamLift.lean:18 | `omegaShadowTailF` → real location `GSTGraphV2OmegaWaveLaw.lean:2998`; ET2:7066 named as `gst_residual_navigation_lift_of_omega_termination` |
| 3.5 | GSTSixExclusions.lean:46–48 | grouped citation split: `the_act_iff_no_cantorian` (GSTClimbInfiniteFamily.lean:439) + `modular_check_base` (ErdosTernary2.lean:3489) + `full_erdos_of_the_act` (GSTTheAct.lean:82) |
| 3.6 | GSTClassKernelDispatch.lean:22 | `survivorTable7` :334 → **:335** (def line; its :334 is the docstring) |
| 3.6 | GSTSeamLift.lean:15 | `gst_omega_paradoxEnergy_succ` :7094 → **ET2:7092** (:7076 for `gst_omega_descent_succ` verified correct, untouched) |

Every replacement line pin was re-verified against the repo files before
editing. Residual-pattern sweep after the fix: `A23RefutationFamilyDead`,
`swarm/GSTMahlerSixExclusions`, `:7094`, `PerfectTree:334`,
`import GSTHypothesisKill` → **0 hits repo-wide**.

## (5) FINAL STATE + VERIFICATION

* `lakefile.toml` (M, uncommitted): 134 `GSTLocalClosure` roots, all paired
  with `.lean` files; the 12 wave modules registered.
* Untracked in repo root: the 12 wave `.lean` files (now including
  `GSTShadowSelector.lean`), all byte-identical to their `swarm/forge/`
  mirrors (8 files touched this seat: GSTShadowSelector, GSTSixExclusions,
  GSTUSTARSpine, GSTParityStaircase, GSTQuietAutomaton, GSTAnchorDescent,
  GSTSeamLift, GSTClassKernelDispatch — `cmp` clean on all 8).
* Buildability: structural checks green (root↔file pairing, import closure of
  the 12 modules, stale-citation sweep). No Lean toolchain exists in this
  sandbox, so no `lake build` was run — the first real build should be the
  CI's.

## NEXT ACTIONS (open)

1. **Commit atomically** (V13 action 2, still open): `lakefile.toml` + the
   12 `.lean` files as ONE commit — pushing either alone breaks the lib.
2. GSTShadowSelector's docstring still cites the pre-repair LANDING-PLAN
   wording ("anchorOf + anchor_exists_unique (I29 T5)", :69) — per V02 §4 it
   should eventually cite the repaired names (`covered_anchor_decomposition`,
   `covered_anchor_unique`, `anchorOf_deepest_covered`); it is self-contained
   today (own defs, no spine import), so this is prose hygiene, not a blocker.
3. Optional hygiene from V13 verdict item 4: GSTUSTARSpine's plain existence
   form is now `covered_anchor_decomposition` (V02 rename), so the
   same-name-as-GSTAnchorDescent hazard V13 flagged is RESOLVED by this seat;
   the 8 Quiet-pair duplicates remain identical-but-parallel (future-drift
   watch only).
