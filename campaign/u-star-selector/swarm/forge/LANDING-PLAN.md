# LANDING-PLAN.md — Wave F FORGER (F15) — the campaign landing protocol for the 12 kill modules
Repo: /home/z/erdosternary2 @ 5dba1ba (`astra/problem406-hypothesis-theorem-repair`, detached HEAD). Target branch: **`astra/u-star-selector`**. Sources: A31 bank scan + A24/I32 synthesis DAGs + I-series/A-series forge files (swarm/). All GST*.lean files live FLAT at repo root. Campaign law: **NO local lake** — no local Lean toolchain exists; verification is push → CI → decode run receipt → fix → push. Every math-changing push decodes its CI receipt in the commit message. Sorry count may only decrease; 0 sorries at push.

## 1. THE lakefile.toml EDIT (registration — one line per module)
Append the 12 roots to the `GSTLocalClosure` `roots = [...]` array, after the current tail entry `"GSTShadowExhibited",` (lakefile.toml lines 140–141). Root order in the array does NOT encode build order (lake resolves imports per file); the append order below is the mandated one:

```toml
  "GSTShadowExhibited",
  "GSTUSTARSpine",
  "GSTShadowSelector",
  "GSTClassKernelDispatch",
  "GSTSixExclusions",
  "GSTParityStaircase",
  "GSTQuietLaws",
  "GSTNegativeLane",
  "GSTAnchorDescent",
  "GSTDropLaw",
  "GSTUSTARSocket",
  "GSTQuietAutomaton",
  "GSTSeamLift",
]
```

**Plus the Z2 transplant (13th root, prerequisite):** `GSTHypothesisKill.lean` (771 lines: tower_candidate_wall, ghost_lock_thin, W1000/inv2W1000/K1000 receipts, MahlerSharp, ResidualGhostCompression) exists ONLY on `origin/main` (kill-file series 0412f4d → c15e9cd) and is ABSENT at 5dba1ba — land it first: `git show origin/main:GSTHypothesisKill.lean > GSTHypothesisKill.lean`, register as a root before `GSTUSTARSpine`. All its imports (ErdosTernary2, GSTWorldtraceMahlerRelativePrecision, GSTTailFFourthDimension, GSTTailFProof, GSTTheAct, GSTClimbInfiniteFamily, GSTClimbTruthValue, GSTGhostRayExclusion, GSTTowerFire, GSTCanonicalTailLTE) exist at 5dba1ba, so it transplants without surgery; expect `[propext, Classical.choice, Quot.sound]` with the W1000/inv2W1000/K1000 depth-1000 receipts `[propext]` (its own options: maxRecDepth 1000000, maxHeartbeats 20000000, exponentiation.threshold 1000).

Each root is built individually (`lake build GST<Module>`); no `Main.lean` import is required — none of the shadow census files are imported by Main (roots only). Optional: one wire theorem per entry-face module (selector, socket) in `Main.lean:102-114` idiom (⟨...⟩ bundle + `#print axioms`). Landing cadence: ONE module + its lakefile line + its kills.yml step per commit; CI receipt decoded in the commit message; push only on green.

## 2. THE BUILD ORDER (dependency DAG from the forge files)
Tier 0 = banked at 5dba1ba (0 new lines): GSTCanonicalTailLTE (lteCoeff, pow4_three_power_lte_exact, lteCoeff_mod3_one, pow4_scaled_mod_next), GSTNavigationUnitTail (lteCoeff_step_mod, lteCoeff_mod243), GSTFourPowerDirectResidue (live lteCoeff re-export), GSTShadowGap / GSTShadowGapReceipt / GSTShadowSeparationAttack / GSTShadowPerfectTree / GSTShadowExhibited (crown, EternallyShadowed, THE_REMAINING_CONTENT, 128-class pin), GSTClimbInfiniteFamily + GSTBladeWave (prefaced_window_law, every_row_is_read, pair_law, tower_dust_empty), GSTGraphV2OmegaWaveLaw (omega cut-word family), GSTTowerFire, GSTCanonicalSevenAxisBridge / GSTCanonicalTailStateIso / GSTFinalPurePowerResidueTransplant / GSTCanonicalBoundaryRigidity (cells, slices, strip), GSTGhostRayExclusion, GSTWorldtraceMahlerRelativePrecision, GSTTheAct, ErdosTernary2 (monolith: ET2:6013 residual master, Ω descent/conservation, c_mod243_stable, modular_check_base), + the GSTHypothesisKill transplant (§1). Scratch toolkit (CarryWordScratch.lean etc.) stays scratch — never register scratch.

| level | module | content (forge nodes) | deps |
|---|---|---|---|
| 1 | **GSTUSTARSpine** | A1 child_digit_shift, A3 u_star_stabilizes (u* ≡ 664 mod 2187, digits 121022010212…), A4 spine_tail (V_c = 4^c·u*), A11 D1 kernel (32 entries @ width 6 / 64 @ width 7), uStar : ℤ_[3] + uStar_eq_lteCoeff + exp3 (I29 T8 — build once, share) | Tier 0 only |
| 1 | **GSTQuietLaws** | I08 S1–S7/S10/S12–S13 + I24 W1–W10 REPAIRED forms: mirror_tile, mirror_wall, no_three_consecutive_quiet (A8), quiet_pair_wall, quiet_pass_intersection_zero (W6, +h4), quiet_pass_no_eventually_zero_cycle (W7, +Quiet), least-shadow fire interval, 21-class Fibonacci pin | Tier 0 cells (SevenAxisBridge, FinalPurePowerResidueTransplant, BoundaryRigidity, TailLTE, ShadowExhibited, PerfectTree, ShadowGap) |
| 2 | **GSTDropLaw** | A5 drop formula drop(m) = k+1+ρ(c,j) (I14 LAW 2 / I29 T11 drop_of_ustar_multiple) + second-order boundary (row 2k+2) | Spine (A1, A3, A4); banked ClimbInfiniteFamily prefaced reads |
| 2 | **GSTShadowSelector** | A10 selector identities (selector_transition, zero_run_freeze, sheet_march_j), anchorOf + anchor_exists_unique (I29 T5), strong_induction_selector (I23: row-1 fire ∨ descent+inherit) | Spine + banked (A31 §5 skeleton imports, below) |
| 2 | **GSTClassKernelDispatch** | A2 survivor_two_children (2^L), A6 pure_scale_fires, A7 core_one_mod3, C1 anchor_normalization (cores {4,7} mod 9), C5 terminal_base_fires, anchorBaseTable + base_table_kill (128 classes × anchor cores + 8 terminal ρ-families, 2187 kernel decide) | Spine (uStarMod/uRho) + PerfectTree (survivorTable7, level_seven_reach) + TailLTE |
| 2 | **GSTParityStaircase** | A07/I30 two-class collapse: f(s) = 3s+2+(s mod 2), classes {−7,−1}/(2Λ) = pins {58,43} mod 243, omega_lane_dispatch_exact row formula, K_J = c7* mod 729 row-6 uniform kill | banked GSTGraphV2OmegaWaveLaw + GSTClimbInfiniteFamily (pin_of_113, never_firing_fire_deepA/B) + Spine (Λ ↔ lteCoeff ladder) |
| 2 | **GSTNegativeLane** | I15/A11/A28: E ∩ E⁻¹ = {1} (3-line kill), negExp_inverse_receipt, negative_lane_gate (min(ρ⁺,ρ⁻) = v₃+1), offset_one_reflection, SHARED-DEATH, λ_L two-source rider, A9 inverse_receipt_triviality, C12′ rebuild | QuietLaws (Z11) + Spine + banked ShadowGap/ShadowSeparationAttack/ShadowGapReceipt |
| 2 | **GSTSeamLift** | I02 30-entry residual case table + dispatch completeness + parent-blockword stream + Ω-descent graph certificates → navigation_witness_all_of_finite_table; seam Law 2 two-zone + Law 5 descent (A27: seam = lift + green base, termination unconditional; d_c shape P = 1+3·(z+A·T)) + Law 6 stabilization | Spine (Law-6 constants) + monolith (ET2:6013, Ω descent/conservation) + GSTCanonicalTailStateIso + GSTNavigationUnitTail |
| 3 | **GSTQuietAutomaton** | I08 D₄ transducer + T* product factorization: C10′ tstar_step/child_digit/window_frozen/state_transition (hyp 5 ≤ L), C10″ tstar_feed_not_determined (banked negative), SW spine_window_rejection (register = j·V_c, feed = u*-digit), I29 T10 tstar_converges, C11a periodic_cycle_exclusion, C6 subcritical_partition + C7b ×3-ray march + C8 cut_word_locality + C9 guard_band_cells_dead (demoted cover, validation lane) | QuietLaws (A8/W6) + Spine (A1/A11) + ClassKernelDispatch (C1) + Z2 transplant (wall m > 3^997) + banked cells + omega partition index |
| 3 | **GSTSixExclusions** | SLOT-1 B1–B5: lock_iff_thin_solution, fires_nonriders ({1,7,−5} @ σ+1), fires_head7 (m=5), fires_head4/head1 ({−1,−7} @ 3σ+2+σ%2; window law (m²−4)/8), slot1_assembly | Z2 transplant (ghost_lock_thin, W1000) + Spine (A6) + ShadowSelector (A10) + banked GhostRayExclusion/MahlerRelativePrecision/TailLTE/ClimbInfiniteFamily/TheAct |
| 3 | **GSTAnchorDescent** | I23 engine + C2 rank_triple + C3 anchor_descent_transfer (m ↦ ⌊m/3^d⌋, 664-kernel twist) + C4 strong_induction_engine (B(m) ≈ 1.262m; margin ≥ 47m/64−1) + anchor_descent_fixed_point | DropLaw (A5) + ClassKernelDispatch (C1, base table) + ShadowSelector (anchorOf) + Spine + banked ClimbInfiniteFamily (prefaced_window_law/full, never_firing_fire_frozen, pair_law) |
| 4 | **GSTUSTARSocket** | B6′ u_star_prefix_reframe (prefix form ONLY — full-clean dead, m=21), B7 clean_multiple_skeleton (3∤n; six thin classes → B2–B4; anchors {4,7} mod 9 → C1/C5; deep → C11b), **C11b THE u*-SOCKET** (¬cantorClean(4^c·exp₃(3^(k+1)·j·u*)) — statement + receipts, load-bearing, honestly labeled), D1 no_clean_u_star_multiple (socket-conditional), war_of_ustar_lane (T12 handoff), D2 erdos_ternary_stamp assembly | Spine (T8 uStar/exp3) + QuietAutomaton (SW/T10/C11a) + SixExclusions (B5) + AnchorDescent (C4) + ClassKernelDispatch (C1/C5) + banked Z1 (GSTShadowExhibited crown) + Z4 |

**CRITICAL PATH (the stamp road, A24 §2 → module terms):**
`GSTUSTARSpine → GSTDropLaw → GSTAnchorDescent → GSTUSTARSocket` — the u* engine leg (4 levels, longest chain). Parallel gates into the socket at level 3: `GSTQuietLaws → GSTQuietAutomaton` (T* leg) and `GSTSixExclusions` (SLOT-1 leg), both merging at GSTUSTARSocket; `GSTSeamLift` + `GSTParityStaircase` + `GSTNegativeLane` are off-critical-path (validation/side laws) and may land in any level-2 slot. Per A24: both roads carry the SAME C11b socket — do not claim two-socket independence.

## 3. THE CI STEP ADDITIONS (the kills.yml pattern — NO local lake)
Create **`.github/workflows/kills.yml`** (new file, the dedicated kill-module CI; the established per-module idiom from lean_action_ci.yml, isolated so the 12-module family has one receipt surface). NEVER run lake locally (campaign law — no local toolchain); the only compiler is CI.

Pattern per module (exact repo idiom — copy the 'Exhibited shadow set module' step verbatim, swap names):

```yaml
name: Kill modules CI
on:
  push:
    branches: ['**']
  workflow_dispatch:
permissions:
  contents: read
jobs:
  kills:
    runs-on: ubuntu-24.04
    steps:
      - uses: actions/checkout@v5
        with:
          fetch-depth: 0
          persist-credentials: false
      - name: Install exact Lean RC2
        run: |
          set -euo pipefail
          curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.33.0-rc2
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
      - name: Resolve dependencies
        run: |
          set -euo pipefail
          export PATH="$HOME/.elan/bin:$PATH"
          rm -f lake-manifest.json
          lake update
          lake exe cache get
      - name: Hypothesis kill transplant (Z2 walls)
        if: always()
        run: |
          set -euo pipefail
          export PATH="$HOME/.elan/bin:$PATH"
          lake build GSTHypothesisKill 2>&1 | tee hypothesiskill-build.log
          ! grep -E 'sorryAx|declaration uses .sorry.|unknown identifier|unknown module prefix|unsolved goals|error:' hypothesiskill-build.log
      # … one step per module, in BUILD ORDER (§2), every step with `if: always()` …
      - name: U* spine module
        if: always()
        run: |
          set -euo pipefail
          export PATH="$HOME/.elan/bin:$PATH"
          lake build GSTUSTARSpine 2>&1 | tee ustarspine-build.log
          ! grep -E 'sorryAx|declaration uses .sorry.|unknown identifier|unknown module prefix|unsolved goals|error:' ustarspine-build.log
      # … GSTShadowSelector, GSTClassKernelDispatch, GSTSixExclusions, GSTParityStaircase,
      #   GSTQuietLaws, GSTNegativeLane, GSTAnchorDescent, GSTDropLaw, GSTUSTARSocket,
      #   GSTQuietAutomaton, GSTSeamLift — same shape, log names <module>-build.log …
      - name: Kill axiom audit (socket + selector stamps)
        if: always()
        run: |
          set -euo pipefail
          export PATH="$HOME/.elan/bin:$PATH"
          cat > KillAxiomAudit.lean <<'LEAN'
          import GSTUSTARSocket
          import GSTShadowSelector
          #print axioms no_clean_u_star_multiple
          #print axioms erdos_ternary_stamp
          #print axioms strong_induction_selector
          LEAN
          lake env lean KillAxiomAudit.lean 2>&1 | tee killaxiom-audit.log
          rm -f KillAxiomAudit.lean
          ! grep -E 'sorryAx|declaration uses .sorry.|unknown constant|error:' killaxiom-audit.log
      - name: Assert CI is non-mutating
        run: |
          set -euo pipefail
          if ! git diff --quiet -- lakefile.toml; then
            echo 'ERROR: CI attempted to mutate production files.'
            git diff -- lakefile.toml
            exit 1
          fi
          echo CI_NON_MUTATING_CONFIRMED=1
```

Rules: (a) every step `if: always()` so one failure never masks the others (the perfect-tree/crown/coverage precedent); (b) the grep kill-switch string is copied EXACTLY from lean_action_ci.yml (`sorryAx|declaration uses .sorry.|unknown identifier|unknown module prefix|unsolved goals|error:`); (c) steps are added one per module commit (never batch-register an unbuilt module — an unregistered-but-imported module gives `unknown module prefix`); (d) keep lean_action_ci.yml untouched (its hard build + comparator + kernel audit stay the campaign surface; kills.yml is additive); (e) NO local lake — the sandbox never builds; the run receipt (Actions API, kyo-oo/erdosternary2) is the only compiler output, decoded in the commit message per campaign law.

## 4. THE BRANCH PROTOCOL
1. `git switch -c astra/u-star-selector 5dba1ba` (HEAD is detached AT 5dba1ba now; follow the repo's `astra/*` naming — precedent: astra/problem406-hypothesis-theorem-repair, astra/tailf-final).
2. FIRST COMMIT = the Z2 transplant: GSTHypothesisKill.lean from `git show origin/main:GSTHypothesisKill.lean` + its lakefile root + its kills.yml step. Do NOT merge origin/main (it lacks the GSTShadowExhibited lineage — 5dba1ba is not an ancestor of origin/main; a merge would rip the exhibited-shadow chain out; the file transplant is the whole need).
3. Then land in build order (§2), one module per commit: file + lakefile root + kills.yml step + decoded receipt. Backups after every green compile (`cp file.lean file.lean.bak_N` + commit + push — the anti-nuke law).
4. `git push -u origin astra/u-star-selector`; PR into main only after kills.yml is green on all 13 steps and lean_action_ci.yml's own hard build + comparator + axiom audit stay green (the merge must reconcile the two lineages: main's kill files + this branch's exhibited chain — trivial, disjoint file sets + one shared lakefile array append).
5. Rollback law: if a push raises sorries or errors, restore from .bak_N and reframe; never revert a sorry-DECREASING change (errors are syntax, fix them).

## 5. THE GOTCHAS (A31 + this scan)
1. **NONCOMPUTABLE census:** `shadowLog` (GSTShadowGap:387) and `survivorClasses` (GSTShadowSeparationAttack:502, `noncomputable def`) are NOT deciders — any selector/class decider MUST ride the PerfectTree `survivorTable7`/`survivor7` + `decide` route (the 128-class level-7 table; `survivor7_iff_survivorClasses` is the bridge Prop, never an instance).
2. **Heartbeat budgets:** GSTShadowPerfectTree runs `maxHeartbeats 200000000` (200M — the table/decide idiom); GSTShadowSeparationAttack runs `20000000` (20M — light assembly). Budget per module: GSTClassKernelDispatch + GSTQuietAutomaton (2187-class/kernel decides) take 200M + `maxRecDepth 1000000` + `exponentiation.threshold 1000` (the HypothesisKill idiom); GSTShadowSelector takes 200M (A31 §5 skeleton); pure-assembly modules (DropLaw, QuietLaws, SeamLift) take 20M. NO-OOM law: never `decide` on `∀ k < N` for N > 501 with raw `Nat.pow` — route through powMod/blade reads (W1000 receipts are the template).
3. **u\* does not exist yet:** no `uStar`/`u_star`/`unit_star` anywhere — GSTUSTARSpine creates it (`uStarMod D = lteCoeff D % 3^D`, coherent; u* mod 2187 = 664; digits 121022010212…₃). The ℤ_[3] object + exp3 is built ONCE in the spine (I29 T8), shared by selector/automaton/socket.
4. **lteCoeff is defined twice** (GSTCanonicalTailLTE:9 and GSTGraphV2HandwrittenExponentialLTE:24); the live selector-facing re-export is GSTFourPowerDirectResidue's `lteCoeff` (the one GSTGraphV2OmegaWaveLaw opens) — import/open that one; no `Real.log` exists anywhere; log₃(4)/3 is PROSE-ONLY (ErdosTernary2.lean:122 docstring) — u* is the 3-adic limit object, never a real limit.
5. **Robust imports (A31 §5):** the selector skeleton imports GSTShadowGap, GSTShadowGapReceipt, GSTShadowSeparationAttack, GSTShadowPerfectTree, GSTGraphV2OmegaWaveLaw, GSTTowerFire explicitly — `import GSTShadowPerfectTree` transitively pulls ErdosTernary2 (monolith) + GSTUnconditionalCoverage + GSTShadowSeparationAttack + GSTGraphV2OmegaWaveLaw + GSTShadowGapReceipt. Transitive hub: GSTShadowGapReceipt (EternallyShadowed, THE_REMAINING_CONTENT).
6. **Kernel lemma sites:** digit3_shift (GSTShadowGap:65), pow4_mod_window_class (GSTShadowGap:105), omega_lteCoeff_mod9 (GSTGraphV2OmegaWaveLaw:240), three_pow_fires / two_mul_three_pow_fires (GSTTowerFire:213/222); wire idiom Main.lean:102-114.
7. **Z2 lineage split (this scan):** GSTHypothesisKill.lean is origin/main-ONLY (§4.2); Bridge B's division law (ASTRA_HFTAIL_BYPASS_PLAN §2) is paper-only and the file is not even in the tree at 5dba1ba — GSTQuietLaws re-derives the division cell from GSTCanonicalSevenAxisBridge (canonical_cell_exact, carry4_forward_exact, digit3_mul_four_exact) instead of importing a bridge module.
8. **Use the REPAIRED statements:** I08's S8a/S9 as literally written are FALSE (X=1; m=2,5) — I24's W6 (+ `h4 : X % 4 = 0`) and W7 (+ Quiet hypothesis) are the verified forms (A09). D1 kernel = 32 entries at frozen width 6 (64 is the width-7 count — A01 R2). B6′ is the PREFIX reframe only (full-clean dead at m=21, ρ(7u*)=14>k). Window law is (m²−4)/8, NOT −3/8-for-both (A06 correction; m=−7 exceptions {0↦4,1↦5,2↦10}).
9. **Seam receipt bug (A27):** the green shape is `P = 1 + 3·(z + A·T)` (prefix_one_tail_shape), not the bare `P = z + A·T` — GSTSeamLift states the corrected form. First-witness row ≤ 46 over [1..5]×[1..300] (≤ 39 is the [1..160] window only).
10. **HFTAIL law:** omegaShadowTailF appears NOWHERE in any dependency chain (bypassed via hTailF_of_no_cantorian; the guard enters only as a PROVED partition index in GSTQuietAutomaton's C6). No monolith bytes are ever edited (ET2 references are read-only).

## 6. THE RECEIPT DISCIPLINE (per module)
1. **Axiom receipts, per theorem, repo style:** every module ends with a `/-! ## Section — receipts -/` block carrying one `#print axioms <theorem>` line per public theorem, INSIDE `end <Namespace>` (GSTShadowExhibited: 17 receipts; GSTShadowPerfectTree: 18; Main: 12). Expected sets: `[propext, Classical.choice, Quot.sound]` for classical assembly; `[propext]` for kernel-decided tables (the W1000/inv2W1000/K1000 precedent); `sorryAx` NEVER appears (kills.yml greps it).
2. **Numerical receipts BEFORE Lean** (campaign law): every finite base is already receipted in swarm/ (six exclusions 201/201 σ≤200 A06; parity staircase 265,716 cores A07; quiet laws 0 failures A09; negative lane 16,215/16,215 A28; pure scale B1–B8 I27; D1/drop 2437/2437 + 6042/6042 I14/A05; seam table 30 entries + descent 1648 states I02/A27; ρ-records 29@822643 I29) — port each into `decide`/powMod kernel checks inside the module (the winClean/survivor_table7_receipt idiom), citing the swarm receipt in the module docstring.
3. **Socket honesty:** C11b lands as a named hypothesis of D1/war_of_ustar_lane (T12 shape), disclosed at every surface — receipts certify the socket-conditional stamp, never smuggle the premise. HFTAIL absent from every `#print axioms` chain.
4. **Commit receipts:** every push that changes math decodes its CI run (run id + errors→fixes) in the commit message; kills.yml logs (`<module>-build.log`) are the per-step receipts; the axiom-audit step output is the stamp receipt. 0 sorries at every push.
5. **Wire receipts (optional, entry face only):** if the selector/socket get Main wires, bundle with ⟨...⟩ + `#print axioms` (Main.lean:102-114 the_tower_fire_wire idiom) and Main's own CI step must stay green.
