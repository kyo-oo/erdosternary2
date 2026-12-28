# ADVERSARIAL AUDIT — GSTMahlerSixFires.lean (the Six-Exclusion Bank)

**Target:** `kyo-oo/erdosternary2` @ branch `research/six-fires-bank-20261227`, head `43bc712`
**Local copy:** `/home/z/my-project/lean-parts/GSTMahlerSixFires.lean` (625 lines) — **byte-identical to branch head** (`git diff` clean).
**CI:** run 52196410330, toolchain Lean 4.33.0-rc2, "Build completed successfully (17582 jobs)", 0 errors. CI cache key terminates in `43bc712…` = the audited commit.
**Branch footprint:** touches ONLY `GSTMahlerSixFires.lean` (+625), `Main.lean` (+1 import), `lakefile.toml` (+1 root). **No dependency file was modified or weakened.**
Skeleton compared against: `origin/astra/u-star-selector:campaign/u-star-selector/swarm/GSTMahlerSixExclusions.lean` (210 lines, 16 theorems + 6 defs, all `sorry`).

---

## VERDICT SUMMARY

| # | Checklist item | Verdict |
|---|---|---|
| 1 | Statement fidelity vs skeleton | **PASS** (9/16 proven in skeleton-exact shape; 1 strengthened + twin; 7 honestly absent as named hypotheses — no silent weakening) |
| 2 | Assembly chain / `ghost_lock_thin` handoff | **PASS** |
| 3 | `full_erdos_of_six_exclusions` kernel & extinction branches | **PASS** (all names/arity/conclusions verified against sources) |
| 4 | `mahler_sharp_of_six_thin_exclusions` / MahlerSharp refutation | **PASS** (numerator rewrite, spectrum, E-call all sound) |
| 5 | Numeric spot-checks | **PASS** (10/10 receipts recomputed independently, incl. cube-law cross-check) |
| 6 | Zero-loophole scan | **PASS** (0 sorry/admit/native_decide/axiom; 0 sorryAx in CI log; classical-three only) |

**Bottom line:** the green CI is honest *for what the file claims*: 16 machine-checked receipts, no sorries, no custom axioms, classical three only. **But the bank is a CONDITIONAL assembly, not an Erdős ternary-2 proof:** `full_erdos_of_six_exclusions` concludes `∀ n ≥ 9, noTernaryTwo (2^n) = false` **under hypotheses H1–H6 + HC**. H1, H3, H4, H5 are now discharged by this file's unconditional fires; **H2 (rider m = −1), H6 (rider m = −7) and HC (`ResidualGhostCompression`) remain open inputs** — exactly as disclosed in the module docstring. 7 of the 16 skeleton theorems are not proven here (the rider-fire machinery: `tower_reflection`, `first_order_window`, `window_word`, `window_edge_head4`, `window_edge_head1`, `fires_mm1_head4`, `fires_mm7_head1`).

---

## ITEM 1 — STATEMENT FIDELITY — **PASS**

Byte-level diff of every shared declaration (skeleton vs bank), after stripping only trailing whitespace:

| Declaration | Skeleton | Bank | Verdict |
|---|---|---|---|
| `ThinSolution`, `head4Row`, `head1Row`, `head7Row`, `windowFirst`, `windowSecond` | — | — | **BYTE-IDENTICAL** (bank writes `GSTTowerFire.c` for the skeleton's `open`-qualified `c` — same constant) |
| `lock_iff_thin_solution`, `fires_m1_head5`, `fires_m7_head8`, `fires_mm5_head2`, `fires_m5_head7` | `:= by sorry` | `:= by <proof>` | **Statements byte-identical** (only the `sorry` replaced) |
| `ghost_lock_thin_of_six_exclusions`, `full_erdos_of_six_exclusions`, `mahler_sharp_of_six_thin_exclusions` | — | — | **BYTE-IDENTICAL** (all three assemblies, incl. H1–H6/HC binders and conclusions, line breaks included) |
| `window_read` | `(σ K j : ℕ) (hK : 3^σ ∣ K) (hj : j ≤ σ+1)` | same **minus `hj`** | **STRENGTHENED** (proves the gluing for ALL `j`; the skeleton signature is preserved verbatim as `window_read_bounded`, `_hj` unused — no API break) |
| `tower_reflection`, `first_order_window`, `window_word`, `window_edge_head4`, `window_edge_head1`, `fires_mm1_head4`, `fires_mm7_head1` | stubbed | **absent** | Not silent: the two rider fires are carried as explicit named hypotheses H2/H6 inside both assemblies (which match the skeleton byte-for-byte), and the module docstring discloses this and the HC slot. No theorem the bank *claims* is weakened relative to the skeleton. |

Fires' row functions (`σ+1`, `head7Row`, via `ThinSolution`) and the m↦row mapping (H1: m=1→σ+1, H2: m=−1→head4Row, H3: m=5→head7Row, H4: m=−5→σ+1, H5: m=7→σ+1, H6: m=−7→head1Row): **EXACT** vs skeleton. No silent strengthening (except `window_read`, a strengthening) and no weakening anywhere.

## ITEM 2 — THE ASSEMBLY CHAIN — **PASS**

`GSTHypothesisKill.lean:176` (verified in source):
```lean
theorem ghost_lock_thin (u : Nat) (hfree : ¬ 3 ∣ u) (hg : GhostRay u) :
    ∃ m : ℤ,
      (m = 1 ∨ m = -1 ∨ m = 5 ∨ m = -5 ∨ m = 7 ∨ m = -7) ∧
      ∀ q : Nat, ∃ S : Nat, ∀ s : Nat, S ≤ s →
        (3 : ℤ)^(s+q) ∣ (2 * (u : ℤ) * ((4 : ℤ)^(3^s) - 1) - (3 * m) * (3 : ℤ)^s)
```
- **m-orientation:** disjunction order is exactly `1, −1, 5, −5, 7, −7`; the bank's `rcases hm with rfl | rfl | rfl | rfl | rfl | rfl` therefore maps case 1→H1, −1→H2 (head4Row), 5→H3 (head7Row), −5→H4, 7→H5, −7→H6 (head1Row) — precisely the skeleton's H-labels. (A mismatched order would have failed CI.)
- **(3*m) numerator form:** ghost_lock_thin's lock is `… − (3 * m) * (3:ℤ)^s`; `lock_iff_thin_solution`'s LHS is `… − (3*m)*(3:ℤ)^s` — identical term modulo `Nat/ℕ` spelling and parentheses; the `have hthin : ThinSolution m u := (lock_iff_thin_solution m u).mp hlock` type-ascription forces the match (CI green = elaboration succeeded).
- **Orientation `.mp`** (lock → thin) used in both `ghost_lock_thin_of_six_exclusions` (line 551) and `mahler_sharp_of_six_thin_exclusions` (line 611). The `.mpr` direction (`lock_of_thin`, witness `S := q`) is proven and shipped as part of the iff, unused by the assemblies — correct, since the assemblies only consume locks.
- The iff proof chain (private L1–L6: `lockWitness_factor` via `four_pow_three_pow_eq`, `dvd_mul_cancel_left_int`, `lock_dvd_shift`, `lock_dvd_shift_one`, `c_stable_sub` from `GSTGhostRay.c_stable`, `lock_congr_transfer`) is arithmetically sound; the `q ≤ 1` baseline uses only `pow_dvd_pow`.

## ITEM 3 — `full_erdos_of_six_exclusions` — **PASS**

Every external name verified against its source:
- **Kernel branch:** `modular_check_base (a : Nat) (ha : 5 ≤ a) (ha500 : a ≤ 500) : hasTernaryTwo (4^a) = true` (`ErdosTernary2.lean:3489`). Bank call `modular_check_base K (by omega) h500` with `hK8 : 8 ≤ K` in context — **5 ≤ K from 8 ≤ K ✓**; `h500 : K ≤ 500` from the `by_cases` ✓. Then `cantorian_no_two K hCant : noTernaryTwo (4^K) = true` (`GSTClimbInfiniteFamily.lean:428`) is annihilated by `has_two_imp_not_no_two` (`ErdosTernary2.lean:661`) → `absurd … (by decide)` ✓.
- **Extinction branch (fuel form):** `exists_three_free_decomp : ∀ (fuel K : Nat), 1 ≤ K → K ≤ fuel → ∃ s u, K = 3^s * u ∧ ¬ 3 ∣ u` (`GSTGhostRayExclusion.lean:230`). Bank calls it **`K K h1K (Nat.le_refl K)`** — fuel := K, target := K (fuel ≥ target ✓, "fuel form" confirmed). Result `hKu : K = 3^σ * u` feeds `HC : ResidualGhostCompression` whose definition (`GSTWorldtraceMahlerRelativePrecision.lean:57`) expects **exactly** `∀ K σ u, 500 < K → K = 3^σ*u → ¬3 ∣ u → CantorianPower K → GhostRay u` — the call `HC K σ u (by omega) hKu hu hCant` matches arity/order ✓ (500 < K from `8 ≤ K ∧ ¬(K ≤ 500)` ✓).
- **CantorianPower contradiction:** `CantorianPower K := ∀ p : Nat, 1 ≤ p → digit3 (4^K) p ≠ 2` (`GSTClimbInfiniteFamily.lean:390`). Assembly 1 yields `∃ p, 1 ≤ p ∧ digit3 (4^(3^σ*u)) p = 2`; `rw [← hKu] at hp2` (K = 3^σ*u reversed) gives `digit3 (4^K) p = 2`; `exact hCant p hp1 hp2` : False ✓.
- **Crown exit:** `GSTClimbInfiniteFamily.the_act_iff_no_cantorian : GSTTheAct.the_act ↔ ¬∃ K : Nat, 8 ≤ K ∧ CantorianPower K` (`:439`), `.mpr hnc` ✓; `GSTTheAct.full_erdos_of_the_act (h : the_act) : ∀ n : Nat, 9 ≤ n → noTernaryTwo (2^n) = false` (`GSTTheAct.lean:82`) — conclusion matches the goal verbatim ✓. `noTernaryTwo`/`hasTernaryTwo`/`modular_check_base` are reachable because `GSTHypothesisKill` imports `ErdosTernary2` transitively (same for `GSTCanonicalTailLTE.pow4_scaled_mod_next` used in `digit7_period`).

## ITEM 4 — `mahler_sharp_of_six_thin_exclusions` — **PASS**

`MahlerSharp` (`GSTWorldtraceMahlerRelativePrecision.lean:48`, verified):
```lean
¬ ∃ (a u : Nat), (a < 9 ∧ ¬ 3 ∣ a) ∧ (¬ 3 ∣ u) ∧
    ∀ q : Nat, ∃ S : Nat, ∀ s : Nat, S ≤ s →
      (3 : ℤ)^(s+q) ∣ (2 * (u : ℤ) * ((4 : ℤ)^(3^s) - 1)
          - (6 * (a : ℤ) - 27) * (3 : ℤ)^s)
```
- Destructure `⟨a, u, ⟨ha, hna⟩, hu, hlock⟩` matches the definition's shape exactly.
- **Numerator rewrite:** `hnum : (3:ℤ)*(2*(a:ℤ) - 9) = (6*(a:ℤ) - 27)` by `ring` (3(2a−9) = 6a−27 ✓); `rw [← hnum] at hlock` converts MahlerSharp's `6a−27` into the `(3*m)`-form with m := 2a−9, so `lock_iff_thin_solution`'s LHS unifies — the "pre-substitution" is sound and occurs exactly once in `hlock`.
- **a-spectrum (`hspec`, by omega):** `a < 9 ∧ ¬3 ∣ a` over ℕ ⇒ a ∈ {0..8} \ {0,3,6} = **{1,2,4,5,7,8}**. **a = 0 is excluded** because 3 ∣ 0 violates `hna` ✓ (recomputed in Python). The omega derivation is sound (omega handles numeral-`dvd` facts as mod facts; CI green).
- **m-mapping (`hmd`):** a ∈ {1,2,4,5,7,8} → 2a−9 ∈ {−7,−5,−1,1,5,7} — exactly the six-m disjunction `1,−1,5,−5,7,−7` that `E` demands, in the same order; each case closed by `decide` ✓ (recomputed).
- **E-call:** `E _ hmd ⟨u, (lock_iff_thin_solution _ u).mp hlock⟩` — correct: `E (2a−9) hmd : ¬∃ u, ThinSolution (2a−9) u` applied to the witness built from the rewritten lock ✓.

## ITEM 5 — NUMERIC SPOT-CHECKS — **PASS** (10/10, `/home/z/.venv/bin/python`)

| Receipt | Claim | Recomputed | Verdict |
|---|---|---|---|
| `c 1` | 7 | (4³−1)/9 = 7 | PASS |
| `c 2` | 9709 | (4⁹−1)/27 = 9709 | PASS |
| `c 6 mod 2187` | 664 | direct (4⁷²⁹−1)/3⁷ mod 3⁷ = 664; **cube-law recurrence** c_{s+1} = c_s + 3^{s+1}c_s² + 3^{2s+1}c_s³ (mod 2187) gives 1, 7, 961, 97, 1150, 2122, **664** — both routes agree | PASS |
| `2·c6·28 − 5` | 37179 = 17·2187 | residue level 2·664·28−5 = 37179 = 17·2187 ✓; full 436-digit `2·28·c6−5` is exactly divisible by 2187 ✓ (kernel `decide` input honest) | PASS |
| `1328·443 − 1` | 588303 = 269·2187 | ✓, and 1328·443 ≡ 1 (mod 2187), i.e. 443 is the inverse of 2·c6 mod 3⁷ ✓ | PASS |
| `4^28 mod 3^8` | 5188 | 4²⁸ mod 6561 = 5188; base-3 digits (7..0) = 2,1,0,1,0,0,1,1 = **21010011₃** (docstring correct) | PASS |
| `digit7(5188)` | 2 | 5188//2187 % 3 = 2 | PASS |
| head-7 σ=0 branch | u ≡ 28 (mod 3⁷) ⇒ digit7(4^u) = 2 | verified for u = 28+2187w, w = 0..4; period base 4²¹⁸⁷ ≡ 1 (mod 6561) ✓ | PASS |
| head-7 σ≥1 branch | u ≡ 1 (mod 9) ⇒ digit(σ+2) = 2 | verified σ = 1..5, u = 1+9k (window_fire_level1) ; 28 % 9 = 1 (both pins consistent) | PASS |
| `front_law` shape | `digit3 (4^(3^σ*u)) (σ+1) = u % 3` | `GSTTheAct.front_law (v) : ∀ a, digit3 (4^(3^v*a)) (v+1) = a % 3` (`GSTTheAct.lean:117`) — the bank's `rw [front_law σ u, hpin]` instantiates v:=σ, a:=u and closes with `hpin : u % 3 = 2`; numerically confirmed σ ≤ 3, u ≤ 11 | PASS |
| non-rider pins | m ∈ {1,7,−5}: 3 ∣ 2u−m ∧ m ≡ 1 (3) ⇒ u % 3 = 2 | verified mod 3; `head_pin_mod3` algebra (double-and-subtract, inverse of 2 mod 3) sound; fires spot-checked u = 2, 8, 20, rows 1..4 | PASS |

## ITEM 6 — ZERO-LOOPHOLE SCAN — **PASS**

- `rg` over the bank for `sorry | admit | native_decide | axiom | partial | unsafe | implemented_by`: **0 matches** (exit 1). No `@[attribute]`, `macro`, `elab`, `instance` declarations; only three benign `set_option`s (`maxHeartbeats`, `maxRecDepth` — needed for the 436-digit kernel `decide`s — and `exponentiation.threshold 1000`, needed so the kernel evaluates 4⁷²⁹ as a numeral).
- `by decide` uses (receipts A/B, `pow4_28_mod3_8`, `digit7_pow4_28`) are **kernel** `decide`, not `native_decide`; inputs verified exact above.
- CI log `/tmp/ci5/build/3_Run leanprover_lean-action@v1.txt`: **0 `error:` lines, 0 `##[error]` markers, 0 `sorryAx` occurrences anywhere**; "Build completed successfully (17582 jobs)". All **24** `#print axioms` outputs for the bank (16 distinct theorems — exactly the receipt list) read `[propext, Classical.choice, Quot.sound]` or a subset (`digit3_div_shift`: `[propext]`; `windowSecond_eq`: `[propext, Quot.sound]`). **No sorryAx, no custom axioms — "classical-three only" confirmed.** (Note: the CI's own `axiom-audit` step was disabled; the receipts come from the in-file `#print axioms` commands, which the log captures in full.)
- Private lemmas (L1–L6, `thin_of_lock`, `lock_of_thin`, pins, receipts, `digit7_*`, `c_one/c_two`, `fires_m5_head7_pos`) have no individual prints but all feed the 16 printed theorems, so any hidden sorry in them would have surfaced as `sorryAx` in the receipts.

---

## RISKS / RESIDUAL OBSERVATIONS (non-blocking)

1. **The two open rider fires and HC are load-bearing.** `full_erdos_of_six_exclusions` is green *because* H2, H6, HC are hypotheses. The skeleton's `fires_mm1_head4`/`fires_mm7_head1` and their machinery (`tower_reflection`, `window_word`, `window_edge_*`, `first_order_window`) are not formalized; their verification currently lives in external campaign records (derive_B4b/B4c), not in Lean.
2. **H1, H3, H4, H5 could already be discharged** in the assemblies by passing `fires_m1_head5`/`fires_m5_head7`/`fires_mm5_head2`/`fires_m7_head8` — a cosmetic strengthening that would make the remaining gap (H2/H6/HC) more visible in the statement.
3. `window_read` is proven stronger than the skeleton (no `j ≤ σ+1`); consumers expecting the skeleton signature must use `window_read_bounded`. Documented in-file ("VESTIGIAL") — correct call, but downstream code should target the bounded twin for API stability.
4. The bank does not import `GSTCanonicalTailLTE`/`ErdosTernary2` directly (reached transitively via `GSTHypothesisKill`) — compiles today, but a re-import shuffle upstream could break it; explicit imports would be more robust.

## NEXT ACTIONS

1. Formalize the rider-fire machinery on this branch: `tower_reflection` → `window_word` (8·win ≡ m²−4) → `window_edge_head4/head1` → `fires_mm1_head4` (H2), `fires_mm7_head1` (H6), using the now-proven `window_read`/`digit3_div_shift` gluing spine (the hard window-gluing half is already in the bank).
2. Discharge H1/H3/H4/H5 in both assemblies with the four unconditional fires; then the *only* remaining named slots are H2, H6, HC.
3. Then attack HC (`ResidualGhostCompression`) — the last input before `full_erdos_of_six_exclusions` becomes an unconditional Erdős ternary-2 statement.

**Audit verdict: 6/6 PASS. The bank is exactly what it claims — no sorries, no axiom tricks, faithful statements, honest named gaps.**
