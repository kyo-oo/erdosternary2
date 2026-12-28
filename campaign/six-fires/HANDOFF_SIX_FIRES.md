# HANDOFF — THE SIX-FIRES CAMPAIGN (resume protocol for the next session)

Written by the campaign scribe, 2026-12-28, immediately after CI run 52196410330 went green.
This document is the campaign's memory. Read §1 (state), §2 (chain), §3 (remaining work),
§4 (weapon map), §5 (receipts) — in that order — then resume at §3(a).

**One-paragraph state.** The six-exclusion bank `GSTMahlerSixFires.lean` is certified green
on `research/six-fires-bank-20261227` @ `43bc712` (Lean 4.33.0-rc2, 17,582 build jobs, zero
sorry, axiom prints ⊆ {propext, Classical.choice, Quot.sound}). Erdős ternary-2 is now closed
modulo THREE named slots: the two rider fires H2/H6 (mathematics complete and machine-verified
470/470, Lean formalization in progress) and the residual compression HC (empirically hostile —
the bounded form is FALSE; see §3(c)). The bank's assembly
`full_erdos_of_six_exclusions` turns (six fires + HC) into the FULL Erdős statement.

---

## 1. THE STATE

### 1.1 Repo / branch / commit / CI

* **Repo:** `kyo-oo/erdosternary2` on GitHub. Local clone: `/home/z/repos/erdosternary2`
  (working tree clean, on the campaign branch).
* **Branch:** `research/six-fires-bank-20261227`.
* **HEAD:** `43bc712e63c96ebd529b70cf317dfbf8f28d50d2` — "v4: restore the two open lines
  (digit3, c) lost by the v3 header slice — the only regression; everything else stands."
  (Mon Dec 28 00:38:51 2026 +0000.)
* **Bank commit chain** (all on this branch, each pushed and CI-certified):
  1. `a85c21b` — THE SIX-EXCLUSION BANK (formalized core): 678-line `GSTMahlerSixFires.lean`
     + `Main.lean` import + `lakefile.toml` root entry.
  2. `1373b31` — lakefile TOML fix (comma + placement of the root entry).
  3. `806ade2` — v2: line-based assembly, omega-based literal-modulus pins (Mathlib 4.33
     orientation), `c_one` cast fix, `mod_mod_of_dvd` in `digit7_period`.
  4. `0546885` — v3: iff direction repaired (`.mp` for lock→thin), `mahler_sharp` assembly
     restructured (pre-substitution numerator rewrite + decide-closed m-disjunction),
     `digit7_period` via `mod_eq_of_lt`, `split_ifs` for row functions. Zero sorry.
  5. `43bc712` — v4 (HEAD): restored the two open lines (`digit3`, `c`) lost by the v3 slice.
* **CI:** run **52196410330** ("Lean Action CI", run number 3777), event push,
  `head_branch research/six-fires-bank-20261227`, `head_sha 43bc712…`, **conclusion:
  success**. Job `build` (id 161407819721): started 2026-12-28T00:38:55Z, completed
  2026-12-28T01:06:53Z (~28 min). Final build line: **"Build completed successfully
  (17582 jobs)."** URL: https://github.com/kyo-oo/erdosternary2/actions/runs/52196410330
* **Toolchain:** `leanprover/lean4:v4.33.0-rc2` (`lean-toolchain`). Workflow config records
  `axiom-audit-allow: propext,Classical.choice,Quot.sound` (the classical three) and
  `nanoda-allow-sorry: true` (the bank itself has **zero** sorry).
* **Campaign law:** CI only — no local Lean builds. Payloads are pushed and certified by the
  Lean Action CI; derivations are machine-verified with exact big-int Python (+ PARI/GP
  second weapon) before transcription.
* **The bank file:** `GSTMahlerSixFires.lean` at the repo root (625 lines at HEAD;
  `lakefile.toml` root entry at line 126), namespace `GSTMahlerSix`, mirrors at
  `/home/z/my-project/lean-parts/GSTMahlerSixFires.lean`. It is the formalized core of the
  six-exclusion attack whose skeleton is
  `origin/astra/u-star-selector:campaign/u-star-selector/swarm/GSTMahlerSixExclusions.lean`
  — sixteen statement-only stubs, of which the bank has now **proved nine** (see §2.4 for
  the seven that remain).

### 1.2 The bank's 16 certified theorems (axiom-printed in the green run; one line each)

All in namespace `GSTMahlerSix`, file `GSTMahlerSixFires.lean`:

1. **`lock_iff_thin_solution`** — THE LOCK BRIDGE (B1): the moving relative-precision lock
   `(∀q ∃S ∀s≥S: 3^(s+q) ∣ 2u(4^(3^s)−1) − 3m·3^s)` ⟺ the pinning system
   `ThinSolution m u := ∀k≥1, 3^k ∣ 2u·c(k−1) − m`. Both directions, pure integer
   arithmetic (L1–L6: witness factorization, power cancellation under `∣`, uniform depth
   shift, coefficient stabilization `c w ≡ c v [MOD 3^(v+1)]`, k-transfer).
2. **`fires_m1_head5`** — m = +1 fire, UNCONDITIONAL: every locked core fires a ternary 2 at
   row σ+1 (k = 1 pin `u % 3 = 2` + `GSTTheAct.front_law`).
3. **`fires_m7_head8`** — m = +7 fire, UNCONDITIONAL: same row-σ+1 fire (same pin, front law).
4. **`fires_mm5_head2`** — m = −5 fire, UNCONDITIONAL: same row-σ+1 fire.
5. **`fires_m5_head7`** — m = +5 (head-7 stream) fire, UNCONDITIONAL: row `head7Row σ`
   (= σ+2 for σ ≥ 1 via the k = 2 pin `u % 9 = 1` + `GSTDiagonalRead.window_fire_level1`;
   row 7 at σ = 0 via the k = 7 kernel receipt: `u % 3^7 = 28`, `4^28 % 3^8 = 5188 =
   21010011₃`, digit 7 = 2, receipts A/B `2·c 6·28 ≡ 5`, `2·c 6·443 ≡ 1 [MOD 3^7]`).
6. **`digit3_div_shift`** — the floor-shift `digit3 (W / 3^p) j = digit3 W (p+j)`, pure Nat
   division algebra, no hypotheses (the only bank theorem printing just `[propext]`).
7. **`windowFirst_eq`** — the exact binomial first-window shape: for `3^σ ∣ K`,
   `windowFirst σ K = (K/3^σ)·c σ + 3^(σ+1)·(c σ)²·R` with `4^K = 1 + 3^(σ+1)·windowFirst`
   (the defining division never floors; LTE content enters only through
   `four_pow_three_pow_eq`).
8. **`windowFirst_dvd`** — LTE corollary: `3^(σ+1) ∣ 4^K − 1` whenever `3^σ ∣ K`.
9. **`windowFirst_mod`** — window shape mod `3^(σ+1)`: `windowFirst ≡ (K/3^σ)·c σ` — the
   shape `first_order_window` consumes.
10. **`windowSecond_eq`** — the second window is the `2σ+2`-order quotient:
    `windowSecond σ K = (4^K − 1)/3^(2σ+2)`.
11. **`window_read_first`** — order-one read: row `σ+1+i` of `4^K` = digit `i` of
    `windowFirst`, for EVERY `i ≥ 0` (`prefaced_digit` at `s = 1`).
12. **`window_read`** — THE WINDOW GLUE (B4a), core form: row `2σ+2+j` of `4^K` = digit `j`
    of `windowSecond` for EVERY `j ≥ 0` — the skeleton's `hj : j ≤ σ+1` is VESTIGIAL.
13. **`window_read_bounded`** — the skeleton-API wrapper (keeps `hj : j ≤ σ+1` for API
    stability with the consumers `window_word` / `window_edge_*`).
14. **`ghost_lock_thin_of_six_exclusions`** — ASSEMBLY 1: the six fires (H1–H6) ⟹ every
    three-free ghost ray fires: `∀σ ∃p ≥ 1, digit3 (4^(3^σ·u)) p = 2` (via
    `GSTHypothesisKill.ghost_lock_thin` + the bridge; the six m are case-split).
15. **`full_erdos_of_six_exclusions`** — ASSEMBLY 2, THE CROWN ENTRY: six fires + the named
    slot `HC : GSTWorldtraceMahler.ResidualGhostCompression` ⟹ **FULL Erdős ternary-2**:
    `∀ n ≥ 9, noTernaryTwo (2^n) = false`. (Kernel `8 ≤ K ≤ 500` by `modular_check_base`;
    `K > 500` by `exists_three_free_decomp` + HC + the thin law + the fires; then
    `the_act_iff_no_cantorian` + `full_erdos_of_the_act`.)
16. **`mahler_sharp_of_six_thin_exclusions`** — ROUTE A: if NO natural `u` solves any of the
    six pinning systems (`¬∃u, ThinSolution m u` for m ∈ {±1,±5,±7}), then `MahlerSharp`
    holds outright (the six 3-adic points π_a = (2a−9)/(2L) are not natural).

Supporting bank infrastructure (not axiom-printed, all unconditional in the file): the
private B1 chain `lockWitness_factor`, `dvd_mul_cancel_left_int`, `lock_dvd_shift`,
`lock_dvd_shift_one`, `c_stable_sub`, `lock_congr_transfer`, `thin_of_lock`,
`lock_of_thin`; the head-7 machinery `head_pin_mod3`, `c_one`, `c_two`, `head7_lock2`,
`head7_pin_mod9`, `fires_m5_head7_pos`, `head7_receipt_A`, `head7_receipt_B`,
`pow4_28_mod3_8`, `digit7_pow4_28`, `head7_pin_mod3pow7`, `digit7_period`, `digit7_of_pin`;
the definitions `ThinSolution`, `head4Row` (= 3σ+2+σ%2), `head1Row` (= 4, 5, 10 at
σ = 0, 1, 2, then 3σ+2+σ%2), `head7Row` (= 7 at σ = 0, else σ+2), `windowFirst`,
`windowSecond`.

---

## 2. THE CHAIN — how Erdős ternary-2 is now closed modulo named slots

**The target.** Erdős ternary-2: every `2^n` with `n ≥ 9` owns a ternary digit 2
(`noTernaryTwo (2^n) = false`). Equivalently (even half): `the_act` := every `4^K` with
`K ≥ 8` fires; `CantorianPower K := ∀p ≥ 1, digit3 (4^K) p ≠ 2`; the machine-named
Cantorians below 8 are exactly {0, 1, 4}.

The certified chain, bottom-up (every link GREEN unless named otherwise):

1. **ODD HALF (units trit) — GREEN.** `erdos_ternary_2_odd_universal`
   (`ErdosTernary2.lean:553`): ∀ n ≥ 9 odd, `noTernaryTwo (2^n) = false`, because
   `2^(n−1) ≡ 1 [MOD 3]` so `2^n ≡ 2 [MOD 3]` — the units trit itself is the 2.
2. **EVEN HALF.** `n = 2K`: `2^n = 4^K`; K ∈ {5, 6, 7} by explicit receipts
   (`GSTClimbTruthValue.no22_four_pow_five/six/seven`); K ≥ 8 reduces to `the_act`.
3. **THE COLLAPSE — GREEN.** `GSTClimbInfiniteFamily.the_act_iff_no_cantorian`
   (`GSTClimbInfiniteFamily.lean:439`): `the_act ⟺ ¬∃K ≥ 8, CantorianPower K` — the
   completion leaves exactly the Erdős core as the residual.
4. **KERNEL 5..500 — GREEN.** `modular_check_base` (`ErdosTernary2.lean:3489`):
   `hasTernaryTwo (4^a) = true` for every 5 ≤ a ≤ 500 (hard cores 93, 166, 237, 280, 387,
   432, 496 by `mod_check_K16`).
5. **K > 500 (the residual band).** `GSTGhostRay.exists_three_free_decomp`: `K = 3^σ·u`
   with u three-free. The named slot
   `HC : ResidualGhostCompression` (`GSTWorldtraceMahlerRelativePrecision.lean:57`):
   every Cantorian `K > 500` has a ghost-ray core u. Then
   `GSTHypothesisKill.ghost_lock_thin`: every three-free ghost ray carries an
   `m ∈ {±1, ±5, ±7}` and the moving lock; the bank's `lock_iff_thin_solution` converts it
   to `ThinSolution m u`; the six fires then contradict `CantorianPower K` at every σ.
   **This whole step is certified as ASSEMBLY 1 + ASSEMBLY 2 in the bank** — green as
   conditional theorems, with H2, H6, HC as the three named slots.
6. **THE SIX FIRES.** Four are UNCONDITIONAL in the bank: m = 1, 7, −5 (row σ+1) and
   m = +5 (row `head7Row`). The two RIDER fires are fully derived but not yet formalized:
   * **H2 (m = −1):** `ThinSolution (−1) u → ∀σ, digit3 (4^(3^σ·u)) (head4Row σ) = 2` —
     first 2 of the window at edge position σ+σ%2, firing row `3σ+2+σ%2`, all σ ≥ 0.
   * **H6 (m = −7):** `ThinSolution (−7) u → ∀σ, digit3 (4^(3^σ·u)) (head1Row σ) = 2` —
     rows 4, 5, 10 at σ = 0, 1, 2 (exact receipts 418 / 1954 / 118369), then `3σ+2+σ%2`.
   Their mathematics is COMPLETE and machine-verified: `derive_B4b.md` + `derive_B4c.md`,
   **470/470 machine checks** (audit 150/150 + edge 320/320; plus 180/180 windowword,
   78/78 exact big-int e, 18/18 exact full-window chains, ~60 adversarial probes — zero
   unexplained mismatches). Lean formalization in progress (§3(a), §3(b)).
7. **ROUTE A (banked).** `mahler_sharp_of_six_thin_exclusions`: the six thin exclusions
   (no natural u solves any of the six pinning systems) ⟹ `MahlerSharp` unconditionally.

**Compression-slot status.** `ResidualGhostCompression` is THE LAST SLOT. Given MahlerSharp
it is act-equivalent (strategist council §1-R3: Cantorian K > 500 ⟹ core u natural ghost
⟹ u = π_a natural ⟹ L = (2a−9)/(2u) thin rational ⟺ ¬MahlerSharp; conversely the act makes
it vacuous). The bounded/finite-depth variants are empirically FALSE — see §3(c).

### 2.4 Stub ledger (the skeleton's sixteen statement-only stubs)

Proved in the bank (9): `lock_iff_thin_solution`, `window_read` (+
`window_read_bounded`), `fires_m1_head5`, `fires_m7_head8`, `fires_mm5_head2`,
`fires_m5_head7`, `ghost_lock_thin_of_six_exclusions`, `full_erdos_of_six_exclusions`,
`mahler_sharp_of_six_thin_exclusions`.

Remaining (7, in skeleton naming): `tower_reflection`, `first_order_window`, `window_word`
(needs the m-repair, §3(a)), `window_edge_head4`, `window_edge_head1`, `fires_mm1_head4`
(= H2), `fires_mm7_head1` (= H6).

---

## 3. THE REMAINING WORK — precisely

### 3.(a) Formalize B4b — `tower_reflection` + `first_order_window` + `pin_inf` + `window_word`

**Sources:** complete derivations with Lean decompositions in `derive_B4b.md` §2.7 (statement
bank) + §1.2 (reflection proof), §2.2–§2.5 (W1→W2→W3→W4); audited SOUND in `audit_B4b.md`
(§5: no circularity, no silent strengthening; §6: the exact repairs). Numerics: reflection
exact σ = 0..6 (`reflect_check.py`, two-method with PARI); word 180/180 σ = 1..30 × six m
(`windowword_check.py`).

Targets, in dependency order (shared engine first):

1. **`delta_shape` (Lemma A)** — for `σ ≤ s`: `δ_s = c(s+1) − c s ≡ 3^(s+1)·(c σ)²
   [MOD 3^(2σ+1)]`. Proof: `c_succ_eq` (cube law `c(s+1) = c s + 3^(s+1)c_s² + 3^(2s+1)c_s³`)
   + `wave_word_freeze` (`v ≤ w ⟹ c w ≡ c v [MOD 3^(v+1)]`) only. No LTE, no
   `c ≡ 1 [MOD 3]` needed.
2. **`tower_reflection`** — `∃ k : ℕ, 2·c(2σ) + c(σ+1) = 3·c(σ) + 3^(2σ+1)·k`. σ = 0:
   k = 2 (`2·c 0 + c 1 = 9 = 3 + 3·2`; one case split needed). σ ≥ 1: the δ-ladder
   telescoping `3·δ_σ + 2·Σ_{σ<s<2σ} δ_s ≡ c_σ²·3^(2σ+1) ≡ 0 [MOD 3^(2σ+1)]` with the
   geometric sum G1 `Σ_{t=σ+1}^{2σ} 3^t = (3^(2σ+1) − 3^(σ+1))/2`. The I26 binomial-route
   worry is resolved by an EXACT cancellation (§1.3: the j = 2 binomial piece
   `2·3^(σ+1)·((3^σ−1)/2)·c_σ²` completes the cube-law's `3^(σ+1)·c_σ²` to
   `3^(2σ+1)·c_σ²`); numerics k mod 3 = 2 (σ=0), 1 (σ ≥ 1), σ = 4 gives a 3,942-digit k.
3. **`window_first_read` (W1)** — for ANY m: `∃ e F B : ℤ, 2u·c_σ − m = 3^(σ+1)·e ∧
   2·windowFirst = m + 3^(σ+1)·F ∧ F = e + u(u−1)·c_σ² + 2·3^(σ+1)·B`. Engine:
   `one_add_pow_two_term` on `4^K = (1 + 3^(σ+1)c_σ)^u`. Corollary
   **`first_order_window`** (fine as stated, all m): `3^(σ+1) ∣ 2·windowFirst − m`.
4. **`pin_inf` (W3 / PIN∞)** — with `e := (2u·c_σ − m)/3^(σ+1)`: `3^σ ∣ e − u·c_σ²`.
   Locks k = σ+1 AND k = 2σ+1 + `delta_shape` + G1 + freeze. Keep `3^(σ+1)·D` undivided
   through step (e) to avoid the V4 congruence division (Lean-cheapest shape; audit §5).
   Tight: `v₃(e − u·c_σ²) = σ` exactly (150/150) — do NOT try to strengthen to
   mod `3^(σ+1)`.
5. **`window_word` (W4, REPAIRED STATEMENT)** — `3^σ ∣ 8·windowSecond − (m²−4)` **under an
   m-hypothesis** `hm : m ∈ {1,−1,5,−5,7,−7}` (or `Odd m ∧ |m| < 3^(σ+1)`). THE
   SKELETON'S UNRESTRICTED VERSION IS FALSE: `ThinSolution 0 0` holds vacuously and at
   σ = 1 gives `8·0 − (0−4) = 4`, `3 ∤ 4`. Chain: W1 → W2 (the exact floor
   `F = 2·windowSecond + 1`, via division algorithm + uniqueness of `2x ≡ m` in
   `[0, 3^(σ+1))` with explicit witness `r₀ = (m + 3^(σ+1))/2` — valid for odd
   `|m| < 3^(σ+1)`, i.e. the six m at every σ ≥ 1) → W3 → W4
   (`F ≡ u²c_σ² [MOD 3^σ]`, `4u²c_σ² = (m + 3^(σ+1)e)² ≡ m²`). σ = 0: one-liner
   (`3^0 = 1`). Words: −3/8 (m = ±1), 21/8 (m = ±5), 45/8 (m = ±7); word depends on m²
   only (mirror pairs share it; `u₀(m) + u₀(−m) = 3^(2σ+2)`).

**Elaboration repairs (audit_B4b.md §5–§6, apply on transcription):**
* ℤ-side factors must be `(3:ℤ)^(σ+1)` / `(3:ℤ)^σ` (the §2.7 sketches mix ℕ literals with
  ℤ arguments — won't elaborate as written).
* `(u:ℤ)*(c σ)^2` needs an explicit `↑((c σ)^2)`.
* `pin_inf` may keep `∀σ` (σ = 0 genuinely provable — the §2.4 chain goes through with
  empty sum, D = 0); `window_word` keeps the σ = 0 split.
* `B : ℤ` (vs the derivation's `B₀ ∈ ℕ`) is a weakening — fine.
* The `e`s of `window_first_read` and `pin_inf` are pinned by the same defining equation
  `2u·c_σ − m = 3^(σ+1)·e` — identify them by it; no circularity.
* Doc-level fixes so wrong color doesn't propagate into Lean comments: v₃(45/8) = **2**
  for m = ±7 (not 1; 45 = 9·5 — visible in the σ = 2 data); the §2.6 case-table row
  "m odd ⟹ j = 1" needs hypothesis `|m| < 3^(σ+1)` (odd m ∈ [3^(σ+1), 2·3^(σ+1)) ⟹ j = −1,
  word m²+4; odd m ∈ (−2·3^(σ+1), −3^(σ+1)] ⟹ j = +3, word m²−12; machine-checked
  σ = 2, m ∈ {29, 31, 53} / {−29, −31, −53}).

**Part file:** `/home/z/my-project/lean-parts/B4b_word.lean` — drafted (56 lines), currently
contains the header docstring and the `delta_shape` skeleton with three `sorry`s at lines
52–54 (the remaining gap is the freeze-to-ℤ-multiple step `∃ w : ℤ, (c s : ℤ) − (c σ : ℤ) =
3^(σ+1)·w` from the Nat congruence — use the `Nat.div_add_mod` + whole-equation cast
pattern of `c_stable_sub` in the bank, or finish the `Int.sub_dvd_iff_dvd` route the draft
started). NOTE: the handoff brief mentions part files
`B4b_reflection.lean` and `B4c_edge.lean`; the actual directory holds the single
`B4b_word.lean` covering all of B4b (delta_shape, geo_sum, ladder, tower_reflection,
window_first_read, first_order_window, pin_inf, window_word per its docstring).
`B4c_edge.lean` does NOT exist yet — create it for §3(b) (or extend `B4b_word.lean`).

### 3.(b) Formalize B4c — `pin_two` + TW + the edge laws + the two rider fires

**Source:** `derive_B4c.md` — verdicts §"VERDICTS", engine + proofs §1–§2, exact receipts
§3, controls §4, numerics §5 (edge_check.py → edge_check.out, 345 lines, ALL CHECKS
PASSED), **§6 = the Lean lemma chain (Levels 0–7)**, §7 valuation ledger, §8 bottom line.

Targets (the §6 Levels, abridged to signatures):

* **Level 0:** `thin_lock_u_mod3` / `thin_lock_u_mod9` — `u ≡ 2m [MOD 9]` (locks k = 1, 2;
  c 0 = 1, c 1 = 7).
* **Level 1 — `pin_two` (PIN2, THE ONLY NEW DEPTH):** `e ≡ u·c_σ² − 2·3^σ·u·c_σ³
  [MOD 3^(σ+2)]` — locks σ+1 and **2σ+3** only; freeze + cube-law telescope to `c(2σ+2)`
  + G1′ `Σ_{t≤σ+1} 3^t = (3^(σ+2)−1)/2` + congruence division (keep `3^(σ+1)·D′`
  undivided until the last step). PIN∞ (B4b) is the mod-3^σ shadow of this.
* **Level 2 — TW-general (`window_third`):** for odd `|m| < 3^(σ+1)`, σ ≥ 1:
  `3^(σ+2) ∣ 8·windowSecond − (m²−4) + 8u·3^σ − (2mu + 2·C(u,3))·3^(σ+1)`.
* **Level 3 — G-specialization (`window_third_G`):** `8·windowSecond ≡ m² − 4 +
  G(m)·3^σ [MOD 3^(σ+2)]` with **G(m) = 4 ⟺ m ≡ 5 [MOD 6]** (riders m = −1, −7, and
  m = +5), **G(m) = 5 ⟺ m ≡ 1 [MOD 6]** (m = +1, −5, +7). G depends on m ALONE (locks
  k ≤ 2 + Lucas `C(u,3) ≡ digit_1(u) [MOD 3]` — replaceable by the period-9 induction +
  `decide` on u mod 9).
* **Level 4 — bump form (`window_edge_shape_head4/head1`):** for G = 4:
  `windowSecond ≡ w_m + 2·3^σ + 3^(σ+1) [MOD 3^(σ+2)]` with explicit word witnesses
  `W₁(σ) := 3·(9^(σ/2+1)−1)/8` (w₋₁ = −3/8, trits [j odd], all ∈ {0,1}) and
  `W₇(σ) := 9 + 3·(9^(σ/2+1)−9)/8` (w₋₇ = 45/8, deviation from w₋₁ only at positions
  1, 2).
* **Level 5 — THE EDGE LAWS:** `window_edge_head4` (m = −1, ALL σ ≥ 0):
  `digit3 (windowSecond σ (3^σ·u)) (σ + σ%2) = 2`; `window_edge_head1` (m = −7, σ ≥ 3):
  same. E-packaging: `E := d_σ(w) + 3·d_{σ+1}(w) + 5 ∈ {8, 6} [MOD 9]` — digit pair
  (2,2) [σ even] / (0,2) [σ odd]; E = 9 (the carry cascade) occurs only at m = −7, σ = 2.
  σ = 0 of (A): one-liner from the k = 2 lock (u ≡ 7 [MOD 9] ⟹ digit_0(windowSecond) = 2).
* **Level 6 — the rider fires:** `head4_row_fires` / `head4_row_first`,
  `head1_row_fires` / `head1_row_first`: `digit3 (4^(3^σ·u)) (3σ+2+σ%2) = 2` and the
  first-2 certificate (all earlier rows clean: band 0..σ zeros from
  `4^K = 1 + 3^(σ+1)·windowFirst`; band σ+1..2σ+1 = the r-part
  `r = (m + 3^(σ+1))/2` — all trits 1 for m = −1, trits 1 except position 1 for m = −7 —
  2-free; band 2σ+2.. = window digits, word 2-free below the edge). These are the
  drop-ins for the bank's **H2** (`fires_mm1_head4`, m = −1) and **H6**
  (`fires_mm7_head1`, m = −7) — the assemblies then become fully unconditional in the
  fire slots.
* **Level 7 — the σ ∈ {0, 1, 2} receipts for m = −7** (finite decide-level):
  `4^u ≡ 418 [MOD 3^6]` (row 4; u ≡ 544 [MOD 3^6]), `4^(3u) ≡ 1954 [MOD 3^7]` (row 5;
  3u ≡ 1632), `4^(9u) ≡ 118369 [MOD 3^12]` (row 10; 9u ≡ 90189). The skeleton's pinned
  residues are EXACT — no repair needed (the earlier "u = 58 should replace 544"
  suspicion was an artifact of too-shallow pinning).

Dependencies (derive_B4c §7): PIN2 = freeze + cube law + lock 2σ+3 (no LTE, no reflection
law). TW = W1 + W2 (B4b) + PIN2. (A)/(B) = TW + Lemma 4 + witness trits. The fires =
(A)/(B) + `window_read` (B4a, already banked). Controls (recorded, not needed): the four
non-riders die earlier — rows σ+1 for m ∈ {+1, −5, +7} (digit at row σ+1 = `u·c_σ ≡ u ≡
2m ≡ −m [MOD 3]` = 2), row σ+2 for m = +5.

Useful pinned-core receipts for testing (u₀ = Hensel core): m = +1: 125102, m = +7:
344273, m = −1: 406339, m = +5: 94069, m = −5: 437372, m = −7: 187168 (mod 3^12);
u₀(5) = 28 [MOD 3^7], u₀(−7) = 544 [MOD 3^6]; pinned(−1) = 1, 7, 16, 43, 43, 286, 1744,
6118, …; pinned(−7) = 1, 4, 4, 58, 58, 544, 1273, 3460, 10021, …

### 3.(c) THE LAST SLOT — `ResidualGhostCompression`

**The experiment.** `compression_experiment.py` / `compression_experiment.txt` (assembled
2026-12-27 22:39:40, runtime 53.2s): enumerated EVERY finite-depth Cantorian survivor —
all `u` with `u % 3 ≠ 0` in `[0, 3^(2σ+3))` such that rows 1..3σ+8 of `4^(3^σ·u)` are all
clean (trits ≠ 2), exact arithmetic mod `3^(3σ+9)` — for σ = 2..6, twice (brute force AND
a provably equivalent two-stage window enumeration; the two agree exactly).

**The decisive negative finding:**
* **Survivor counts:** σ = 2: 7, σ = 3: 25, σ = 4: 149, σ = 5: 550, σ = 6: 2120 —
  ×4-growing dust (ratios 3.57, 5.96, 3.69, 3.85); stage-1 window classes = 2^σ exactly
  (4, 8, 16, 32, 64) — the perfect binary tree.
* **Off-ghost:** survivors lying on a ghost stream mod 3^(σ+1): NO. Equal to a ghost
  residue mod 3^(2σ+3): NO. On-ghost totals: 1 of 2851 (the σ = 2, m = −7 ghost), 0 for
  σ ≥ 3. Agreement depths shallow (2–12) — the dust is NOT concentrating on the six
  streams.
* **Lock tests:** E3 (deep ghost middle-third test, k = 3..2σ+3): **2850/2851 FAIL**.
  E4 (fixed-m lock, m ∈ {±1, ±5, ±7}, k = 2..2σ+3): **2850/2851 FAIL** (the single
  locked survivor is the σ = 2 ghost). First counterexample: σ = 2, **u = 940 [MOD 3^7]**:
  `(c·940) mod 27 = 1 ∉ [9, 18)` at k = 3; `2·940·L mod 3^7 = 1730` — no fixed m.

**Conclusion:** the BOUNDED compression — "every sufficiently-deep Cantorian survivor is
on a ghost stream / satisfies the middle-third or lock conditions at bounded depth" — is
**empirically FALSE** at these scales. The slot needs the FULL INFINITE statement
(`∀k`). No finite-depth proof exists, structurally: the preimage
`φ⁻¹(C) = {x ∈ ℤ₃ : 4^x three-free}` (C = three-free 3-adics, φ = exp(3L·)) is a PERFECT
2-children 3-adic Cantor set — `unique_dead_child` (every alive prefix has exactly ONE
dead child, t = (2 − noise) mod 3) makes the survivor tree a perfect binary tree (2^j
rider residues mod 3^(j+1) at every level; the experiment's stage-1 classes = 2^σ confirm
it) with uncountably many infinite paths containing 0, 1, 4. A fixed depth D kills only
finitely many paths. Supporting empirics (strategist council §2): minfire grows ≈
log_{3/2} N (record maxima 11@K36, 13@K93, 15@K166, 21@K567); rider survivor death-rows
track the level (10, 15, 15, 15, 19 for j = 3..7) — never bounded; Cantorians in [0, 2500]
= exactly {0, 1, 4}.

**What remains structurally — three ways:**
1. **The compression itself** (hard, open): prove the full ∀k ghost law from Cantorian
   quietness — the "one depth ⟹ all depths" bridge. Given MahlerSharp it is exactly
   act-equivalent (so this is the act re-posed, not an easier target). The precise
   obstruction (council §3): one quiet sheet of the cube-law dynamics
   (`Q ↦ Q + 3^(σ+1)Q² + 3^(2σ+1)Q³`) pins EXACTLY ONE new diagonal trit
   (`trit_{σ+1}(Q_1) ≡ trit_{σ+1}(Q) + 1 [MOD 3]` since Q ≡ 1 [MOD 3]); nothing in K's
   quietness forces the next sheet's band digit. Revisit only with a genuinely new
   all-depths rigidity mechanism (the Π/Navigation transport hopes are the recorded
   unpaid ideas).
2. **The climb route (R1):** `∀K ≥ 8 ∃p ≥ 3, HappyCell (carry4(4^K)p, digit3(4^K)p)` —
   strictly STRONGER than the act (`climb_gives_the_act` green). Socket only; the
   worldtrace simulation (N = 1500, 1490 climb instances) is the act's deepest empirical
   certificate. HOLD; do not attack directly.
3. **A new mechanism** — the strategist's designated endgame (R4): the least-Cantorian
   selector descent. Let m := the least K ≥ 8 with `4^m` quiet (exists ⟺ act false);
   bridge A (copied window cuts `r = m mod 3^L`, `4^r < 3^(L+1)`) and bridge B (the ÷4
   predecessor: quiet `4^m` ⟹ `(4^(m−1) quiet ↔ all maximal 1-runs of 4^m even)` — the
   reverse-carry automaton, states 0,1,3) are paid; the unpaid premise is the SELECTOR
   covering every least-candidate state. Known obstruction (machine-named, harmless to
   the act): the no-cut family `K_J = 858 + Σ_{j=7}^{J} 3^j` admits no proper bridge-A
   cut (all fire at row 6 anyway for J = 7..14). Bridge B's first consequence: the least
   Cantorian m ≥ 8 owns an ODD maximal run of 1s in `4^m` — the packet law (survival h ⟺
   `2^h·δ < 3^r`, δ = 3^a − (2^t mod 3^a), peel-bottom-first; absorbers K = 615/3045) is
   the designed weapon. Also on the table: the honest quantitative reformulation
   "every K ≥ 8 fires by row C·log K" (minfire(K) = O(log K)).
   Related but independent: **MahlerSharp (R2)** — the crown's OTHER unproven slot — has a
   complete PAPER proof in-repo (`WORLDTRACE_GHOST_RAY_EXCLUSION_PROOF.md` §17 + the
   Mahler x+1−2/x-integration of HFTAIL_HANDOFF §3) and is the strategist's TOP PICK
   (formalization, heavy but mechanical). Once banked, the crown collapses to the
   compression slot alone.

**Kill list (do NOT spend effort — council §5):** any fixed-depth finite-computation
closure (the perfect binary tree kills it); survivor-density/counting arguments;
re-running the cascade past level 5 by hand (`feedback_fire_of_class` already generalizes
it — the ladder never finishes alone).

---

## 4. THE WEAPON MAP — where every artifact lives

### 4.1 Derivations and audits — `/home/z/my-project/tool-results/`

| Artifact | Content |
|---|---|
| `derive_B1.md` | The lock bridge `lock_iff_thin_solution`: complete Lean-ready derivation (L1–L6 + both directions), §8 numeric receipt (six-m cores mod 3^12 + m = ±2 controls + the off-by-one lock-depth ⟷ thin-depth test), §9 name-drift risk register for the pinned toolchain. |
| `derive_B2_B3.md` | The four non-rider/head-7 fires: complete σ-uniform proofs; the k = 7 kernel pin u ≡ 28 [MOD 3^7] with receipts A/B; §7 machine receipts (`B3_receipts.py`). |
| `derive_B4a.md` | `window_read` (window gluing): full derivation, §9 the complete Lean drop-in block, §10 worked examples, §11 receipts (8,029 Python + PARI, σ ≤ 6, j far past the vestigial bound). |
| `derive_B4b.md` | `tower_reflection` + `window_word` (W1–W4, PIN∞): verdicts, proofs, §2.7 Lean decomposition (the statement bank for §3(a)), §2.8 numerics 180/180, §3 valuation ledger V1–V7. |
| `audit_B4b.md` | The DOUBTER's adversarial audit of W3/W4: SOUND; 150/150 + 78/78 exact + 18/18 exact windows + probes P1–P8; §5 elaboration repairs; §6 the two remark-level doc fixes. |
| `derive_B4c.md` | The edge laws (A)/(B) + TW engine + rider row functions: verdicts, proofs §1–§2, exact σ ∈ {0,1,2} receipts §3, controls §4, numerics §5 (edge_check.out, ALL PASS), **§6 Lean chain Levels 0–7 (the statement bank for §3(b))**, §7 ledger V8–V16, §8 bottom line. |
| `compression_experiment.py` / `compression_experiment.txt` | The survivor experiment (E1–E4 + VERDICT) — the decisive negative finding for the bounded compression (§3(c) above). |
| `strategist_rank.txt` | The war council: certified board, route verdicts R1–R5, the uniform-depth question answered FALSE three ways, the compression anatomy ("one quiet sheet pins exactly one new diagonal trit"), the ranked battle plan, evidence receipts. |

### 4.2 Machine-receipt scripts — `/home/z/my-project/tool-results/`

`B3_receipts.py` (B2/B3 fires), `reflect_check.py` (reflection, exact σ ≤ 6),
`windowword_check.py` (W1–W4/word, σ = 1..30 × six m),
`audit_W3W4_blast.py` + `audit_W3W4_blast_output.txt` (the independent audit blast),
`edge_check.py` + `edge_check.out` (edge laws, 345 lines ALL PASS),
`compression_experiment.py` (embedded in the .txt), `verify_B1.py` (B1 identities).
Run with `/home/z/.venv/bin/python`. Ancillary: `L_tower.py`/`L_tower.txt` (c-tower
aperiodicity verdicts), `kernel5000.txt`, `kernel_K3000.txt` (+ verifier at
`/home/z/my-project/scripts/kernel_K3000_verify.py`), `padic_stage1.py`/`padic_stage2.py`
(scripts/), `padic_preimage.txt`, `S12.txt`, `S16.txt`, `attack/setup.py`,
`attack/dust.py`.

### 4.3 Lean part files — `/home/z/my-project/lean-parts/`

| File | Status |
|---|---|
| `B1_bridge.lean` (246 ln) | The lock-bridge part file — MERGED into the bank. |
| `B2_B3_fires.lean` (224 ln) | The four fires part file — MERGED. |
| `B4a_window.lean` (162 ln) | The window-gluing part file — MERGED (rename `window_read_bounded` per its header). |
| `B4b_word.lean` (56 ln) | **IN PROGRESS** — docstring + `delta_shape` skeleton with three `sorry`s (lines 49–54); covers delta_shape, geo_sum, ladder, tower_reflection, window_first_read, first_order_window, pin_inf, window_word. NOTE: `B4b_reflection.lean` and `B4c_edge.lean` (names in the brief) do not exist on disk; `B4c_edge.lean` must be created for §3(b). |
| `B5_assembly.lean` (86 ln) | The three assemblies part file — MERGED. |
| `GSTMahlerSixFires.lean` (625 ln) | THE BANK (the CI-green payload, identical to the repo file at HEAD). |

### 4.4 The repo and the branch

* Local clone: `/home/z/repos/erdosternary2` (clean, on `research/six-fires-bank-20261227`
  @ `43bc712`). Remote: `github.com/kyo-oo/erdosternary2` (token embedded in the remote
  URL — check `git remote -v`).
* The bank: `GSTMahlerSixFires.lean` (repo root) + `lakefile.toml` root entry (line 126) +
  `Main.lean` import. Toolchain pin: `lean-toolchain` = `leanprover/lean4:v4.33.0-rc2`.
* The skeleton (statement source, 16 stubs + definitions):
  `origin/astra/u-star-selector:campaign/u-star-selector/swarm/GSTMahlerSixExclusions.lean`
  — read-only reference; the bank replaces its stubs.
* Key repo anchors consumed by the bank (all green): `GSTTowerFire.four_pow_three_pow_eq`,
  `GSTTowerFire.c`, `c_succ_eq`, `one_add_pow_two_term`, `prefaced_digit`,
  `GSTGhostRay.c_stable` / `wave_word_freeze`, `GSTTheAct.front_law`,
  `GSTTheAct.full_erdos_of_the_act`, `GSTDiagonalRead.window_fire_level1` /
  `digit3_mod_congr`, `GSTClimbInfiniteFamily.the_act_iff_no_cantorian` /
  `CantorianPower` / `cantorian_no_two`, `GSTGhostRay.exists_three_free_decomp` /
  `GhostRay`, `GSTHypothesisKill.ghost_lock_thin`, `GSTWorldtraceMahler.ResidualGhostCompression`
  / `MahlerSharp` (`GSTWorldtraceMahlerRelativePrecision.lean:48/57`),
  `modular_check_base` (`ErdosTernary2.lean:3489`), `has_two_imp_not_no_two`,
  `erdos_ternary_2_odd_universal` (`ErdosTernary2.lean:553`).

### 4.5 CI receipts and the token

* Green run: **52196410330** (job `build`, id 161407819721). Re-download the log anytime:

  ```bash
  TOKEN=$(cat /home/z/my-project/secrets/ghtoken.txt)
  curl -s -L -H "Authorization: token $TOKEN" \
    https://api.github.com/repos/kyo-oo/erdosternary2/actions/jobs/161407819721/logs
  ```

  (a session copy was saved at `/tmp/ci_52196410330.log` — /tmp is volatile). The bank's
  prints are at log lines 12523–12548; "Build completed successfully (17582 jobs)." at
  line 12629.
* **Token:** `/home/z/my-project/secrets/ghtoken.txt` — GitHub PAT (40 chars),
  **EXPIRY 2026-12-30. RENEW BEFORE IT LAPSES** (the remote URL embeds it; CI pushes,
  API queries and log downloads all depend on it).

---

## 5. THE RECEIPTS — the axiom-print list from the green run, verbatim

From CI job log 161407819721 (run 52196410330, head_sha 43bc712, timestamps
2026-12-28T00:55:32Z). Sixteen unique theorems; every print is a subset of the classical
three {propext, Classical.choice, Quot.sound}. Verbatim, timestamps stripped:

```
ℹ [17576/17582] Built GSTMahlerSixFires (7.6s)
info: GSTMahlerSixFires.lean:230:0: 'GSTMahlerSix.lock_iff_thin_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:266:0: 'GSTMahlerSix.fires_m1_head5' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:274:0: 'GSTMahlerSix.fires_m7_head8' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:282:0: 'GSTMahlerSix.fires_mm5_head2' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:416:0: 'GSTMahlerSix.fires_m5_head7' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:517:0: 'GSTMahlerSix.digit3_div_shift' depends on axioms: [propext]
info: GSTMahlerSixFires.lean:518:0: 'GSTMahlerSix.windowFirst_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:519:0: 'GSTMahlerSix.windowFirst_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:520:0: 'GSTMahlerSix.windowFirst_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:521:0: 'GSTMahlerSix.windowSecond_eq' depends on axioms: [propext, Quot.sound]
info: GSTMahlerSixFires.lean:522:0: 'GSTMahlerSix.window_read_first' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:523:0: 'GSTMahlerSix.window_read' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:524:0: 'GSTMahlerSix.window_read_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:613:0: 'GSTMahlerSix.lock_iff_thin_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:614:0: 'GSTMahlerSix.fires_m1_head5' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:615:0: 'GSTMahlerSix.fires_m7_head8' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:616:0: 'GSTMahlerSix.fires_mm5_head2' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:617:0: 'GSTMahlerSix.fires_m5_head7' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:618:0: 'GSTMahlerSix.digit3_div_shift' depends on axioms: [propext]
info: GSTMahlerSixFires.lean:619:0: 'GSTMahlerSix.windowFirst_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:620:0: 'GSTMahlerSix.window_read' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:621:0: 'GSTMahlerSix.ghost_lock_thin_of_six_exclusions' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:622:0: 'GSTMahlerSix.full_erdos_of_six_exclusions' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GSTMahlerSixFires.lean:623:0: 'GSTMahlerSix.mahler_sharp_of_six_thin_exclusions' depends on axioms: [propext, Classical.choice, Quot.sound]
✔ [17577/17582] Built GSTMahlerSixFires:c.o (141ms)
```

(The first block is the in-file `#print axioms` after each theorem; the second block is
the file's closing §6 print list. No other prints exist for the bank; no sorry-warnings,
no errors.)

Closing lines of the run:

```
✔ [17582/17582] Built erdosternary2:exe (4.8s)
Build completed successfully (17582 jobs).
```

Run metadata: "Lean Action CI" #3777, run id 52196410330, branch
`research/six-fires-bank-20261227`, sha `43bc712e63c96ebd529b70cf317dfbf8f28d50d2`,
conclusion **success**, 2026-12-28T00:38:55Z → 2026-12-28T01:06:53Z, toolchain
`leanprover/lean4:v4.33.0-rc2`, workflow axiom-audit-allow
`propext,Classical.choice,Quot.sound`.

---

## 6. RESUME HERE

1. **§3(a):** finish `B4b_word.lean` (close the three `delta_shape` sorries — the
   `Int.sub_dvd_iff_dvd` step, cf. `c_stable_sub` in the bank — then transcribe
   tower_reflection / window_first_read / first_order_window / pin_inf / window_word from
   derive_B4b.md §2.7 with the audit §5–§6 repairs). Push, watch CI.
2. **§3(b):** create `B4c_edge.lean`, transcribe derive_B4c.md §6 Levels 0–7
   (PIN2 is the only new depth), land `fires_mm1_head4` / `fires_mm7_head1`, drop H2/H6
   from the assemblies. Push, watch CI.
3. **§3(c):** the compression slot. No bounded shortcut exists (2850/2851 fail). Choose:
   the full ∀k compression (act-equivalent given MahlerSharp), the selector descent
   (council STRIKE 2), or formalize MahlerSharp (council STRIKE 1 — complete paper proof
   in-repo, unconditional yield, collapses the crown to the compression alone).
4. **Before anything else:** renew the GitHub token (expiry 2026-12-30).

*The act dies by pincer: bank the six fires, then run the descent.* — strategist council,
bottom line.
