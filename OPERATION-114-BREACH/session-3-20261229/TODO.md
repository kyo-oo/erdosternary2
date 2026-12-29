# OPERATION 114 — TODO LEDGER (rebuilt 2026-12-29 in a fresh sandbox)

## 0. WHERE THINGS LIVE (survives sandbox reset: everything is inside the project folder)

| Item | Path | Notes |
|---|---|---|
| Project folder | `/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/` | persistent |
| Repo clone | `erdos-clone/` (= `/home/z/erdos-clone`) | `kyo-oo/erdosternary2`, detached at `2ef4438` (SK-128) |
| Latest prior state | `operation-114/prior-state/` | copies of v-wave, k-wave, directive, shared-brief docs |
| Saved brief | `operation-114/OPERATION-114-BRIEF.md` | verbatim, token redacted |
| Reports | `operation-114/reports/` (= `/home/z/breach-reports`) | seat reports go here |
| Operation dir | `operation-114/` (= `/home/z/my-project/operation-114`) | |
| Scripts | `scripts/` | reusable, run with `python3 -I` |
| Lean check lane | `operation-114/lean-check/` | core-only files + `lean-toolchain` |
| Token | `/tmp/.gh_token` (mode 600, not in any project file) | **rotate it: it was pasted into chat** |

Branches that matter (all in `kyo-oo/erdosternary2`, toolchain `leanprover/lean4:v4.33.0-rc2`):
`astra/u-star-selector` @ `2ef4438` (SK-128, base of this brief) → `astra/nonlinear-breach-114` @ `11eb438`
(Operation 114 K-wave + V-wave — **this brief was already run once there**) → `operation-114/breach-results` @ `873105b2` (first 114 wave).

## 1. SETUP — DONE

- [x] GitHub read with the supplied token; repo and commit located (`astra/u-star-selector` is a branch, not a repo).
- [x] Repo cloned; branches fetched; checked out at `2ef4438`.
- [x] elan + Lean `v4.33.0-rc2` + Lake installed (`~/.elan/bin`).
- [x] Core-only Lean lane recompiled locally: `certificate.lean` (axioms `propext, Classical.choice, Quot.sound`), `theorem1.lean`,
      `kills.lean`, `mod8_lemma.lean`, `odd2_lemma.lean`, `descent.lean`, `bridgeb.lean` — all exit 0, no `sorry`/`admit`/axioms.
- [x] Python 3.12.16 + sympy 1.14.0 + mpmath 1.3.0 confirmed (`/home/z/.venv/bin/python3`).
- [x] Brief saved; TODO written; prior progress read (shared chat + all three result branches).
- [ ] **Mathlib cache — NOT installed.** Sandbox has ~5 GB free; the Mathlib build cache is larger. The repo monolith
      (`ErdosTernary2.lean`, 794 KB, Mathlib-dependent) cannot be compiled here; it is covered by the repo's GitHub Actions CI.
      The campaign's own Lean lane is core-only and does not need Mathlib.
- [ ] No Wolfram Engine in this sandbox. All computation is exact Python (big-int) — equivalent for integer digit questions.

## 2. STATE OF RECORD (what is actually established, independently re-checked here)

**Target:** ∀ K ≥ 5, ∃ p, d_p(4^K) = 2, with d_p(x) = (x / 3^p) % 3 (LSB-indexed). `quiet(x)` := no ternary digit equals 2.

| Claim | Status | Evidence |
|---|---|---|
| K ≡ 2 (mod 3) ⇒ d_1(4^K) = 2 | **PROVED, Lean-verified here** | `certificate.lean` / `theorem1.lean`, exit 0 |
| L1_EXCL ∧ L0_EXCL ⇒ Target | **PROVED, Lean-verified here** (trivial residue split; hypotheses ARE the open part) | `certificate.lean` |
| L1_EXCL: ∀ v ≥ 2, v ≠ 4: ¬quiet(4^(3v+1)); L0_EXCL: ∀ v ≥ 1: ¬quiet(4^(3v)) | **OPEN — the whole problem** | all three prior campaigns end "RESEARCH RESULT" |
| Theorem I (spine), 3-adic u* | numerically confirmed 960/960 | `operation-114/audit-intelligence-output.txt` |
| Theorem II (nonlinear boundary), 3-adic u* | numerically confirmed 960/960 | same |
| Theorem III witness K = 398808318 | numerically confirmed (row 4 linear / row 24 physical) | same |
| Theorems I–IV "Lean verified" | **cannot be audited:** `GSTUSTARTransfer.lean` is not on any branch | needs upload |
| K-wave / V-wave "banked laws" (Fibonacci adjacency, retreat law, valuation ladder, …) | asserted in seat reports; **not re-verified here** | see §4 |

This is the powers-of-4 case of a long-standing open digit problem (the same family as Mahler's 1957 Z-number
problem: digits of (3/2)^n, (4/3)^n). No prior campaign closed it and nothing in the corpus is a proof.

## 3. AUDIT FINDINGS THIS SESSION

1. **Notation trap in the brief.** §1 defines u* = log_3(4)/3 as a real number. The Lean statements and
   `SHARED-BRIEF.md`/`PINNED-CONVENTIONS.md` use u* = log(4)/3 in **Z_3** (digits 1,2,1,0,2,2,…). Read literally,
   Theorem I fails in 948/960 tests; read 3-adically it holds in 960/960. Every agent brief must state this.
2. The brief was already executed once (K-wave 74 seats, V-wave 80 seats) and ended at the single open wall
   ABSORB-TERMINATE ≡ L-JOINT ≡ socket integer-exclusion (M_∞ ∩ Z_+ = ∅).
3. The four source files listed under "YOUR NEW SOURCE MATERIAL" exist only in another sandbox.

## 4. CARRIED-OVER OBLIGATIONS (from v-wave/TODO.md)

- [ ] Re-verify the banked laws with independent code before any synthesis relies on them:
      Fibonacci adjacency law nb(m) = F_{m+1}; retreat law first2(4^(4+3^t k)) ≥ t+1; stratified valuation ladder;
      descent-step closed form; portrait law; four-wall partition (V12); cascade law; tiling iff.
- [ ] Verification walls (range-labelled receipts): 4^m quiet ⟺ m ∈ {0,1,4}; both faces non-quiet.
- [ ] Lean ports still open: Theorems I/II (core-only), Fibonacci law, descent.lean / bridgeb.lean real content
      (they compile, but are placeholders relative to the K-wave's 458-line certificate B, which was lost).

## 5. OPERATION 114 SEAT LEDGER

Execution constraint: this session runs **at most 4 subagents concurrently**. The 114 seats are therefore run
in order of value, 4 at a time; each wave is verified by Command before the next is dispatched. Seats are skipped
only when an earlier seat or audit already settles them (recorded here with the reason).

### Priority attacks (Command-supervised)
- [x] OMEGA — amplification: Quiet(4^K) ⇒ ∃ a,j ∀B ∃s≥B Quiet(4^(a+3^s j)). **DEAD as a route** (C-AMP): with the socket it
      would force some n ≥ 1 with n·u* in the 3-adic Cantor set (open, Mahler-type), and refuting it for a given (a,j) needs
      orbit equidistribution for a specific irrational (open). Attack INFINITY not yet run.
- [x] PI — correction field Δ_i (A01): exact zone structure PROVED; digit constraints never contradict row by row, so no
      bounded-delay repair exists (confirmed by Command: 83–85 digit exponents with first 2 beyond column 170).
- [ ] INFINITY — simultaneous incompatible coordinate observations

### Wave 1 — COMPLETE (4 seats; every load-bearing number re-checked by Command)
| Seat | Verdict | Key result | Command check |
|---|---|---|---|
| A01 | PARTIAL | zones, finite determination, two-term and cubic formulas; no bounded f(M,s) for M ≥ s+1 | two-term zone 10800/10800; witnesses rebuilt |
| F-CUBE | PARTIAL | carry recurrence, forced-seed trichotomy, tiling law; "cores × shifts" can never exclude 4^m; F_ε census to 3^18 | congruence 5444/5444; census identical to 3^10 |
| C-AMP | PARTIAL | linear socket kills 57.1% of exponents (density exists; proved bracket [0.5705913, 0.5718913]), silent on 42.9%; D(n) census to 10^8 | 57.13%/22.08%; 0/3000 prediction failures; all 7 D records |
| I-00 | audit | all constants MATCH; two pinned laws FALSE; its claim that the adjacency law is false was itself refuted | see reports/COMMAND-AUDIT-CHECK.md |

**Corrections the corpus must adopt (verified):**
1. Theorem II's pinned "all v" form `d_{2(s+v)+2} = (L_{s+2v+1}+2) mod 3` is false for v ≥ 1 (237/360 fail at v = 1).
   Correct: rows s+1..2s are the digits of `c + 3^(s+1)·c²·(2·4^a)⁻¹`. For 3 | j the edge sits at `v = v₃(j)` (C-AMP).
2. The threshold law "clean shift ⟺ j ≥ M+1" needs the hypothesis "core non-quiet" (c = 28 is a counterexample).
3. The Fibonacci adjacency law nb(m) = F_{m+1} **holds** under the corpus definition (m ≤ 9); ignore audit item G2.
4. The quiet exception on the σ = 1 face is v = 1 (K = 4), not v = 4.

### Wave 2 — RUNNING (4 seats)
- [x] I-01 adversarial review of A01 and C-AMP proofs — **no PROVED claim overturned.** Corrections: A01 §5 formal restatement is false at K = 4 (must exclude a + 3^(n−1)j = 4); A01's K = 160617 first 2 is at 32; C-AMP's summary bracket must be the exact [0.5705913, 0.5718913]; A01 item 7 is supported by construct_part23.out (114/114), not by the crashed construct.out.
- [x] I-02 adversarial review of F-CUBE proofs and census — trichotomy, tiling law, T5, T6–T8, census all UPHELD (census extended to 3^20: 528 / 504). **OVERTURNED:** T1(b) "carries vanish for n ≥ 3L" holds only for eps = 0 (Y = 2, eps = 1 is a counterexample); the T1(c) parenthetical is false; T1(c)/T1(d) written proofs have a one-line gap (repair: kappa_N = Z_eps / 3^N for N ≥ 3L). The core lists and the uniqueness of the core decomposition are OBSERVED, not proved. Claim 10's "m ≠ 4" parenthetical is wrong (the exception is K = 4, excluded by m ≥ 2) — this slip originated in Command's seat brief.
- [x] A-SOCK higher-order socket coverage (A02/A16) — PARTIAL. Validity range of every order PROVED; each fixed-order killed set has a
      natural density; coverage 0.5926 (order 1) → 0.7792 (all orders, = 1 − density of exponents with no decomposition);
      the required order r(K) is unbounded (PROVED; 59-digit exponent with r = 79). No bounded-order socket proof exists.
      Note: its order-1 figure counts exponents whose 2 lies in the anchor block 4^a; C-AMP's 57.14% counts only the linear zone.
      Census to K = 10^8: no counterexample. Found and Command fixed a precision bug in `scripts/audit_intelligence.py`.
- [x] LEAN-T2 core-Lean formalisation — DONE. `operation-114/wave-2/LEAN-T2/spine.lean`: 52 theorems, full LTE for base 4,
      Theorem I, exact edge for every j, Theorem II, trap door. Recompiled by Command: exit 0, standard axioms only,
      statements cross-checked against the oracle (4,170 + 564 checks, 0 failures).

### Command's own results this session
- [x] `residue_kills.lean` — kernel-verified residue-class kills at depths 5–10 (34 theorems, standard axioms only).
      Report: `reports/COMMAND-RESIDUE-KILLS.md`. It formalises the quiet tree; it does not touch the integer-point problem.

### Division A — nonlinear correction elimination (highest priority)
- [x] A01 all-order correction recurrences *(Wave 1 — PARTIAL, see above)*
- [x] A02 correction from successive cube lifts *(covered by A-SOCK in Wave 2)*
- [ ] A03 higher-order boundary rotations
- [ ] A04 cancellation as a new forcing source
- [ ] A05 consecutive suppressed observations *(A01: runs of 33–41 cancelled hits observed; no bound — EVIDENCE)*
- [ ] A06 nested correction windows
- [ ] A07 signed exponential corrections
- [ ] A08 correction inversion through the Navigation Constant
- [ ] A09 physical carry reconstruction from the exponential series *(A01 items 3–4 give the exact reconstruction to cubic order)*
- [ ] A10 scale-dependent cancellation bounds *(A01 item 9: no bound exists for M ≥ s+1)*
- [ ] A11 core-dependent cancellation bounds
- [ ] A12 simultaneous cancellation across multiple charts
- [ ] A13 nonlinear digit transport under anchor replacement
- [x] A14 cancellation chains and well-founded descent *(A01: the chain never terminates by contradiction — "quietness never gets stuck")*
- [ ] A15 correction-induced cardinal transformations
- [x] A16 exact polynomial machinery for crossing nonlinear zones *(A01: exact to cubic order; A-SOCK extends)*
- [ ] A17 infinite correction histories constrained by the genuine finite roof
- [ ] A18 complete elimination theorem independent of the linear socket

### Division B — exotic ternary-space transformations
- [ ] B01–B16 (run after A01/A14 land; each transformation must state its conservation law)

### Division C — infinite-family amplification
- [ ] C01–C16 (C-AMP: fixed-core amplification first — it is Attack OMEGA)

### Division D — C11b integer-point exclusion
- [ ] D01–D14

### Division E — Worldtrace / MahlerSharp
- [ ] E01–E12

### Division F — unified equations and carry geometry
- [ ] F01–F10 *(F-CUBE: exact carry equations of 4^ε·(4^m)^3 — Wave 1)*

### Division G — cardinal worlds and Navigation
- [ ] G01–G10

### Division H — determinant surplus and integrality
- [ ] H01–H08

### Division I — adversarial destruction (Wave 2)
- [ ] I01 quantifier reversal
- [ ] I02 original vs transformed exponent
- [ ] I03 fixed vs moving core
- [ ] I04 linear vs corrected stream
- [ ] I05 genuine roof vs artificial padding
- [ ] I06 hidden assumptions equivalent to the target
- [ ] I-00 audit of the K/V-wave equivalences *(Wave 1)*

### Division J — synthesis (Wave 3)
- [ ] J01 nonlinear (A,B,F)  - [ ] J02 infinite-family (C,D,E)  - [ ] J03 arithmetic (D,G,H)  - [ ] J04 final closure

### Wave 3 — COMPLETE (4 seats)
- [x] I-03 adversarial review of A-SOCK — structural conclusions UPHELD (orders unbounded; no fixed-order proof). Corrections: the
      constructed 120-digit exponent needs order 81, not 79 (orders 79 and 80 add nothing at s = 1); the shift theorem needs the
      hypothesis 3 ∤ j; two counts in the unboundedness proof are overstated (4096 and 1131, not 6144 and 3000); the density
      brackets omit two tiny truncations; exponents with no decomposition are covered only by the elementary digit d_1 = 2.
- [x] INFINITY — **DEAD as a reduction (PROVED).** Every finite family of constraints derivable from quietness holds on a set
      of exponents of positive density (low: (2/3)^(P−1); top: delta_m > 0; both: the product). The intersection of all of them is
      exactly {0, 1, 4} plus any counterexample, i.e. the target itself. Empirically the two ends are independent on K <= 2*10^6
      (Pearson r = 0.00006).
- [x] D-01 — PARTIAL. M_inf = u*^{-1}E is closed, nowhere dense, of dimension log 2 / log 3; the brief's identity
      M_inf = 3 M_inf ⊔ (u*^{-1} + 3 M_inf) is exact; #{n < 3^t : D(n) >= t} = 2^t; D(n) < infinity for n <= 10^7 (max 45).
      u* is not eventually periodic (period <= 60): EVIDENCE only; whether u* is rational is open.
      The identity exp_3(3u*) = 4 gives only the low-digit transfer (columns 1, 2 of 4^n from the first two digits of n*u*).
      Command's note: D-01's "3-adic blindness" (D2) is a heuristic, not a theorem.
- [x] E-LOCK — **DEAD.** With the corpus's definitions (GSTWorldtraceMahlerRelativePrecision.lean: A(u) = (7u) mod 9),
      v_3(W_s(u)) − s is constant 4 for u = 1 and u = 4 (Command recomputed), so the RelativeLock fails at q = 5 for the
      cores of the genuinely quiet powers 4^1 and 4^4. Quietness does not produce the lock.

### Command's Lean work, second session
- [x] `operation-114/lean-tree/quiet_tree.lean` — 23 theorems, exit 0, standard axioms only: odometer law, branching law,
      and exactly 2^n quiet classes mod 3^n at EVERY depth n. Report: `reports/COMMAND-QUIET-TREE.md`.
- [x] Lean toolchain reinstalled after the sandbox reset; `spine.lean` and `residue_kills.lean` recompiled (exit 0).

### State of the 114-seat charter
Run: 12 seats (A01, C-AMP, F-CUBE, I-00, I-01, I-02, A-SOCK, LEAN-T2, I-03, INFINITY, D-01, E-LOCK) plus Command's
three Lean files. Priority attacks: PI done; OMEGA dead; INFINITY dead as a reduction.
Not run: Divisions B (16), G (10), H (8); remaining seats of A, C, D, E, F, I, J. B and G depend on the repository's
Mathlib-dependent monolith, which cannot be compiled here.

Delivery document: `operation-114/DELIVERY.md` (second edition; verdict: RESEARCH RESULT).

## 6. SESSION 3 (rolling 4-seat program; ledger of every round in ROUNDS.md)

Setup: clone of kyo-oo/erdosternary2 on branch `astra/operation-114-session3`, Lean 4.33.0-rc2 installed locally
(core only); Mathlib builds run on GitHub Actions. Every round is pushed with `scripts/push_session.sh`.

- [x] GitHub CI for the session's Lean files (core only, hygiene checks, negative control) — green on every push.
- [x] Repository "Lean Action CI" (full Mathlib build of the default target) — green on every push.
- [x] Build of EVERY Lean module on GitHub (`operation-114-all-lean.yml`): both extra libraries compile; of the 203
      standalone top-level files 167 compile (none uses `sorry`), 20 have genuine compile errors, 16 are blocked by an
      import — `reports/COMMAND-CI-ALL-LEAN.md`.
- [x] Round 1–3 seats (28 launched in session 3; see ROUNDS.md for the per-seat status): A05, F01, B01, G01, F02, H01, D02, I04, B02, C01,
      F03, C02, E02, I05, I06, A09; running: F04, E03, C03, B03. Reports in `reports/`, round ledger in `ROUNDS.md`.
- [x] New kernel-verified Lean: `separation.lean` (Theorem S), `f03_digits.lean` (digit map of ×4, T8).
- [ ] Remaining charter seats to schedule in order: F05 (T4–T6), D03, G02, B04, E04, J01–J03 (synthesis).
- [ ] Adversarial review of A09, B03 (schedule as I07 after they report).

## 7. WAITING ON THE USER

1. Upload `GSTUSTARTransfer.lean`, `USTAR_TRANSFER.md`, `USTAR-Transfer.zip`, `GST-Direct.zip` (put them in `upload/`).
   Until then Theorems III–IV can only be checked numerically (Theorems I–II are independently formalised in `spine.lean`).
2. Rotate the GitHub token: it was pasted into the chat and is stored only in `/tmp/.gh_token` for this session.
3. Twenty Lean files on the branch do not compile (`reports/COMMAND-CI-ALL-LEAN.md`); say if you want them repaired.
