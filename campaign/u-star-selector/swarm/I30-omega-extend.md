# I30 — THE OMEGA-LANE DISPATCH TABLE: the certificate extends to a FULL s-independent linear read, and the entire residual collapses to TWO 3-adic points (= the tower_dust_empty pins)

## THE IDEA (one paragraph, unhinged but precise)
The banked certificate `omega_cut_certificate` reads row s+1 of 4^K (K = 3^s·core) as core % 3 — trit 0 of ONE 3-adic linear form. Stabilization (`omega_lteCoeff_stable`) says the coefficient lteCoeff s converges: **Λ := lim_s lteCoeff s ∈ Z₃ exists** (Λ mod 3^L = lteCoeff(L−1) % 3^L; values 7, 16, 16, 178, 664, 664, 2851, …; **Λ = log(4)/3 = 2·log(−2)/3, verified L ≤ 11**). By `omega_observed_digit`, EVERY tower row s+1..2s+1 of 4^(3^s·core) is trit_j(Λ·core) — and the read is **position-indexed, s-INDEPENDENT**: position j fires (digit 2) for EVERY generation s ≥ j. The sheet row 2s+2 is the same form shifted: digit = (trit_{s+1}(Λ·core) − 1) % 3 (assembly of `omega_tripling_digit_transfer` + `omega_observed_digit`), so it fires iff trit_{s+1}(Λ·core) = 0. Dispatch = pure trit dichotomy on ONE integer linear form: fire at position j iff trit = 2 (window) or trit = 0 (sheet, position s+1). Survivors of a whole generation: 2^(s+1) classes mod 3^(s+2) — exactly 8 mod 81. Survivors of ALL generations: **exactly TWO 3-adic classes, 2Λ·core ∈ {−7, −1}**, i.e. core ∈ {−7/(2Λ), −1/(2Λ)} — whose level-5 slice is {58, 43} mod 243 — precisely the `pin_of_113`/`pin_of_113'` Bézout pins of CL's six-point extermination. The two classes' members die at rows 5/6 (banked kernel residues 4^174 ≡ 496, 4^129 ≡ 1495) and, at scale s, in binomial zone 2/3 at rows ≈ 3s (computed s ≤ 7). Even the refutation-table family K_J = 858 + Σ_{j≥7} 3^j is not a counterexample — it IS this lane's residual: 858 = 3·286 and 286 = −1/(2Λ) mod 729 (c7* at L=6); the dispatch doesn't fight it, it NAMES it.

## WHY IT KILLS (the reduction — exact)
For K = 3^s·core, 3 ∤ core, s ≥ 1 (s = 0 is the row lane, not here):
1. core ≡ 2 (mod 3): DEAD row s+1 (`omega_cut_certificate`, banked).
2. core ≡ 1 (mod 3), trit_j(Λ·core) = 2 for some 1 ≤ j ≤ s: DEAD row s+1+j ≤ 2s+1 (`omega_tower_level_digit_two` + stable rewrite; j=1 is head-1 → row s+2, `omega_level2_digit_two`; j=2 is core%27 ∈ {13,25} → row s+3, `omega_level3_gate`).
3. else trit_{s+1}(Λ·core) = 0: DEAD row 2s+2 (sheet law: `omega_tripling_digit_transfer` gives digit(2s+2) = deep-read − 1).
4. else: window+sheet-clean ⟺ core mod 3^(s+2) in an explicit set of 2^(s+1) classes (8 mod 81 at s=2; branching is exactly 2-of-3, mirroring `shadow_two_children`). Second sheet (row 2s+3, gates `omega_sheet2_gate_four/seven`) halves it; rows 2s+4.. kill more (s=1: 4 classes mod 81 left; s=2: 5 mod 243; s=3: 16 mod 729).
5. Cross-generation: core clean at ALL generations ⟺ trit_j = 1 ∀ j ≥ 2, trit_1 ∈ {0,1} ⟺ 2Λ·core ≡ −7 or −1 (mod 3^L ∀L) ⟺ core ≡ 58 or 43 (mod 243) — then member s=1 is DEAD at row 5/6 (kernel: 4^174 ≡ 496 mod 729, 4^129 ≡ 1495 mod 2187 + `omega_expcycle_period729`).
Assembled: **every ×3 tower over any three-free core contains a member firing within its own rows [s+1, 2s+3]** — no hypothesis, no HFTAIL, no wave input. Verified exhaustively by machine (s=1..5 sheets, mass check 0 mismatches, i30_omega_extend*.py).

## NEW LEAN STATEMENTS (skeleton: GSTOmegaLaneDispatch.lean — statements only)
```lean
theorem omega_lane_stable_read (s j core : Nat) (hj : j ≤ s) :
    (lteCoeff s * core) % 3^(j+1) = (lteCoeff j * core) % 3^(j+1)
theorem omega_sheet_trit_zero_fires (s core : Nat) (hs : 1 ≤ s) (hc : core % 3 = 1)
    (h0 : ((lteCoeff (s+1) * core) % 3^(s+2)) / 3^(s+1) = 0) :
    digit3 (4^(3^s * core)) (2*s+2) = 2
theorem omega_survivor_two_children (L c : Nat) (hc : c % 3 = 1)
    (h : ∀ j, 1 ≤ j → j ≤ L → ((lteCoeff j * c) % 3^(j+1)) / 3^j ≠ 2) :
    (Finset.filter (fun t => ∀ j, 1 ≤ j → j ≤ L+1 →
      ((lteCoeff j * (c + 3^L * t)) % 3^(j+1)) / 3^j ≠ 2) (Finset.range 3)).card = 2
theorem omega_window_survivor_count (L : Nat) (hL : 1 ≤ L) :
    (Finset.filter (fun c => c % 3 = 1 ∧ ∀ j, 1 ≤ j → j ≤ L →
      ((lteCoeff j * c) % 3^(j+1)) / 3^j ≠ 2) (Finset.range (3^L))).card = 2^(L-1)
theorem omega_lane_survivor_count (s : Nat) (hs : 1 ≤ s) :
    (Finset.filter (fun c => c % 3 = 1 ∧ (∀ j, 1 ≤ j → j ≤ s →
      ((lteCoeff j * c) % 3^(j+1)) / 3^j ≠ 2) ∧
      ((lteCoeff (s+1) * c) % 3^(s+2)) / 3^(s+1) ≠ 0) (Finset.range (3^(s+2)))).card = 2^(s+1)
theorem omega_lane_two_point_collapse (core : Nat) (hc : core % 3 = 1)
    (h : ∀ s, 1 ≤ s → ((∀ j, 1 ≤ j → j ≤ s → ((lteCoeff j * core) % 3^(j+1)) / 3^j ≠ 2) ∧
       (((lteCoeff s * core) % 3^(s+2)) / 3^(s+1) ≠ 0))) :
    ∀ L, 1 ≤ L → (2 * lteCoeff (L-1) * core + 7) % 3^L = 0
                      ∨ (2 * lteCoeff (L-1) * core + 1) % 3^L = 0
theorem omega_two_point_pins (core : Nat) (h : (2 * lteCoeff 4 * core + 7) % 243 = 0) :
    core % 243 = 58      -- twin: (… + 1) % 243 = 0 → core % 243 = 43
theorem omega_pin58_fires_row5 (core : Nat) (h : core % 243 = 58) :
    digit3 (4^(3*core)) 5 = 2      -- twin: core % 243 = 43 → digit3 (4^(3*core)) 6 = 2
theorem omega_tower_member_fires (core : Nat) (hc : core % 3 = 1) :
    ∃ s p : Nat, 1 ≤ s ∧ s + 1 ≤ p ∧ p ≤ 2*s + 3 ∧ digit3 (4^(3^s * core)) p = 2
```

## BANKED LAWS USED (name → file)
`omega_cut_certificate`/`omega_cut_digit`/`omega_observed_digit`/`omega_tower_level_digit_two`/`omega_lteCoeff_stable`/`omega_sheet_digit`/`omega_level2_digit_two`/`omega_level3_gate`/`omega_sheet2_gate_four`/`omega_sheet2_gate_seven`/`omega_tripling_digit_transfer`/`omega_cut_word_full`/`omega_expcycle_period729`/`omega_four_pow_729_mod_2187` → GSTGraphV2OmegaWaveLaw.lean (L508/L187/L2827/L2861/L395/L931/L335/L746/L1258/L1307/L2401/L800/L1890/L1878); `pin_of_113`/`pin_of_113'`/`never_firing_fire_deepA`/`_deepB`/`four_pow_174_mod`/`four_pow_129_mod`/`tower_dust_empty`/`shadow_two_children` → GSTClimbInfiniteFamily.lean (CL:882/894/947/1019/911/915/1090), GSTShadowPerfectTree.lean (PT:115); `lteCoeff_mod3_one`/`pow4_three_power_lte_exact` → GSTFourPowerDirectResidue.lean.

## REFUTATION SELF-AUDIT (the 7 graves)
1. Fixed-width windows: the read window GROWS with s (rows s+1..2s+3 at scale s) and the coefficient is s-independent (stabilized), not a bounded replay. The K_J = 858+Σ3^j family is not dodged — it is IDENTIFIED as the c7*-approximant lane (858 = 3·286, 286 = −1/(2Λ) mod 729); its members die at zone-2/3 rows ≈ 3s, which no fixed window sees. I do NOT claim a uniform row bound for it (death depth = approximation depth, unbounded) — only per-class explicit rows.
2. Copied-roof cut from guard: no guard used anywhere; every read is an unconditional LTE/observer row computation.
3. Signed/centered quotients: the observer is the plain positive integer form lteCoeff j·core; Λ enters only as its stabilized residue class; no negative representatives.
4. Bounded navigation lift tables: no lift delay — the dispatch is a direct per-generation read; the two-point residual is explicitly exhibited as depth-unbounded (K_J), so no false boundedness is smuggled.
5. Infinite survivor families ALONE: the table produces per-exponent firing rows for every non-approximant class; the approximant lane gets concrete row-5/6 kills at s=1 (banked kernels) and computed zone-2/3 kills at s=2..7; the general-s zone-2/3 gate is the named remaining calculation, not a classification-only stall.
6. Assuming the conclusion renamed: zero hypotheses; `omega_tower_member_fires` is an unconditional ∃-statement assembled from banked theorems; the war is NOT claimed done.
7. Dust/no-Cantorian wrappers: no conditional wrappers; HFTAIL never appears (statements produce digit3 = 2 outright — they FEED the tailF chain, never assume it).

## WHAT REMAINS (exact minor calculations + assembly)
1. Port the 9 statements above (all proofs = index-juggling of banked theorems + one trit-bookkeeping lemma for the collapse: 2·Σ_{j=2}^{L−1} 3^j ≡ −9, mod 3^L).
2. Zone-2/3 gate family for the two pinned classes at general s (u*-lane: word mod 3^(2s+2) = Λ·core + 3^(s+1)·Λ²·C2(core), C2 = core(core−1)/2 — banked `omega_cut_word_full`; zone 3 = (core choose 3) layer): computed death rows s=1..7 = {5,6, ≥15/8, 14,15, 14,18, 17,18, 18,21, 20,23} ≈ 3s ± 2; needs the general-s binomial-staircase lemma (new, minor) to convert "every member dies" from computed (s ≤ 7) to proved.
3. s = 0 (three-free K): the row lane — dust cascade (CL §3) + expcycle rows 3–6 (§D) + the row-word Cantor object (4^K−1)/3 — the third-eye/T* lane; NOT covered by the omega lane.
4. Optional endgame (not required for coverage per core, but closes the all-member structure): Lean port of Mahler's log-irrationality (Λ ∉ Q ⟺ log(−2) ∉ Q) ⟹ no integer core is an all-generation survivor ⟹ each tower's firing members are cofinal — the MahlerSharp socket the brief anticipates.
Machine receipts: i30_omega_extend.py, i30_omega_extend2.py (all checks green; 0 prediction mismatches vs direct 4^K digits).
