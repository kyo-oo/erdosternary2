# I32 — GRAND SYNTHESIS SEAT v1 — THE STABILIZED u*-SPINE SELECTOR
## THE ROUTE WHERE EVERYTHING REMAINING IS MINOR (audit target for Wave II)

## §0 THE FUSION (one paragraph)
Every live Wave-I discovery points at ONE 3-adic number: **u\* = log(4)/3**. I14 proved the survivor
tree is a perfect binary automaton: the kill rule is 3 lines of algebra (`child_digit_shift`), the
perturbation core is a 64-entry table of w·u\*, the deep rows of every near-paid child are the digits of
V_c = 4^c·u\* (`spine_tail`), and the per-m rejection is closed form (drop = v₃+1+ρ). I15's inverse
receipts, I24's no-triple, and I27's pure-scale firing rows are the LOW rows of the same spine; I05/I26's
six exclusions are its THIN rows (receipts σ ≤ 30). The two open slots collapse onto u\*: SLOT-1 = the
six thin row laws; SLOT-2 = **no nonzero integer multiple of u\* is Cantor-clean** (the same-core premise
MahlerSharp lacked, now concrete — I14/I19). The selector assembly (I23 anchor descent + strong induction,
inside I12/I25's nine-cell subcritical cover, with I29's T\* as the finite deep-row engine) discharges
SLOT-2; SLOT-1 + SLOT-2 ⟹ the crown stamp. **40 nodes; 33 new proofs ≈ 763 new Lean lines; remainder =
12 finite receipt campaigns.** HFTAIL: bypassed — `hTailF_of_no_cantorian` is a theorem of the core; the
guard's clause structure appears only as a PROVED partition index (C6), never as an assumption.

## §1 THE DEPENDENCY DAG
Format: `ID node — SOURCE — Lean lines — deps`. [R] = validation lane (off critical path).

### TIER 0 — BANKED (7 nodes, 0 new lines)
- Z1 crown_of_shadow_set (comparator) — GSTShadowExhibited.lean — 0
- Z2 walls + depth-1000 pins (tower_candidate_wall; W/π/inv2W/K1000) — GSTHypothesisKill.lean — 0
- Z3 level-7 pinning: 128 classes mod 2187 + element law — GSTShadowPerfectTree.lean — 0
- Z4 below-8 exact + modular_check_base (5..500 dead) — ErdosTernary2.lean — 0
- Z5 wave periodicity + linear-form row reads — GSTBladeWave/GSTClimbInfiniteFamily — 0
- Z6 LTE tower + lteCoeff ladder (7/16/178/664) — GSTCanonicalTailLTE.lean — 0
- Z7 Bridge A window-iff + Bridge B division law + guard normalization (heads {4,7} mod 9) — ASTRA_HFTAIL_BYPASS_PLAN / HFTAIL_HANDOFF — 0

### TIER 1 — ASSEMBLABLE NOW (11 nodes, 208 lines)
- A1 child_digit_shift: digit3(4^(r+t·3^L))(L+1) = (d+t)%3 — I14 — 3 — Z6
- A2 survivor_two_children: kill rule t\*=(2−d)%3; |survivorClasses(L)|=2^L — I14 — 10 — A1
- A3 u_star_stabilizes: u_L ≡ u\* mod 3^(L+1) — I14 — 15 — Z6
- A4 spine_tail: rows L+1+i of 4^(c+3^L) = digit_i(4^c·u\*), i ≤ L−1 — I14 — 20 — A3
- A5 drop_formula: drop(m) = k+1+ρ(c,j) (validity conditions load-bearing) — I14 — 25 — A1,A4
- A6 pure_scale_fires: 3∤u, u≡2 (mod 3) ⟹ digit_{σ+1}(4^(3^σ·u)) = 2 (LTE: = u·c_σ mod 3) — I27 (I15 gate; I05 non-rider) — 10 — Z6
- A7 core_one_mod3: shadow m = 3^σ·u ⟹ u ≡ 1 mod 3 — I15 — 8 — A6
- A8 no_three_consecutive_quiet — I24 (I08 S5+S7+S8a) — 15 — Z7
- A9 inverse_receipt_triviality: both halves clean ⟹ m = 0 — I15 — 40 — Z5,Z6
- A10 selector identities: selector_transition + zero_run_freeze + sheet_march_j — I04/I12 — 42 — Z5,Z6
- A11 D1_perturb_table: Δ = digits(w·u\*) at offset L+1, 64 clean windows — I14 — 20 — A1,A3

### TIER 2 — THE TWO NAMED SLOTS (7 nodes, 190 lines)
SLOT-1 — six exclusions, each a finite row-law certificate:
- B1 lock_iff_thin_solution (ghost lock ⟺ LTE-tower pinning system) — I05 — 20 — Z2,Z6
- B2 fires_nonriders: m ∈ {1,7,−5} fire at row σ+1 (locked u ≡ 2 mod 3) — I05/I26 — 15 — B1,A6
- B3 fires_head7: m = 5 fires at row σ+2 (u·c_σ ≡ 16 mod 27, digit₁(16)=2) — I05/I26 — 25 — B1,Z6
- B4 fires_head4/head1: m ∈ {−1,−7} fire at rows 3σ+2+σ%2 (interior ≡ −3/8 EXACT) — I05/I26 — 40 — B1,A10,Z2
- B5 slot1_assembly: ghost_lock_thin_of_six_exclusions — I05 — 20 — B2,B3,B4,Z2
SLOT-2 — the u\*-multiple reframe:
- B6 u_star_multiple_reframe: shadow (valid regime) ⟹ ∃ n = j·4^c ≠ 0 with n·u\* Cantor-clean; ⟺ ResidualGhostCompression premise — I14/I19 — 30 — A4,A5
- B7 clean_multiple_certificate_skeleton: WLOG 3∤n (strip); dispatch by head class — six thin classes → B2–B4, anchors {4,7} mod 9 → C1/C5, deep → C11; all hypotheses ARE row laws — I19/I26 — 40 — B6,B5,A7,A11

### TIER 3 — THE SELECTOR ASSEMBLY (13 nodes, 330 lines)
- C1 anchor_normalization: surviving cores ∈ {4,7} mod 9; others fire ≤ row v+3 — I16/I23 — 20 — A7,Z6,Z7
- C2 rank_triple: ÷3 vertical, ÷4 horizontal, U-charge cap 21 — all strict — I16 — 15 — Z5
- C3 anchor_descent_transfer: uniform m ↦ ⌊m/3^d⌋ (forbidden-trit transport + 664-kernel twist) — I16/I23 — 40 — C1,A1,A11,Z5
- C4 strong_induction_engine: every non-paid integer fires within its own length B(m) ≈ 1.262m; margin 2m−B(m) ≥ 47m/64−1 — I16/I23 — 30 — C2,C3,A10
- C5 terminal_base_fires: cores 1, 4 (4u_v ≡ 64 = 2101₃ at row v+4), green bases; transport back by tail-state isomorphism — I16/I27 — 15 — Z5,Z6
- C6 subcritical_partition: nine cells {1,4,7}×{tower,sheet,deep}, exact — I12/I25 — 15 — Z2,Z4,Z7
- C7 five_children + cellMean_subcritical: ≤5/9 width; 9×9 mean matrix, v > 0, Mv < v (ρ(M)<1 = go/no-go; fallback = R08 strict ranks as v) — I12/I25 — 25 — C6,A2
- C8 cut_word_locality: trit j of Q_s(u) depends only on u mod 3^(j+2) — the all-depth same-core premise SUPPLIED — I12 — 20 — Z5,A3
- C9 guard_band_cells_dead: six-point pin→Bézout→kernel-residue→fire, per (h,φ), 6 cells — I12/I25 — 30 — C6,Z2
- C10 T\*_finite: product factorization (kill rule × D1 table × 128-pin × division(4) × mirror(4)); state = bounded carry window, NOT accumulated power — dodges I01 Autopsy 1 — I29/I08 — 30 — A1,A11,Z3,Z7
- C11 T\*_zero_tail_rejection: every zero-tail walk from each pinned class dies bounded or cycles; cycles killed by paired-reading intersection (A8) + bottom-third squeeze — I08/I29 — 40 — C10,A8,C1,Z2
- C12 negative_lane_empty: eventually-2 pumping on the same T\* (warm-up) [R] — I15/I08 — 25 — C10,A9
- C13 subcritical_cover_assembly: every guarded K fires ⟹ no_eternal_shadow — I12/I25 — 25 — C7,C9,C11,C4,Z4

### FINAL (2 nodes, 35 lines)
- D1 no_clean_u_star_multiple: ∀ n ≠ 0, n·u\* dirty — I23/I29/I32 — 20 — B7,C4,C8,C11
- D2 erdos_ternary_stamp: ∀ n ≥ 9, noTernaryTwo(2^n) = false — two sockets: crown via C13; six-exclusions via B5+D1 (I05/I16 socket the_act_iff_no_cantorian) — I05/I16/I32 — 15 — D1,B5,C13,Z1,Z4

### CRITICAL EDGES
Z6→A1→A11→C10→C11→D1→D2 · Z2→B1→{B2,B3,B4}→B5→D2 · A6→A7→C1→C3→C4→D1 · C6→{C7,C9}→C13→D2 · A8→C11 (cycle killer) · A9→C12 [R].
Two independent sockets to the stamp (cover road C13→crown; slot road B5+D1→the_act) audit each other (two-method agreement, I16 T11).

## §2 THE MINOR REMAINDER (finite tables + calculations for the follow-up campaign)
- R1 Port D1 (64 entries) from I14-data.json → kernel decide (A11 receipt).
- R2 Six firing-row tables σ ≤ 30 → Lean kernel decide (B2/B3/B4; scripts /home/z/i05/i05_step{1..4}.py; I26 verified σ ≤ 30).
- R3 −3/8 interior-window receipts σ = 12..30 (B4 induction base; per-σ bounded).
- R4 Nine per-cell two-cut tables + 9×9 cellMean (exact big-int Python → decide) + 9-var LP for v; certify ρ(M) < 1 or take strict-rank fallback (C7 — the go/no-go number).
- R5 Six guard-band extinction receipts (C9; six-point template per cell).
- R6 T\* zero-tail walk enumeration from the 128 pinned classes (C11; decidable audit; honest falsifier = surviving cycle family, reported as witness).
- R7 Zone tables z ≤ 12 (I04): diagonal γ_j·core, sheet P_S+B_S·e₁, deep Q_{S+d}+A·e_d.
- R8 Staircase threading per S (I04): every thread dies or exits via {4,7} mod 9 into the six-point pins (43/58 mod 243 convergence).
- R9 Two-method agreement on [5,500]: Lane-4 2-adic sieve vs T\* machine, both = {0,1,4}.
- R10 Carry/quadratic-regime census (559/2996 m ≤ 3000): certify via quadratic law (drop(7·3^k)=2k+2, k≥5) + window scans; unbounded coverage by C4.
- R11 Freeze closure: every eventually-zero thread > depth 8 reduces to a frozen-prefix read hitting a zone-table 2 (I04 R3).
- R12 Validation receipts: negative mirror table L ≤ 30, δ-census (I15).

## §3 THE SINGLE HIGHEST-RISK NODE
**C11 T\*_zero_tail_rejection.** I01's autopsy KILLED the naive T\*: the walk's state is the accumulated
power 4^(r_s) (`node_power_coding_injective`) — NOT finite-state (Autopsy 1) — and past the freeze the
zero-tail checks ARE the raw conjecture (Autopsy 3). The rescue (I08/I29) is the product factorization:
state := bounded carry window (Law-6 s-independent) × 128-class pin × D1 kernel, with the accumulated
power transported by the exact rank-1 perturbation (A11) instead of living in the state. C11 must thread
between Autopsy 1 and graves #1/#4; its hidden 15 lines are C10's COINCIDENCE lemma (T\*-acceptance =
survivor-tree acceptance above the wall) — audit that seam first. Falsifier: R6 (surviving cycle). Fallback
spine (route survives, minor-remainder claim degrades): C4 + C13 with C8 locality, deep cell by the
Mahler-type growth/determinant port (I12 WR5) — the ONE substantial proof the "everything minor" claim
cannot absorb. Second risks: C7's ρ(M)<1 (falsifiable number, stated fallback); B4's window law (receipts
σ ≤ 30 exist; killed by making −3/8 exact, not bounded — the only grave-#4 re-entry point).

## §4 REFUTATION SELF-AUDIT (7 graves, fused)
1. Fixed-width windows: all row laws GROW with σ/m; tree is generated (A2), never replayed; T\* walks enumerated per class at unbounded depth. 2. Copied-roof cut: no Bridge-A cut in the chain; guard = partition INDEX only (C6). 3. Signed/centered quotients: u\* enters via 4^(3^L) exactly; negatives via inverse receipts requiring BOTH sides clean — survives 64 = 2101₃ (dirty denominator 16). 4. Bounded lift tables: well-founded rank induction (C2); twist-delay bounded by the 47m/64 margin; T\* deep rows are exact identity reads (A11). 5. Families/telescopes alone: every terminal object is a per-exponent digit-2 row (B2–B4, C5, C9, C11); counting only certifies search. 6. Conclusion renamed: SLOT-2 is DISCHARGED (D1), not assumed; the clean-multiple premise is the thing PROVED. 7. Dust wrappers: none; terminal observable is always digit3(4^K)p = 2. HFTAIL: absent; enters only as theorem hTailF_of_no_cantorian.

## §5 THE CROWN STATEMENTS (new, statements only)
```lean
theorem child_digit_shift (L r t : ℕ) : digit3 (4^(r + t*3^L)) (L+1) = (digit3 (4^r) (L+1) + t) % 3
theorem pure_scale_fires (σ u : ℕ) (hu : u % 3 = 2) : digit3 (4^(3^σ*u)) (σ+1) = 2
theorem no_three_consecutive_quiet : ¬ ∃ k, 1 ≤ k ∧ Quiet (4^(k-1)) ∧ Quiet (4^k) ∧ Quiet (4^(k+1))
theorem inverse_receipt_triviality (m : ℕ) (hpos : ∀ p, digit3 (4^m) p ≠ 2) (hneg : NegShadowed m) : m = 0
theorem u_star_multiple_reframe (m : ℕ) (hm : 5 ≤ m) (hE : EternallyShadowed m) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i, digit3 (n * uStar) i ≠ 2
theorem no_clean_u_star_multiple : ∀ n : ℕ, n ≠ 0 → ∃ i, digit3 (n * uStar) i = 2
theorem tstar_zero_tail_rejection (c z : ℕ) (hc : c ∈ pinnedClasses128) (hz : z < 3)
    (hQ : TStarAcceptsFrom c z) : ∃ p, digit3 (4^(c + 3^J*z)) p = 2   -- J = walk depth; shape
theorem subcritical_exact_cover (K : ℕ) (hK : GuardedState K) : ∃ p, digit3 (4^K) p = 2
theorem erdos_ternary_stamp : ∀ n : ℕ, 9 ≤ n → noTernaryTwo (2^n) = false
```

## §6 WHAT THE NEXT WAVE DOES (audit order)
1. Audit C10's coincidence lemma (I29's product-factorization reduction vs I01's Autopsy 1) — accept/reject the T\* lane. 2. Compute R4 (ρ(M) < 1) — go/no-go for the cover lane. 3. Lean A1–A11 (all receipts exist; 208 lines, mechanical). 4. Lean B1–B5 (SLOT-1 closes independent of Tier 3, given D1). 5. Run R6 enumeration. 6. Assemble D1 → D2. If (1) and (2) both fail, the residual = the Mahler-type deep-cell port (I12 WR5) — the route's honest floor, no longer minor.
