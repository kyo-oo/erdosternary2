# F11 — MINOR-REMAINDER — THE EXACT MANIFEST OF EVERY REMAINING FINITE TABLE, CALCULATION, AND ASSEMBLY STEP
Operation 128, Wave F FORGER. Sources: A24-synthesis-v2 (DAG + campaign list), A23, A25, A21, A19,
A06, A07 (wave A/E/F seats), I02 + i31_lift_engine (the 30-entry table), A28/A30 (verification
passes), BRIEF (contract). This file supersedes nothing — it is the work order for everything the
boss called "minor": after these items, the campaign is ONE socket (C11b) + assembly.

## §0 CONTRACT (conventions for every item below)
- **Receipt protocol (universal, two-method):** every number lands as exact big-int Python
  (native ints, fixed seed, runtime logged, script in swarm/) computed TWO independent ways that
  must agree bit-for-bit before the entry is banked. Canonical pairs used below: (i) cube-law
  tower c_{s+1}=c_s+3^{s+1}c_s²+3^{2s+1}c_s³ vs direct (4^(3^s)−1)/3^{s+1} (A06 Engine A);
  (ii) u_L-quotient [(4^(3^L)−1)/3^{L+1)] vs λ-series (A21/A25); (iii) Engine A (u-power tower)
  vs Engine B (3-adic exp series, no u) on the six exclusions (A06); (iv) Λ from log(1+3)/3 series
  vs lteCoeff stable values, ground truth = direct digits of 4^K (A07); (v) direct exact 4^m
  digit read vs modular pow via kernel transport pow4_mod_window_class (A23); (vi) walk
  enumeration vs kernel-decidable T* step law Z8 + paired reading A8 (R6); (vii) i31 lift-engine
  replay vs Law-6-pinned constants (T7).
- **Line accounting:** "Lean lines" = NEW proof lines. Assembly DAG total = 748 (A24, 36 nodes).
  Table/campaign ports NOT inside the 748 are counted separately (§4) — no double counting:
  merges are T3≡R2+R3, T4≡R8, T6-carried-by-A5+R10.
- **Environment law:** assembly imports the origin/main lineage — GSTHypothesisKill.lean
  (pins W1000/inv2W1000/K1000/π_a, ghost_lock_thin) is NOT in checked-out HEAD 5dba1ba (A06 §4).

## §1 THE FINITE TABLES (T1–T8)

### T1 — The 2059-class kernel table (A23 §5; rows 1..7) — COMPUTED
- **Computation:** INPUT every level-7 class r ∈ [0,2187); read rows 0..7 of 4^r (kernel mod 3^8
  suffices: v₃(4^2187−1)=8 ⟹ class determines rows 0..7; exact big-int 4^r also fits, r<2187).
  OUTPUT first-fire row per class. RESULT: 2059 killed — histogram row p = 2^(p−1)·3^(7−p), p=1..7:
  729, 486, 324, 216, 144, 96, 64 (row 6 contains class 858 = the K_J family); 128 kernel-clean
  = the banked survivorTable7, entry-for-entry identical. SIZE BOUND: 2187 classes × 8 digit
  reads (modular 3^8) — one page of compute.
- **Consumer (banked):** pow4_mod_window_class (GSTShadowGap:105) + digit3_mod_window (:80),
  four_pow_129_mod (GSTClimbInfiniteFamily:915), survivorTable7 + survivor_table7_receipt +
  survivor7_count_receipt + killed7_count_receipt (GSTShadowPerfectTree:334/353/359/365),
  shadow_perfect_binary_tree (:208); statements A23RefutationFamilyDead.lean (16 theorems,
  sorry'd): class_kernel_dispatch, class_kernel_depth_profile, class_kernel_row_determined.
- **Receipt:** a23_kj_class.py — exact big-int digit read × kernel transport (two-method),
  0 mismatches; computed survivor set == banked table EXACTLY; family cross-check J=7..14
  exact big-int 4^K_J (first fire = 6, all J) × J=7..40 modular (rows 0..12).
- **Lean:** ~100 lines (A23RefutationFamilyDead proofs: telescope 8 + class_fixed 4 + core
  pin 6 + kernel-fires 8 + row-exact 8 + total-kill 5 + kernel-uniform 5 + row-determined 10
  + depth-profile decide 15 + dispatch 10 + residual-no-kill 8 + doomed-lift 8 + deep-lift
  dispatch 11 — sums to 100).

### T2 — The 128-class member fire-row histogram (A23 §6; rows 8..21) — COMPUTED
- **Computation:** INPUT the 128 residual classes (verbatim, r(t*) = class, doomed level-8 lift
  t*): 0(2) 1(2) 4(2) 12(1) 13(1) 36(2) 40(1) 63(1) 82(0) 93(1) 94(1) 109(1) 120(1) 121(1)
  166(2) 189(0) 193(1) 237(1) 244(1) 247(0) 280(2) 283(2) 318(0) 324(0) 325(2) 364(2) 387(1)
  432(1) 436(2) 441(0) 496(2) 514(1) 522(1) 523(1) 567(1) 580(0) 594(0) 595(2) 615(2) 630(2)
  687(2) 696(1) 729(0) 730(2) 733(2) 739(1) 741(2) 757(0) 792(2) 822(2) 823(1) 837(1) 838(1)
  849(2) 850(1) 922(1) 927(2) 928(2) 939(1) 966(2) 972(1) 973(1) 976(0) 1003(2) 1009(2)
  1035(0) 1047(1) 1065(2) 1092(2) 1093(2) 1101(2) 1144(2) 1161(2) 1165(2) 1171(1) 1173(2)
  1225(2) 1227(2) 1228(2) 1243(1) 1246(0) 1251(2) 1252(1) 1290(1) 1296(2) 1359(0) 1381(0)
  1387(1) 1452(2) 1468(1) 1471(0) 1486(0) 1494(0) 1498(0) 1540(2) 1566(2) 1624(1) 1647(1)
  1656(0) 1657(2) 1668(2) 1701(2) 1732(2) 1741(1) 1764(1) 1782(1) 1783(1) 1794(0) 1821(0)
  1830(0) 1845(2) 1873(2) 1899(1) 1900(1) 1902(0) 1956(0) 1957(2) 1975(0) 2019(2) 2038(2)
  2052(1) 2053(1) 2073(0) 2110(0) 2116(1) 2145(0) 2154(2) 2181(0). For each class take its
  smallest member m ≥ 5 (m = r if r ≥ 5, else r + 2187·t). OUTPUT exact first-fire row of 4^m.
  RESULT histogram rows 8..21 = {8:30, 9:33, 10:26, 11:14, 12:12, 13:6, 14:2, 15:3, 16:1, 21:1}
  (Σ=128) — member-specific, NOT class-determined. SIZE BOUND: 128 exact big-int 4^m
  (m ≤ ~4374, 4^m ≤ 10^2631) or modular to depth 22.
- **Consumer:** calibration lane of the deeper selector: R4′ (×3-ray march), C7b, the third-eye
  T* lane; residual_doomed_lift (exactly 1 of 3 level-8 lifts dies at row 8 — verified
  128→256→512 at levels 7→8→9).
- **Receipt:** exact big-int first-dirty-row × modular pow mod 3^22 (two-method), 128/128.
- **Lean:** ~15 lines (histogram receipt; DATA = calibration only, never coverage — grave #5:
  classification ≠ per-exponent exits).

### T3 — The six-exclusion firing-row tables (A06 σ≤200 done — the Lean port)
- **Computation:** INPUT m ∈ {+1,+7,−5,+5,−1,−7} (heads a=5,8,2,7,4,1), σ = 0..200, u = ρ_σ(m)
  (Hensel lift of 3m/(2·log4)). OUTPUT first-2 rows of 4^(3^σ·u), depth 3σ+9 ≤ 609:
  m=+1/+7/−5 → row σ+1 (201/201 each); m=+5 → head7Row = 7 if σ=0 else σ+2 (exception {0↦7});
  m=−1 → 3σ+2+σ%2 (201/201); m=−7 → head1Row = {0↦4, 1↦5, 2↦10} else 3σ+2+σ%2
  (exception map EXACT, 201/201). Window law (σ ≤ 60, symbolic, dual engine, 0 fails):
  window_σ(m) = (m²−4)/8 mod 3^σ — σ-independent (m=−1 instance IS −3/8; I05's "−3/8 for both"
  FALSE for m=−7 — A06 correction). LTE one-liner digit_{σ+1} = u·c_σ mod 3 (186/186, σ≤30);
  u·c_σ ≡ m/2 mod 27 (σ≥2): 14,17,11,16,13,10 for the six m. SIZE BOUND: 6×201 = 1206 streams
  × ≤609 rows. Depth-1000 pins recompute six/six (W1000, inv2W1000, K1000 = 9·inv2W1000,
  π_a = ρ_1000(2a−9) decimal-literal equal, heads u mod 9: −7↦4, −1↦7, +1↦2, +7↦5, −5↦8, +5↦1).
- **Consumer:** B1 lock_iff_thin_solution (20), B2 fires_nonriders (15), B3 fires_head7 (25),
  B4 fires_head4/head1 + rider_window (40), B5 slot1_assembly (20) — SLOT-1; skeleton =
  GSTMahlerSixExclusions.lean (207 lines, I26-hardened: ThinSolution, head4Row, reflection law
  2·c(2σ)+c(σ+1) ≡ 3·c(σ) mod 3^{2σ+1}, unified window 8·win ≡ m²−4, m=−7 receipts
  4^u≡418 mod 3^6 / 4^(3u)≡1954 mod 3^7 / 4^(9u)≡118369 mod 3^12).
- **Receipt:** Engine A (cube-law tower) × Engine B (3-adic exp series) — 6×201 pairs,
  0 engine mismatches (pitfall fixed: v₃(term_j)=j(σ+1)−v₃(j!) non-monotone — full safe range
  j ≤ 2R/(2σ+1)+6 scanned). Scripts a06_six.py, a06_window_pins.py. Status COMPUTED.
- **Lean:** port = B1–B5 = 120 lines (inside the 748; see §3).

### T4 — The parity staircase table (A07; s≤10 exhaustive, law through s=17) — COMPUTED
- **Computation:** INPUT the two pinned classes c4* ≡ 58, c7* ≡ 43 (mod 243), generations
  s = 1..17, core precision L = 4s+12 (robustness re-checked at 4s+20 — identical). OUTPUT class
  death rows of 4^(3^s·core): s=1 → 5/6 exact (rows 2..5 of the c7* member = 1,1,0,0);
  s ≥ 3 EXACT LAW f(s) = 3s+2+(s mod 2) both classes — even s dies on the LAST zone-2 row
  (3s+2), odd s on the FIRST zone-3 row (3s+3); table s=1..17: c4* 5,10,12,14,18,20,24,26,30,
  32,36,38,42,44,48,50,54; c7* 6,8,12,14,…,50,54. Trit dichotomy 0/265,716 mismatches
  (s=1..10, exhaustive cores mod 3^{s+2}); survivor counts 2^(s+1) exact (4..2048); I30's
  s≥3 table was an L=s+5 under-precision artifact — corrected. SIZE BOUND: 2 classes × 17
  generations × modular pow mod 3^80.
- **Consumer:** Z9 (banked two-class collapse), R8 (omega_lane_dispatch_exact upgraded from
  ∃p ≤ 2s+3 to the row formula), C7b (zone-2/3 boundary = the target of the one-line
  binomial-carry argument), C9 (pins 58/43 = Bézout 113·58+7≡0, 113·43+1≡0 mod 243;
  kernels 4^174≡496 mod 729, 4^129≡1495 mod 2187).
- **Receipt:** Λ two independent derivations (log(1+3)/3 series × lteCoeff stable values, agree
  to L=15; stable to L=25), ground truth = direct digits of 4^K; sheet-assembly identity
  lteCoeff s ≡ Λ − 3^{s+1} (mod 3^{s+2}), s=1..12. Scripts a07_audit{,2,3}.py. Status COMPUTED.
- **Lean:** port = R8, ~15 lines (extra; see §2).

### T5 — The spine-window constants (A25) — COMPUTED
- **Computation:** INPUT (c,k,j): c ∈ {0,1,4}, k = 8..25, j ≤ 10^6 (500 random triples, seed
  2525 + 200 break-formula stress triples with v₃(j) = 1..8); u* built to L = 100 as
  u_L = (4^(3^L)−1)/3^{L+1}. OUTPUT: (i) FULL spine row law — rows k+1..2k+1 of 4^(c+3^k·j) =
  digits 0..k of j·V_c (V_c = 4^c·u*) carry-free, 500/500 (claimed window [k+1,2k−5] is the
  conservative level-form bound); (ii) break row s* = 2k+2+2·v₃(j) exact (500/500 + 200/200);
  boundary row 2k+2 = digit_{k+1}(jV_c) + digit_0(4^c·j²·u*²/2) mod 3 with correction
  2·(4^c mod 3) ≢ 0, 3∤j — 500/500; (iii) level window last-good L = 2k−5, feed last-good
  L = 2k−6 (345/345); (iv) drop law ρ(c,j) ≤ k ⇒ drop = k+1+ρ — 498/498 (2/500 deep-zone).
  Witness m = 822643·3^40: ρ=29, drop=70=41+29, window L=75=2k−5, feed 74, break 82=2k+2 —
  R7 digit-for-digit. Deep residents 7·3^k drops k=8..13: 18,20,22,27,27,31 (no closed form).
- **Consumer:** SW spine_window_rejection (15), A5 drop_formula (25), A3 u_star_stabilizes
  (digits 121022010212; freeze L ≥ 5 — Z8: ord₇₂₉(4)=3⁵, binomial cross-terms ≥ 3^{L+7} ⟺ L≥5),
  B6′ u_star_prefix_reframe, C10′, R10 band law.
- **Receipt:** u* two-method (u_L-quotient × λ-series; matches I14-data.json digits60;
  u_80 ≡ u_100 mod 3^81, Law-6 stabilization re-checked) + exact big-int digit reads.
  Script a25_audit.py. Status COMPUTED.
- **Lean:** carried by SW(15) + A3(15) + A5(25) — inside the 748; no extra.

### T6 — The drop-law deep-zone correction (A21) — COMPUTED
- **Computation:** INPUT m = 5..50000 (49,996 m; all I14 receipts re-cross-checked first),
  u* to 3^80 two-method. OUTPUT: (i) Law 2 drop(m) = v₃(m−c) + 1 + ρ(c,j) EXACT on
  40667/40667 valid-c m (k ≥ deg(c), ρ(c,j) ≤ k load-bearing; 0 mismatches; multi-valid m = 0);
  (ii) carry/quadratic regime census 9329 = 18.66% (same density as I14's 559/2996);
  (iii) sup drop 27 at m = 12729 = 3·4243 and 46623 = 3·15541 (both second-order deep-clean
  anomalies, same species as I14's m=567; drop ≫ k+1+ρ); (iv) sup arising ρ = 27 at (c=0, j=5215);
  per-c records ρ(0,822643)=29, ρ(1,682309)=33, ρ(4,301630)=30; (v) quadratic family
  drop(7·3^k) = 2k+2 holds k = 0,1,3,5..10, REFUTED at k=11,12 (drop 27,27 ≠ 24,26 — the
  C(j,2)·3^{2k+2} row is clean, first 2 at row 27 both). SIZE BOUND: exact big-int 4^m,
  m ≤ 50000 (4^50000 ≈ 10^30103 — routine).
- **Consumer:** A5 drop_formula (25, in DAG), R10 band law (QUAD ⟺ digit_{k+1}(jV_c) = 0 ∧
  k < ρ(jV_c)), B6′/C11b deep-zone classification (the 9329 regime m obey no first-order
  formula — that IS the socket's territory).
- **Receipt:** two-method u* mod 3^80 (u_L-quotient × λ-series; digits[0:24] = I14 string);
  exact big-int top-10 drops + 7·3^11 + 7·3^12 re-checked (two-method). Scripts a21_verify.py,
  a21_forensics.py. Status COMPUTED.
- **Lean:** A5 carried (in 748); band-law port = R10, ~15 lines (extra; see §2).

### T7 — The seam lift tables (I02; verification seats A12/A27; i31 cross-check) — TABLE COMPUTED; 30 graphs REMAIN
- **Computation:** INPUT sheet classes σ ∈ {1,2,3,stable s≥4} with Law-6-pinned constants
  c₁ = 7, c₂ = 9709, c₃ = (4^27−1)/81, stable c ≡ 178 (mod 243) (c₆ ≡ c₇ ≡ 664 mod 3^7);
  grid (k, r = m%3). OUTPUT the 30-entry residual boundary table (off = ⌊4(c_σ%3^k)/3^k⌋,
  M = margin 4(c_σ%3^k) < 3^k, i.e. prefix-slice iso transports ALL rows):
  σ=1 (6): (1,1)off1 (2,1)off3 (3,1)off1 (k≥4,1)off0 M; (1,2)off1 (3,2)off1 ·
  σ=2 (7): r=1: k∈{1,3,4} off {1,2,3}; r=2: k∈{1,2,3,4} off {1,3,2,3} ·
  σ=3 (10): r=1: k∈{1,3,5,6,7} off {1,2,1,0M,0M}; r=2: k∈{1,3,4,5,7} off {1,2,0M,1,0M} ·
  σ=stable (7): r=1: k∈{1,3,4} off {1,2,0M}; r=2: k∈{1,2,3,4} off {1,3,2,0M}.
  Total 6+7+10+7 = 30 — the exact cut/margin-complement of GSTOriginClosed. REMAINING FINITE
  OBJECT: the 30 per-entry Ω-descent graphs (states ≤ 12·12·3^W, W ≤ 8, depth ≤ 40) + 30
  pumping checks (no all-bad cycle reachable from any ≡ r window class). Calibration:
  i31 engine — global max parent row 58 (n=3582, s=1), all fires ≤ 58 rows for m ≤ 1200;
  refutation-#4 counterfamily {858,1101,3288,7662,33906} routes through entry (1,2,1) with
  delays 10/2/−4/2/2; margin table verified at k = 1..8 (σ=1 k≥4 all off0M, c%3^k = 7).
- **Consumer:** gst_residual_case_dispatch (30 omega-branches), gst_parent_blockword_stream
  (ET2:5628 + StateIso:22/31/58), gst_blockword_additive_window (ET2:371 + :461), per-entry
  gst_residual_entry_lift, MASTER residual_lift_of_finite_table → navigation_witness_all_of_
  finite_table (consumes the banked socket gst_navigation_witness_all_of_residual ET2:6013);
  skeleton GSTResidualFiniteTable.lean (statements only). Banked edges: gst_omega_descent_succ
  (ET2:7076, n→n/3 strict), gst_omega_paradoxEnergy_succ (ET2:7094), bad-pair duality
  gstNavigationWitness_iff_not_badTrace (ET2:5127).
- **Receipt:** exact big-int c_s mod 3^k + off-words × i31_lift_engine replay (F-block:
  30/30 in-table, "residual entry classes OUTSIDE the 30-entry table: NONE"); delays via
  per-entry scans m ≤ 1200 (max 58); constants two-method (Law-6 pins lteCoeff_step_mod +
  c_mod81/243_stable vs direct tower).
- **Lean:** ~150 lines — blockword_stream 25, additive_window 10, case_dispatch 30, graphs 30,
  pumping checks 40, master assembly 15. (NOT inside the 748 — parallel navigation lane.)
- **Risk flag:** one entry admitting an all-bad infinite orbit localizes the whole conjecture
  to ONE (σ,k,r) cell (empirically none in 58-row scans; K_J orbits are long but exit).

### T8 — The champion tables for the u*-socket (A19; w ≤ 61) — COMPUTED
- **Computation:** INPUT u* = log4/3 (Hensel/Newton ladder to 64 digits, 60 ternary digits in
  the log; u* ≡ 1 mod 3, 7 mod 9, 16 mod 27; u*⁻¹ ≡ 1, 4, 22; exp(3u*) = 4 mod 3^40; no p/q of
  height ≤ 3^20 for u* or u*⁻¹); M_d = u*⁻¹·Cantor_d mod 3^d, d ≤ 20. OUTPUT: (i) |M_d| = 2^d
  exact, IFS M_{d+1} = φ₀(M_d) ⊔ φ₁(M_d), φ₀=3x, φ₁=3x+u*⁻¹ (disjoint, d ≤ 20);
  (ii) tree search B=10^8/10^10/10^11: extinction at levels 49/59/62; deepest j* = 94385925
  (48), 4545937830 (58), 68728276381 (61); M_∞ ∩ Z ∩ [0,10^11] = {0}; negatives ≤ 10^4 die by
  24; (iii) CHAMPION TABLE m_w = min(M_w∖{0}), w = 1..61: 1, 3, 4, 7 (w=4..14), 21, 63, 189,
  567, 679, 2037, 4111, 5215 (23..27), 15645, 46935, 140805, 422415, 1267245, 2729236,
  3495775 (34..45), 10487325, 31461975, 94385925, 283157775, 849473325, 1515312610 (51..57),
  4545937830, 13637813490, 40913440470, 68728276381 — m_w ≈ c·(3/2)^w; ÷3 chains
  D(3j) = D(j)+1 (7→21→63→189→567 D=18 → … → 68728276381 D=61); (iv) decimation law
  digit_w(u*·j) ≡ q_w + γ_w(a_w) mod 3, survive ⟺ digit_w(j) + digit_w(u*·(j mod 3^w)) ≢ 2;
  γ_w uniform thirds (w=20: 349404/349744/349428), does NOT factor through M_w → M_{w−s}
  (w = 6..18) — UNBOUNDED memory ⟹ raw j-socket NOT finitely tableable; (v) m-strata
  SURV_L census 2^L exact (L ≤ 8; 128 at L = 7 — the brief's table); head contact
  digit₁(4^m) = digit₀(m·u*). SIZE BOUND: modular 3^d, d ≤ 20 census (2^20 = 1,048,576
  elements); tree searches to 10^11 (pruned IFS-DFS).
- **Consumer:** C11b (the socket's counter-example generator — champion chains; ρ records
  29 @ 822643, 32 @ 1,356,052, growth ~ log_{3/2} n ⟹ NOT finitely tableable), A3 (u* digits
  121022010212), Z7 (guard normalization: u* ≡ 7 mod 9 head-legal), B6′/B7 (prefix reframe's
  exp-image side), R4′/C13′ (demoted road's deep cell ≡ C11b — A01 Q4).
- **Receipt:** two-method u* (log series × (4^(3^L)−1)/3^{L+1} quotient; 3u* = 2·log(−2)
  mod 3^60 — MahlerSharp-shaped), exact big-int modular M_d, negative control; script
  a19_compute.py → a19_run_log.txt. Status COMPUTED to w = 61 (extension = pure compute, off
  the critical path).
- **Lean:** ~30 lines (bank the finite verifications: IFS identity, census 2^L, death law,
  extinction to w = 1000 — into the A19ShiftedCantorDecimation.lean skeleton).
- **Honest flag:** the j-side gap law (m_w → ∞) ⟺ the socket — EQUIVALENT, not minor; the
  champion table is calibration, never coverage.

## §2 THE 12 RECEIPT CAMPAIGNS OF A24 §4 (status + port)
- **R1 — D1-kernel port:** 32 entries at frozen width 6 (v1's "64" = the width-7 count — A01
  R2). Consumer: A11 D1_kernel (20, in 748). Protocol: 262,143-node enumeration, 0 anomalies
  (A02 R1). COMPUTED; port carried by A11.
- **R2 — six firing-row tables → kernel decide:** = T3. σ ≤ 200 DONE (A06 dual engine).
  Consumer: B1–B5 (120, in 748). COMPUTED; port = B1–B5.
- **R3 — window receipts:** = T3 window half: (m²−4)/8, σ ≤ 60, 0 fails (replaces I05's
  −3/8-for-both). Consumer: rider_window inside B4 (40, in 748). COMPUTED.
- **R4′ — ×3-ray march-tree enumeration per (s,head):** THE NEW COMPUTATION SEAT (A10 repair
  4). Input (s,head) grid; sheet trit +1 per ray step, three steps force a 2 — the march breaks
  the perfect-binary degeneracy. Output: surviving ray-path census = the demoted road's
  go/no-go (surviving paths revert its deep cell to C11b). Bound: finite tree per (s,head);
  protocol: exact big-int digit read × omega-lane dispatch read (two-method). NOT YET RUN —
  the only genuinely unexecuted campaign. Consumer: C7b omega_tripling_digit_transfer (30, in
  748). Lean: carried by C7b; campaign-conditional (A24 §3).
- **R5 — guard-band extinction receipts:** six-point pin → Bézout → kernel-residue → fire;
  pins 58/43 = the two surviving classes (A07 #4/#5; kernels 4^174 ≡ 496 mod 729 row 5 = 2,
  4^129 ≡ 1495 mod 2187 row 6 = 2). Consumer: C9 (30, in 748). BANKED; assembly carried by C9.
- **R6 — T* zero-tail walk classification (rescoped):** input the 128 pinned walks (class
  reps mod 2187) at depth ≤ 1005; output = CLASSIFICATION, never "all dead" (A01 repair 5):
  the DRAIN (input 0, feed 0; 359/4096 depth-12 survivor states; walk r=227280 alive 30
  steps) + unrealizable periodic families; free-feed over-accepts (P=364 fixed point — A02 R8).
  Consumer: C11a periodic_cycle_exclusion (15, in 748) + C10″ (kernel guard, R4 witness
  4483/325972). Protocol: walk enumeration × kernel-decidable step law (Z8) + paired reading
  (A8). Classification banked (A02 §4); port carried by C11a.
- **R7 — zone tables z ≤ 12:** omega-lane zone algebra per generation (zone-2/zone-3 boundary
  rows; data through s = 17 in A07 #2). Consumer: C7b + R8's gate lemma (the one-line
  binomial-carry argument). Protocol: exact modular, Λ two-method. DATA COMPUTED; Lean data
  lemma ~10 lines (extra).
- **R8 — parity staircase (upgraded):** = T4: f(s) = 3s+2+(s mod 2), s ≥ 3, both classes
  (through s = 17); omega_lane_dispatch_exact → the row formula; I30 table re-issued.
  COMPUTED; Lean port ~15 lines (extra — NOT in the 748).
- **R9 — two-method agreement [5,500]:** both methods = {0,1,4} (I16 T11). RETAINED AS
  VALIDATION ONLY (two-socket independence RETRACTED — A01 Q4: both roads carry the same
  C11b). COMPUTED; Lean cross-check lemma ~10 lines (extra, off-critical-path).
- **R10 — quadratic band law (corrected):** QUAD ⟺ digit_{k+1}(jV_c) = 0 ∧ k < ρ(jV_c);
  k = 2,4,11,13 irregular; linear k+1+ρ from k ≥ 14; 0 anomalies 5..5000 (A01 Q2c, A02 R7);
  A21 adds the family refutation at k = 11,12 (drop sticks at 27). Consumer: A5 + the
  B6′/C11b deep-zone split. COMPUTED; Lean port ~15 lines (extra).
- **R11 — freeze closure:** freeze-seam profile levels 0..17 (A02 S3: freeze/step/shift
  failure counts above the seam; level-uniform through the 3^997 wall, walks to L=1005).
  Consumer: Z8 (banked) + C10′/C10″. COMPUTED; receipt lemma ~10 lines (extra).
- **R12 — negative-lane receipts (upgraded):** 57392→29, 249318→33 added; ρ⁺max flagged
  in-window-only; ρ₋(3^L−1) = L+1 to L ≤ 30; E ∩ E⁻¹ = {1} census K ≤ 14 (2048 clean units
  mod 3^12; the 3-line proof: u = 1+3^j·y, y≡1 ⟹ digit_j(u⁻¹) = 2); least shadow > 5000;
  λ_L rider 16,215/16,215 + stratified deep stratum 1,215/1,215 (A28; patch the one Q4
  receipt line: −256λ₄ → 1 − 256λ₄). Consumer: A9 (10) + C12′ (25) in 748. COMPUTED; receipt
  data ~10 lines (extra).

## §3 THE ASSEMBLY — DEPENDENCY ORDER (36 nodes, 748 lines) + CRITICAL PATH
Tier 0 BANKED (0 lines): Z1 crown · Z2 walls+pins [origin/main lineage] · Z3 128-class pinning ·
  Z4 below-8 exact · Z5 wave periodicity · Z6 LTE tower (7/16/178/664) · Z7 bridges+guard ·
  Z8 T* open-kernel laws · Z9 two-class collapse · Z10 negative lane · Z11 quiet laws.
Tier 1 (14 nodes, 233 lines) — mechanical, assemble now: A1(3,←Z6) → A2(10) · A3(15,←Z6) →
  A4(20) → A5(25,←A1,A4) · A6(10,←Z6) → A7(8) → A8(15,←Z7,Z11) · A9(10,←Z10) · A10(42,←Z5,Z6)
  · A11(20,←A1,A3) · C10′(30,←Z8,A11) → C10″(10) · SW(15,←A5,C10′,Z6).
Tier 2 SLOT-1 (5 nodes, 120): B1(20,←Z2,Z6) → {B2(15,←A6), B3(25,←Z6), B4(40,←A10,Z2)} →
  B5(20) — closes SLOT-1 independent of Tier 3 given D1.
Tier 2b ENDGAME (3 minor + socket, 80): B6′(25,←A4,A5,SW) → B7(40,←B6′,B5,A7,A11) →
  **C11b (0 budgeted — THE SOCKET)**; C11a(15,←C10′,A8,C1,Z2).
Tier 3 (12 minor, 280): C1(20,←A7,Z6,Z7) → C3(40,←A1,A11,Z5) → C4(30,←C2,C3,A10) ·
  C2(15,←Z5) · C5(15,←Z5,Z6) · C6(15,←Z2,Z4,Z7) → {C7a(15,←A2), C7b(30,←Z9; needs R4′),
  C8(20,←A3), C9(30,←Z2,Z9)} → C13′(25,←C7b,C8,C9,C4,C11b,Z4) · C12′(25,←A9,Z10,Z11).
FINAL (2 nodes, 35): D1(20,←B7,B6′,C11b,C4,SW) → D2(15,←D1,B5,C13′,Z1,Z4) — the stamp.
EXTRA PORTS (365 lines, not in 748): T1 100 · T2 15 · T7 150 (navigation lane) · T8 30 ·
  R7 10 · R8 15 · R9 10 · R10 15 · R11 10 · R12 10.
DEAD (do not assemble): C7 old (A10 NO-GO) · C10 old (A02) · C11 old (A01) · B6 full-clean
  (A01 Q2b witness m=21) · C12 old form (A02 §5) · R10-old "quadratic k≥5" · R6-old "all dead".
**CRITICAL PATH (the longest chain, new work):** Z6 → A1(3) → A11(20) → C10′(30) → SW(15) →
  B6′(25) → B7(40) → C11b(SOCKET, 0 budgeted) → D1(20) → D2(15) = **9 nodes, 168 budgeted
  lines**, gated by the one unbudgeted object (C11b, MahlerSharp-shaped, ρ unbounded).
  Runners-up: bounded-zone engine A6→A7→C1→C3→C4→D1→D2 (7 nodes, 143); SLOT-1 spine
  B1→B4→B5→D2 (4 nodes, 95); demoted road C6→C7b→C13′→D2 (4 nodes, 85; conditional on R4′);
  navigation lane blockword_stream(25)→dispatch(30)→graphs(30)→pumping(40)→master(15)
  (5 steps, 140 of the lane's 150 — parallel, same target class, off the A24 road).

## §4 TOTALS + HONESTY LEDGER
- **Items:** 56 = 8 finite tables (T1–T8) + 12 receipt campaigns (R1–R12, R4 dead/replaced by
  R4′) + 36 assembly nodes. Merges (counted once in lines): T3≡R2+R3, T4≡R8, T6⊂A5+R10.
- **Estimated Lean lines:** 748 (assembly DAG) + 365 (table/campaign ports) = **1113**.
- **Computed vs remaining:** 20 of 22 compute items DONE (tables T1–T6, T8 + campaigns R1–R3,
  R5–R12); remaining finite compute = R4′ (×3-ray enumeration, the demoted road's go/no-go)
  + T7's 30 pumping graphs (Ω-descent certificates); then 36 assembly nodes; then the socket.
- **The honest floor:** everything above is minor EXCEPT C11b — ∀c∈{0,1,4}, k ≥ deg c, 3∤j,
  5 ≤ c+3^k·j: ¬cantorClean(4^c·exp₃(3^{k+1}·j·u*)) — load-bearing on BOTH roads (D1's deep
  branch + C13′'s deep cell), not finitely tableable (ρ unbounded, records 29/32, growth
  ~ log_{3/2} n), the campaign's ONE open theorem. If C11b falls, the stamp follows; if it
  stalls: everything finite plus one transcendence-shaped socket on both roads.
