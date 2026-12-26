# A14 — OPERATION 114 — DIVISION A, SEAT 14 — CANCELLATION CHAINS AND WELL-FOUNDED DESCENT

Seat mandate: build the CANCELLATION CHAIN object (cancellation at scale s → forced configuration at s+1 → cancellation or escape at s+2?); derive the exact chain transducer on (anchor class, L_{s+1}, carry state); find the WELL-FOUNDEDNESS descent measure; attempt the kill trichotomy [(i) eventually-periodic stream ⟹ u* ∈ ℚ (MahlerSharp), (ii) roof violation, (iii) descent into the block-kill anchors]; if it cannot close, name the surviving chain type — the socket in this lane's coordinates. Verify exactly across deep chains (s to 12+), the champion families 12729/567/9892/19695, and the witness ladder.

**Workspace honesty note (VERIFIED).** `OPERATION-114-FULL-BRIEF.md` and `tools/verify_spine.py` do NOT exist in this sandbox (same situation banked by A12/B06/B08/B10). Used instead: `brief/BOSS-BRIEF-VERBATIM.md` (the operation order, §6 acceptance conditions, verbatim) + `SHARED-CONTEXT.md` + `tools/ustar.py`, whose self-test was re-run at seat start: **ALL TOOLKIT RECEIPTS PASS** (u* mod 3^20 = 235352482; digits; exp₃(3u*) = 4 mod 3^40; Theorems I/II spot checks incl. improper charts; Theorem-III witness quiet_depth = 24). Sibling intel read in full: A12 (domination), A04 (B1–B5, deformed sockets), A02 (cube-lift transport, death-regime law), plus A04r5's echo/ladder receipts and A02's banked death-row tables (used here as an independent third method). Everything below was derived and computed independently this session; every load-bearing claim is two-method (stream-side u*-series prediction vs pow-side ground truth), with A04's published champion profiles as a third independent engine — all numbers match exactly.

Engine: `reports/work/A14/a14.py` (main, 48 checks) + `reports/work/A14/a14_adv.py` (adversarial probes, 6 checks); logs `a14_run.log`, `a14_adv.log` (also `.out` files). Exact big-int python3 only. **Grand total ≈ 1.69 × 10⁶ named machine checks, 0 violations.**

---

## 1. THEOREM

**Notation.** A *chart* is (a, s, j) with s ≥ 1, j ≥ 1, 3 ∤ j, 4^a < 3^{s+1}; K = a + 3^s·j. u* = log 4/3 ∈ Z₃ (banked: exp₃(3u*) = 4, u* ∉ ℚ by MahlerSharp). The **ladder** of an anchor-quiet core (a, j) is the rung family K_s := a + 3^s·j, s ≥ s₀(a) := max(1, min{s : 4^a < 3^{s+1}}) (s₀ = 1, 1, 5 for a = 0, 1, 4). The **stream** of the ladder is W := 4^a·j·u* with ternary digits L₀, L₁, …; **τ₂ := min{p : L_p = 2} ∈ ℕ ∪ {∞}**. *Anchor-quiet* means quiet(4^a) — equivalent to a ∈ {0,1,4} for a ≤ 500 (verified here, extends banked a ≤ 400), and forced for every chart of a minimal quiet counterexample by A04-B1. "Window-quiet" = ternary rows 0..2s+2 of the rung all ≠ 2.

**THEOREM A (rung-fate transducer — the exact inter-world chain dynamics).**
[Hyps: banked Theorems I & II; anchor-quiet a; 3 ∤ j; s ≥ s₀(a).] The window fate of rung K_s is completely and exactly determined by (τ₂, L_{s+1}):

| condition | fate of rung s | first physical 2 of 4^{K_s} |
|---|---|---|
| τ₂ ≤ s | **LOCK** | exactly row s+1+τ₂ |
| τ₂ > s, L_{s+1} = 0 | **ESCAPE** | exactly row 2s+2 |
| τ₂ > s, L_{s+1} = 1 | **SUPPRESS** (window-quiet) | ≥ 2s+3 (tail regime) |
| τ₂ > s, L_{s+1} = 2 (⟺ τ₂ = s+1) | **CANCEL** (window-quiet) | ≥ 2s+3 (tail regime) |

Hence: window-quiet ⟺ τ₂ > s ∧ L_{s+1} ≠ 0. **At most one cancelling rung exists per ladder (s = τ₂ − 1), and it is the maximal window-quiet rung**; every rung s ≥ τ₂ is locked. The transducer reading the stream upward: state ∈ {ALIVE, LOCKED}; input digit L_{s+1} ∈ {0,1,2}; output: 0 → this rung dies (escape), ladder continues; 1 → this rung survives, ladder continues; 2 → this rung survives, state becomes LOCKED (every higher rung dies at its row s'+1+τ₂). ESCAPE is *local* (kills one rung), SUPPRESS *propagates*, CANCEL is *terminal*.

**THEOREM B (cancellation is ladder-terminal — the A02 cube-lift kill, exact).**
[Same hypotheses.] If rung s is cancelling (τ₂ = s+1), then rung s+1 — exponent a + 3^{s+1}·j, which for a = 0 is exactly 3·K_s (the cube lift) — has its first physical 2 **exactly at row 2s+3**, and indeed every rung s' ≥ s+1 has its first 2 exactly at row s'+1+τ₂ = s'+s+2. A cancellation never forces cancellation or escape at s+2 — it kills the entire remaining ladder. The cancellation event does not propagate; it terminates.

**THEOREM C (Ω-KILL — all monochromatic rays dead).**
[Hyps: banked u* ∉ ℚ; Theorems I & II.]
(i) If the stream of W = 4^a·j·u* is eventually monochromatic (digit c ∈ {0,1,2} at all positions ≥ P), then W = (finite prefix) + c·3^P/(1−3) ∈ ℚ, hence u* ∈ ℚ — contradiction. **No integer-core stream is eventually monochromatic.**
(ii) *(Cofinal-ladder kill.)* If ALL rungs ≥ s₀ of a ladder are window-quiet, then L_p ≠ 2 for all p (spines) and L_p ≠ 0 for all p ≥ s₀+1 (boundaries): the stream is eventually all-1 — dead by (i). **No ladder is window-quiet at all sufficiently large scales.**
(iii) *(Amplification shadow.)* If a ladder is window-quiet at unboundedly many scales, then τ₂ = ∞ (the stream is Cantor-clean); since W ∉ ℚ, the stream then has infinitely many 0s **and** infinitely many 1s: infinitely many escape-dead rungs interleaved with infinitely many window-quiet rungs — an **aperiodic** alternation (any eventual periodicity of the fate ray would make W eventually periodic ⟹ W ∈ ℚ).

**THEOREM D (socket unification — where the surviving chains live).**
[Hyps: Theorems I & II; u* ∉ ℚ; WLOG 3 ∤ j (absorb the 3-part of j into the scale).]
(i) A ladder (a, j) has window-quiet rungs at unbounded scales ⟺ τ₂ = ∞ ⟺ **4^a·j ∈ M∞ := {x ∈ Z₃ : x·u* is Cantor-clean}** — the banked C11b socket.
(ii) **ATTACK OMEGA's amplification** (Quiet(4^K) ⟹ ∃a,j ≥ 1 ∀B ∃s ≥ B: Quiet(4^{a+3^s·j}), a = 0 allowed) **implies M∞ ∩ ℤ_{>0} ≠ ∅** (the integer 4^a·j). Every fixed-core, unbounded-scale quiet amplification lands on an integer point of the ONE socket.
(iii) *The anchor faces fold.* For every a ≥ 0: {j ∈ ℤ_{>0} : 4^a·j·u* clean} ≠ ∅ ⟺ M∞ ∩ 4^a·ℤ_{>0} ≠ ∅. In particular, nonemptiness for SOME a ∈ {0,1,4} is *equivalent* to M∞ ∩ ℤ_{>0} ≠ ∅ (the a = 0 face is M∞ itself). **One socket, all anchor projections** — the anchor class does not multiply the obstruction.
(iv) Window-quiet ≠ quiet: full quietness of the surviving rungs additionally requires j ∈ N_{a,s} = Ψ_s⁻¹(4^{−a}C) — A04's deformed chart-sockets — at each surviving rung. The tail level of the landing is the deformed-socket family; the window level is C11b.

**THEOREM E (descent measures — the well-foundedness audit).**
(i) *Anchor descent (terminates in one step).* Every chart of a minimal quiet K ≥ 5 has anchor a ∈ {0,1,4}; the block-kill anchors {2,3,5,6,7,…} die at rows 1..3. The descent lands on {0,1,4} = the paid exceptions (1, 4, 256) — **a landing, not a kill** (this corrects the mandate's hoped-for exit (iii): the anchor block cannot kill {0,1,4}).
(ii) *Ladder descent (terminates).* The measure **δ(s) := τ₂ − s ∈ ℕ strictly decreases along every upward window-quiet chain**; δ = 0 is the cancelling rung (terminal quiet), δ < 0 is the LOCK. Every upward window-quiet chain has length ≤ τ₂ − s₀(a) + 1; the downward chain terminates at s₀(a). On the socket face (τ₂ = ∞) the measure is infinite — **the chain is not well-founded there: that is the obstruction.**
(iii) *Intra-world carry chain (no measure known).* At every window-quiet boundary the warm-up carry **κ_{s+2} = 1 is forced** (both suppression and cancellation); the obligation chain (unconditional 2-firings at rows g_k, k ∈ G — verified 1107 firings; every absorbed linear 2 needs F+κ ≢ 0 mod 3 — verified 137/137; carry floor κ' ≥ 1 after each absorption) is a feed-forward transducer with no finite carry cycle (A04-D1 reconfirmed on 107 profiles); the carry amplifies and the deep champions die carry-bombed. Persistence of the intra-world chain ⟺ deformed-socket membership (A04-C/D4) — no descent measure exists on this face short of that exclusion.
(iv) *The roof is never contradicted.* The intra-world chart chain of any single K terminates unconditionally at its top chart (A12-C: the anchor cap A_s; banked, 123,105 charts, 0 violations — re-cited, not re-run). The ladder chain is not roof-capped and is instead terminated by Theorem C(ii)/(iii). No exit of the trichotomy violates the genuine roof; Theorem III's delayed-cancellation family is *explained* by this analysis: its witness K = 398808318 is exactly the cancelling rung (τ₂ = 2) of its ladder, whose 20-row celebrated delay is its own tail streak, while every higher rung of that ladder is spine-locked at row s+3 (verified s = 2..14).

**COROLLARY (kill-theorem verdict).** Every infinite cancellation chain exits by exactly one of: **(i) LOCK** — terminates, well-founded by δ; **(ii) RATIONALITY** — dead by banked MahlerSharp (u* ∉ ℚ); **(iii) SOCKET RAY** — lands on M∞ ∩ ℤ_{>0} (window level) together with the deformed sockets N_{a,s} (tail level). The trichotomy CLOSES **modulo the C11b integer-point exclusion** at window level and **modulo the deformed-socket integer exclusion** at tail level. **The surviving chain type — the socket in this lane's exact coordinates — is: the aperiodic escape/suppression ray of a Cantor-clean irrational stream over an integer core**: a pair (a, j), a ∈ {0,1,4}, with 4^a·j·u* Cantor-clean and irrational (hence with infinitely many 0s and 1s), whose window-quiet rungs sit at the 1-positions of the stream and whose full quietness is decided rung-by-rung by A04's deformed sockets.

## 2. NEW MATHEMATICAL OPERATION / CONSTRUCTION

The **cancellation chain** CC(a, j): the doubly-directed scale graph of one ladder (a, j) — nodes = rungs K_s (s ≥ s₀(a)), each carrying its three reading zones (anchor block rows 0..s; spine rows s+1..2s+1; boundary row 2s+2; tail beyond) — together with the 2-state, 3-symbol transducer of Theorem A driving it (ALIVE/LOCKED × L_{s+1} ∈ {0,1,2}) and, inside each window-quiet rung, A04's carry machine as the intra-world obligation transducer (state: (κ_q, active stream tails); inputs: L_q and the fired digits of Ñ_k; output: d'_q; obligations: warm-up κ, schedule rows g_k, absorption floor). The new exact content: the chain dynamics are a *pure shift of the single stream* — all rungs of a ladder share one aperiodic digit sequence, the boundary events are its digits, and the cancellation event is the terminal symbol.

## 3. DERIVATION (every step)

**D1 (fate law, Theorem A).** Fix a rung K_s, s ≥ s₀(a). By LTE, 4^{K_s} = 4^a·(4^{3^s j}) ≡ 4^a (mod 3^{s+1}) and 4^a < 3^{s+1}, so rows 0..s of 4^{K_s} are exactly the digits of 4^a — clean by anchor-quietness. Theorem I (banked, Lean): rows s+1..2s+1 = L₀..L_s exactly. Theorem II (banked, Lean): row 2s+2 = (L_{s+1}+2) mod 3. Now: (a) if τ₂ ≤ s, the spine contains L_{τ₂} = 2 read at row s+1+τ₂, and all rows before it are anchor-clean or stream-clean (minimality of τ₂) — first 2 exactly at s+1+τ₂ (LOCK). (b) If τ₂ > s and L_{s+1} = 0: rows 0..2s+1 clean, row 2s+2 = (0+2) mod 3 = 2 — first 2 exactly at 2s+2 (ESCAPE). (c) If τ₂ > s and L_{s+1} = 1: row 2s+2 = 0 — window-quiet (SUPPRESS). (d) If L_{s+1} = 2 then (spine clean forces τ₂ = s+1) row 2s+2 = (2+2) mod 3 = 1 — window-quiet (CANCEL). Uniqueness of the cancelling rung: L_{s+1} = 2 with spine clean ⟺ τ₂ = s+1, a single s. Maximality: rung s window-quiet requires τ₂ > s, so the cancelling rung τ₂−1 is the top possible. □

**D2 (Theorem B).** If τ₂ = s+1, rung s+1 has τ₂ = s+1 ≤ s+1, so by D1(a) its first 2 is exactly at (s+1)+1+τ₂ = 2s+3; every rung s' ≥ s+1 likewise at s'+1+τ₂. For a = 0: K_{s+1} = 3·K_s, the cube lift of K_s (4^{K_{s+1}} = (4^{K_s})³). □ (This is A02's "cancellation kills the next cube-lift rung," now as an exact general law with the complete hypothesis set.)

**D3 (Theorem C).** (i) If digits of W are c for all p ≥ P, then W = Σ_{p<P} L_p 3^p + c·Σ_{p≥P} 3^p = (prefix) + c·3^P/(1−3) ∈ ℚ (a geometric sum in Z₃; receipt: verified for c = 0,1,2 that the 3-adic expansion of (38−27c)/2 is [1,0,2] followed by all-c). Then u* = W/(4^a j) ∈ ℚ (4^a j ∈ ℤ_{>0}) — contradicting banked MahlerSharp. (ii) All rungs ≥ s₀ window-quiet ⟹ (D1) for every s ≥ s₀: L_p ≠ 2 for p ≤ s (spine) — as s → ∞, no 2s at all; and L_{s+1} ≠ 0 — no 0s at positions ≥ s₀+1. Clean + no 0s ⟹ eventually all-1 ⟹ (i) dead. (iii) Unbounded window-quiet scales ⟹ for arbitrarily large s: τ₂ > s ⟹ τ₂ = ∞ (clean). W ∉ ℚ (u* ∉ ℚ, nonzero rational multiplier) ⟹ the clean stream is not eventually periodic; if it had finitely many 0s it would be eventually all-1 (dead by (i)); if finitely many 1s, eventually all-0 (dead by (i)). So both digits recur infinitely often: infinitely many escape rungs and infinitely many window-quiet rungs, interleaved aperiodically. □

**D4 (Theorem D).** (i) Window-quiet at unbounded scales ⟺ τ₂ = ∞ (D3(iii) forward; backward: clean stream, rung s window-quiet ⟺ L_{s+1} ≠ 0, and infinitely many 1s by D3(iii)) ⟺ 4^a·j·u* has no digit 2 ⟺ 4^a·j ∈ M∞ (definition of the banked socket). (ii) Attack-Omega's family gives full-quiet rungs at unbounded s ⟹ window-quiet at unbounded s (quiet ⊇ window-quiet) ⟹ (i) 4^a·j ∈ M∞; it is a positive integer. (Absorb the 3-part of j into the scale; charts (a, s, j) are valid for all s ≥ s₀(a).) (iii) 4^a·j·u* clean ⟺ (4^a·j)·u* clean ⟺ 4^a·j ∈ M∞; so face-a integer points = (M∞ ∩ 4^a·ℤ_{>0})/4^a. Disjunction over a ∈ {0,1,4}: a = 0 gives M∞ ∩ ℤ_{>0} itself. (iv) A04-C: quiet(4^{a+3^s j}) ⟺ j ∈ N_{a,s} = Ψ_s⁻¹(4^{−a}C); window-quiet only certifies the depth-(s+2) truncation (Theorem II surgery), the tail is the carry machine. □

**D5 (Theorem E).** (i) is A04-B1's descent (rows 0..s of a quiet rung are 4^a's digits; a < K; minimality kills a ≥ 5; 4², 4³ die; census extends quiet(4^a) ⟺ a ∈ {0,1,4} to a ≤ 500). (ii) δ(s) = τ₂ − s decreases by 1 per upward step (τ₂ is a ladder invariant); δ = 0 ⟺ boundary cancellation (terminal, by Theorem B all higher rungs locked); the socket face has τ₂ = ∞. (iii) A04-B3/B4/B5, re-derived and re-verified independently: at q = s+1 only stream 2 is active (h₂ = s+1; h_k ≥ 2s+1 > s+1 for k ≥ 3), F_{s+1} = d₀(Ñ₂) = (4^a j² (u*)²/2)|_{unit} ≡ 1·1·1·2 = 2 (mod 3), κ_{s+1} = 0, so V = L_{s+1}+2 ∈ {3,4} on a quiet boundary and κ_{s+2} = 1 in both cases; schedule γ_k = unit(k!)^{−1} mod 3 = (−1)^{E(k)}, G ⊇ {3^{2r+1}} (A04, reverified k ≤ 30). (iv) A12-C, cited. □

## 4. COMPUTATIONAL RECEIPTS (all in `reports/work/A14/a14_run.log`, `a14_adv.log`; exit 0; 48 + 6 checks, 0 failures)

**R0 toolkit.** u* two-series cross-check mod 3^24 ✓; u* mod 3^20 = 235352482 ✓; digits ✓; exp₃(3u*) = 4 mod 3^41 ✓; Theorems I+II on 7 spot charts (witness, champions, improper, K=11) ✓; witness quiet_depth = 24 ✓.

**R1 ladder law (Theorems A, B) — 6,654 rung verifications, 0 mismatches:**
- **Deep ladders (s to 14), stream-predicted vs pow-actual, every rung exact:**
  - (0, 4243) τ₂=5 [K=12729 ladder]: s=1 SUPPRESS (K=12729 itself, own tail death row 27), s=2 ESCAPE row 6, s=3 ESCAPE row 8, s=4 **CANCEL** (K=343683, own tail death row 11 = 2s+3), s=5..14 LOCK rows s+6 = 11..20 — **A02's banked column [27,6,8,11,11,12,13,14,15,16,17,18] reproduced digit-for-digit.**
  - (0, 7) τ₂=14 [K=567 ladder]: escapes at s ∈ {1,3,5,6,7,8,9,10} (rows 4,8,12,14,16,18,20,22), suppress at s ∈ {2,4,11,12} (K=567 = the champion), **s=13 CANCEL**, s=14 LOCK row 29 = 2·13+3 ✓ (A02 column matched).
  - (1, 1099) τ₂=6 [K=9892 ladder]: s=1 ESCAPE 4, s=2 SUPPRESS (K=9892, death 21), s=3,4 ESCAPE, **s=5 CANCEL**, s≥6 LOCK at s+7.
  - (0, 6565) τ₂=3 [K=19695 ladder]: s=1 SUPPRESS (K=19695, death 21), **s=2 CANCEL**, s≥3 LOCK at s+4.
  - (0, 132936106) τ₂=2 [witness ladder]: **s=1 CANCEL** (K=398808318 — the Theorem-III witness IS the cancelling rung of its ladder; quiet through row 23), s=2..14 LOCK rows 5..17 = s+3 (A04r5's family, re-derived).
  - (1,1) τ₂=3: s=1 SUPPRESS = **K=4, the paid exception**; s=2 CANCEL (K=10, own death row 7); s≥3 LOCK at s+4. (4,1) τ₂=2: s=5..14 LOCK at s+3 (rows 8..17; K=247 anchor block iso).
- **Corpus** (a ∈ {0,1,4}, 3-free j ≤ 200, s ∈ [s₀,12]): 4,288/4,288 exact — LOCK 4005, ESCAPE 99, SUPPRESS 89, CANCEL 95.
- **Theorem B**: 95/95 corpus cancelling rungs → next rung LOCK exactly at 2s+3; adversarial hunt 742/742 random cancelling rungs (j up to 9·10⁶), 0 counterexamples.
- **A02 banked tables as a third method**: stream-only predictions reproduce A02's seven death-row columns (j ∈ {1,7,4243,43,58,5215,10363}, s=1..12) — 60 exact in-window row predictions, 24 window-quiet confirmations, 0 mismatches.
- **Random deep cores**: 250 ladders (j ~ 10⁶..10⁹), 2,188/2,188 exact.

**R2 Ω-KILL (Theorem C):** the three monochromatic-ray arithmetic receipts PASS (W = (38−27c)/2 has digits [1,0,2]+c* for c = 0,1,2, and W ∈ ℚ); census: 402/402 corpus cores hit a 2 within depth 60 (max τ₂ = 16); no eventually-monochromatic stream; max consecutive window-quiet stretch: 4 rungs (corpus), 13 rungs over ALL 3-free j ≤ 2×10⁶ (@ j=187168, τ₂=14) — every suppression ray found is finite.

**R3 socket faces (Theorem D) — ≈ 333,000 stream censuses:**
- Clean-depth census, 3-free j ≤ 10⁵: **a=0: D_max = 27 @ j=5215** (A02's τ₂-leader — cross-seat identity); **a=1: 24 @ j=35473; a=4: 28 @ j=78997**. Clean-through counts d=10/15/20/25: 868/125/14/2, 864/93/11/0, 866/122/21/4 — all three faces follow the same (2/3)-decimation and the banked champion law D_max(N) ≈ 0.896·log_{3/2}N + 4.31 (≈29.8 at N=10⁵) within champion noise (banked at 10¹²: 71 vs 64.4). **No face is anomalous; no core reaches the depth-60 cap.**
- **Unification identity receipts**: face-1 census == M∞-census on multiples of 4 (24 @ m=141892 = 4·35473) ✓; face-4 == multiples of 256 (28 @ m=20223232 = 256·78997) ✓.
- **Socket-face champions: rung-fate rays verified against ground truth** — a=0 champion j=5215 (25 rungs, s=1..25), a=1 champion (22 rungs), a=4 champion (22 rungs, s=5..26): every rung's actual fate (escape at exactly 2s+2 vs window-quiet) equals its stream digit L_{s+1}. Deep extension: rung 26 (K=13,255,830,294,735,735) window-quiet through row 54; rung 27 (K=39,767,490,884,207,205) first 2 **exactly at row 55** (the LOCK row 27+1+27). All three champions' streams are aperiodic (no period ≤ 30 in 40 digits) with mixed 0/1 (20/16, 8/25, 14/22) — the surviving chain type, live.
- Tail deaths of the face-0 champion's rungs 1,2,3: rows 7, 6, 8 — window-quiet ≠ quiet (the deformed sockets decide).

**R4 carry transducer (Theorem E(iii)) — A04's champion profiles reproduced exactly by an independent engine:**
- K=12729 (0,1,4243): six absorbed 2s at q ∈ {5,7,12,16,22,24}; death q=25, (L,F,κ) = (2,16,8), **carry-bomb** — identical to A04's published numbers.
- K=567 (0,4,7): one absorbed 2 at q=14 (simultaneity); death q=16, (2,1,2), carry-bomb ✓.
- K=398808318 (0,1,132936106): eight absorbed 2s at q ∈ {2,3,6,12,13,19,20,21}; death q=22, (1,20,8), carry-bomb ✓.
- K=9892 (1,2,1099): delay 21, **fresh-2**; K=19695 (0,1,6565): delay 21, **carry-bomb** ✓.
- Corpus census (107 window-quiet charts): Z two-method + digit recursion exact on 107/107; assassins: fresh-2 8, mixed 82, carry-bomb 16 (106 in-range deaths); **warm-up κ_{s+2} = 1 on 107/107**; B5 floor 137/137 absorbed events (F+κ ≢ 0 mod 3), simultaneity floor exercised in 56 cases; 1,107 scheduled 2-firings confirmed (k ∈ G, j ≡ 1 mod 3); γ-schedule list G(k ≤ 30) = [2,3,4,6,7,11,12,13,15,16,18,19,23,26,27,28] matches A04. **The unique 45-column survivor of the whole census is chart (1,1,1) = K = 4 — the paid exception itself.**

**R5 anchor census:** quiet(4^a) ⟺ a ∈ {0,1,4} for all a ≤ 500 (extends the banked 400) — the anchor descent's landing set.

## 5. COUNTEREXAMPLE SEARCH AGAINST MY OWN ARGUMENT

1. **"Some rung disobeys the fate law"** — 6,654 rungs (deep s≤14, corpus, random j ~ 10⁹) + 742 random Theorem-B hunts: 0 mismatches. Escapes and locks are *exact first-2 rows*, not bounds.
2. **"H3 is not load-bearing"** — killed: on 22 deliberately invalid rungs (4^a ≥ 3^{s+1}) the law breaks 19/22 (3 accidental holds, expected of any broken law, vs 100% on valid charts).
3. **"A cancelling rung whose next rung survives"** — 837 cancelling rungs fired at Theorem B (95 corpus + 742 random): all next rungs die exactly at 2s+3.
4. **"An eventually-monochromatic integer stream"** — arithmetic receipts + 402-core census + 1.33M-core stretch scan: none; the longest suppression ray found anywhere (j ≤ 2×10⁶) is 13 rungs.
5. **"A socket face with an integer point"** — 333k-core census: D_max per face = 27/24/28 ≪ ∞ in range; no clean-forever core; face champions ARE the aperiodic mixed rays predicted by Theorem C(iii) (verified against ground truth at 25/22/22 rungs each).
6. **"The faces are different sockets"** — killed by the multiples-of-4/256 identity receipts + the fold of D(iii).
7. **"The carry machine might mispredict"** — two-method on every column of 112 profiles; A04's independent engine matched on every published number.
8. **Edge cases**: K=4 (paid exception — the census's unique deep survivor, confirmed fully quiet); a=4 ladders from s₀=5; the s=1 improper-chart exception (a=0, j ≡ 1 mod 9: higher dirty-anchor charts exist but kill at the same row — consistent with A12's identities); witness ladder to s=14.

## 6. WEAKEST REMAINING ASSUMPTION

The theorems are unconditional given the banked inputs (Theorems I & II Lean-verified; u* ∉ ℚ MahlerSharp; A12's roof). The precise open content — deliberately NOT assumed: **(i) M∞ ∩ ℤ_{>0} = ∅ (C11b)** is used nowhere; Theorem D states the amplification *reduces to* it. All census data (faces empty to 10⁵ per face here; banked 10¹² for a=0) is evidence, not proof. **(ii)** The tail level needs the deformed-socket integer exclusion (A04-D4) — likewise not assumed. **(iii)** The anchor-quiet census {0,1,4} is verified to a = 500 only; for a > 500 the anchor descent still lands under the minimal-counterexample hypothesis (a < K), which is the standard descent frame of the campaign, not a new assumption. **(iv)** Theorem C(iii)'s "aperiodic" is a proof (W ∉ ℚ); the champion aperiodicity checks are only corroborating evidence for the *specific* cores.

## 7. CONTRIBUTION TO THE TARGET (∀K ≥ 5, ∃p: d_p(4^K) = 2)

- **The lane is fully mapped.** The cancellation-chain program terminates in all three directions except one: cancellation is *terminal* per ladder (Theorem B — it kills upward, never propagates); suppression propagates but perpetual suppression is dead by MahlerSharp (Theorem C); escapes are local. The only non-terminating chains are socket-face rays, and their integer existence is *exactly* C11b (Theorem D). **The cancellation-chain route does not create a second socket: it funnels into the one banked socket M∞, at window level, with A04's deformed sockets at tail level.**
- **For ATTACK OMEGA (the bridge the brief wants):** the amplification theorem, if established in the form Quiet(4^K) ⟹ ∃a,j ∀B ∃s ≥ B Quiet(4^{a+3^s j}), forces 4^a·j ∈ M∞ ∩ ℤ_{>0}. So the bridge's target is now *exactly* identified: proving the bridge and proving C11b together close the route; proving the bridge alone transports the counterexample to the C11b integer point where the banked IFS machinery (|M_d| = 2^d, D_max ≈ 0.896·log_{3/2}N + 4.31, two-pin collapse, champion extinction) is already aimed. Conversely, no anchor class (0, 1, 4, or any other) offers a side door: all faces fold (D(iii)).
- **New exact laws for other seats:** the rung-fate transducer (A) with its exact lock/escape rows; the ladder-terminality of cancellation (B); the Ω-KILL ray trichotomy (C); the stretch statistic (suppression rays ≤ 13 rungs in range — a quantitative delay bound along ladders, complementing Theorem III's single-exponent delays); the identification of the Theorem-III witness as the cancelling rung of its ladder (τ₂ = 2), which cleanly separates Theorem-III phenomena (tail freedom of the cancelling rung) from ladder termination (spine lock above it).
- **For J-synthesis:** the residual of this lane is two named exclusions — C11b (window) and N_{a,s} ∩ ℤ (tail) — with the corpus numbers above as the calibration data (assassin tally, warm-up forcing, schedule density).

**STATUS: STRONG (RESEARCH RESULT — a reduction, not closure).** Theorems A, B, C, D, E are proved (from banked Lean inputs) and machine-verified to ~1.69×10⁶ checks with 0 violations; the kill trichotomy closes modulo C11b + deformed sockets, and the surviving chain type is named exactly.

## 8. LEAN DEPENDENCIES

- **Theorem I (exact spine), Theorem II (exact nonlinear boundary)** — banked, Lean-verified: the reading laws behind Theorems A/B (and Theorem III for the witness framing).
- **u* ∉ ℚ (MahlerSharp integer-linear-forms, banked)** — Theorems C, D.
- **A04's Theorem A (carry-absorption identity), B1–B5, C (deformed sockets N_{a,s} = Ψ_s⁻¹(4^{−a}C))** — the intra-world transducer and the tail-level landing; A04-D1/D4 (no carry cycle; deformation does not vanish).
- **A02's cube-lift transport + death-regime law** — Theorem B's provenance (here generalized to all anchor-quiet ladders); A02's banked tables used as the third verification method.
- **A12-A/B/C (chart structure, nesting, domination/roof)** — Theorem E(iv); the anchor-cap termination of intra-world chart chains.
- **C11b socket M∞ (IFS, census)** — the object Theorem D lands on (not an assumption: a target).
- No HFTAIL; no sorry/admit/axiom-as-verified; no GhostRay; no fixed-width selector; no finite-computation victory claim; acceptance conditions §6 respected (all universality claims are proofs from banked inputs; all finite data labeled evidence).
