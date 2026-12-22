# L05 — FINAL SPOT VERIFICATION (Operation SK-128, the last word)
Engine: /home/z/l05_recompute.py (deleted after run) — u* dual-engine: log-series ladder vs
independent Hensel solve of exp(3u*) = 4; agree mod 3^85. READ ONLY: BOSS-REPORT.md, DOSSIER.md.

## THE 10-CLAIM CHECK TABLE
| # | claim (BOSS-REPORT §) | cited | check performed | verdict |
|---|---|---|---|---|
| 1 | u* = log(4)/3; u* mod 3^20 = 235352482; digits[0..11] = 121022010212 | DOSSIER §1 | RECOMPUTED (c) dual-engine; also 7 mod 9, 664 mod 2187 | PASS |
| 2 | D_max(10^12) = 71; ladder 48/50/58/61/71; B_71 = 490246152316 fresh 3-free; M_∞∩Z∩[0,10^12] = {0} | K24, D09 | RECOMPUTED (a): D(490246152316) = 71 exact (both engines), v3 = 0, D(3J) = 72; receipts D = 57/62/61/45/14/20/27 at 1515312610/103781577586/68728276381/3495775/7/2037/5215 reproduced | PASS |
| 3 | census #{j ≤ 3^W : depth ≥ W} = 2^W | DOSSIER §2, S13, K24 | RECOMPUTED (b) W=8: brute digit sieve 256 AND independent tree-lift 256, sets identical; tree 2^w through w = 12 | PASS |
| 4 | c_n → (log3 4/3)n³ = 0.4206n³; c_8 = 174.72 | K06, D01 §1 | spot K06 (174.718, exhaustive optimum) + D01 re-derivation (255.232 @ n=9; 0.42062) | PASS |
| 5 | 0.2917/0.4206 = 69% (77% max δ); gap 67 trits @ W=8; D01: 0.341·8³, true gap 25.3 | K27, K01, K04, D01 | spot + arithmetic: 0.6935/0.7649; 0.129·512 = 66.0 vs receipts 66.6/67.2; 174.718/512 = 0.3412; 25.37 | PASS |
| 6 | a_cens ∈ [2.709, 2.711] for ALL 45 log-units | S21, M11 | receipts m21_results.txt: q=31 = 2.707, 4× 2.708 (units); non-unit q=82 raw fit 3.162 (v-shift artifact) | FAIL → CORRECTED |
| 7 | λ2 = 2^(−1/2) THEOREM; D_W ≤ 0.35·2^(W/2), W ≤ 22, 4× below random | S12 | Parseval cascade Σ|μ̂_L|² = (3/2)^L re-verified EXACT (L=4: 5.0625; L=6: 11.390625); 0.34–0.35 + 4.4×/4.1× receipted | PASS |
| 8 | ρ = 0.426; E[gap] = 2.35 (measured 2.36); Exp(3); P(ride ≥ 26) = 0 from c₀ = 0.042 | S19 | spot + arithmetic: 26/61 = 0.4262; 25 gaps mean 2.360; 1/ρ = 2.346 | PASS |
| 9 | S(N)/N → 3/5 EXACT | S13 | spot: SUM RULE 0.60000 at 10^5–10^7, dyadic 2^12..2^22, 3^L | PASS |
| 10 | fixed-n target 19.09 trits, not n³/6 | K12, K27 E8 | spot: sep frozen −19.089 (war 6pt, d = 4..10); target 19.09 | PASS |

## RECOMPUTE DETAIL
- (c) ladder and Hensel root of exp(y) = 4 (y = 3u*) agree mod 3^85 → u* mod 3^20 = 235352482, ternary digits[0..11] = 121022010212. Bit-exact.
- (a) witness 490,246,152,316: digits 0..70 of J·u* clean, digit 71 = 2 → D(J) = 71 EXACT;
  v₃(J) = 0 (fresh, 3-free), J < 10^12; div3 law D(3J) = 72 holds.
- (b) W = 8: 256 clean classes by brute force = 256 by tree lift (identical sets); |C_w| = 2^w
  through w = 12 (4096).

## CORRECTION MADE (BOSS-REPORT.md §3(c), edited in place)
- "a_cens ∈ [2.709, 2.711] for ALL 45 log-units" → "a_cens ∈ [2.707, 2.711] for every unit member
  of the log family (45 α_q measured; census exact everywhere; L05-corrected — S21's [2.709, 2.711]
  overstated the low end: receipt m21 has q = 31 at 2.707, four more at 2.708)". S21's headline is
  contradicted by its own receipt file m21_results.txt.

## NOTED, NOT CORRECTED (defensible as cited)
- "gap 67 trits @ W=8" (0.129·8³ = 66.0; K27's own headline says 67; receipts 66.6/67.2 — fair rounding) · "K07 −0.417W³" (receipts −0.415/−0.418, asymptote −5/12 = 0.4167).
- "V08: 89 theorems + 42 defs": receipt in swarm/forge/V08-RECEIPTS-2.md (socketwar/V08.md is the
  errata sweep); independently re-counted: 25+17+23+24 = 89 thm, 12+6+8+16 = 42 defs — number correct.
- Bonus spot-PASS: K21 c* = 0.023978, m_w ≥ w/2 (w ≤ 45); M05 P_∞ = 0.4662745790; S22 121 quotients,
  |b_n|∞ < 2, δ_den 2.71 > 1.79; K13 base 1.53; K04 n*(8) = 7, −66.6; K03 −0.49W³; K05 −0.18s³;
  K32 13.39→2.30, 1.48, 1800–2100 lines, surplus ZERO.

VERDICT: 10/10 checked — 9 PASS, 1 corrected (a_cens low end, by 0.002). All three independent recomputations (a), (b), (c) PASS bit-exact. The ledger is balanced.
