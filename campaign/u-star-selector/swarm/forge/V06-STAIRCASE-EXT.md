# V06 — STAIRCASE EXTENSION (Wave V quick seat, A29 compact relaunch)

Extend A07's two omega-residual laws beyond its s ≤ 17 / s ≤ 10 range. Engine:
`forge/v06_staircase_ext.py` (output `forge/v06_output.txt`, 0.14 s). Conventions copied
verbatim from a07_audit.py/a07_audit2.py: Λ = lteCoeff stable value (dual-derived: log(1+3)/3
series == lteCoeff, L ≤ 13 and 30; banked 7,16,16,178,664,664,2851,2851,42217,101266
reproduced; 2Λ ≡ 113 mod 243; pins 58/43; kernels 4^174 ≡ 496 row 5, 4^129 ≡ 1495 row 6),
row p = trit position p of 4^(3^s·core), fire = digit 2, precision L = 4s+12.

## 1. Parity staircase f(s) = 3s+2+(s mod 2) — VERIFIED s = 3..28 (task asked 25)
First digit-2 row of 4^(3^s·core*), both pinned classes, identical rows from s = 3 on:

| s | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| f | 12 | 14 | 18 | 20 | 24 | 26 | 30 | 32 | 36 | 38 | 42 | 44 | 48 | 50 | 54 | **56** | **60** | **62** | **66** | **68** | **72** | **74** | **78** | **80** | **84** | **86** |

- Regression vs A07's s ≤ 17 table (c4* 5,10,12,…,54 / c7* 6,8,12,…,54): EXACT match (incl. the s<3 outliers 5/6, 10/8).
- New rows s = 18..28 (bold) all equal 3s+2+(s mod 2); zero mismatches over s = 3..28.
- Precision robustness at s = 17/20/25/28: L = 4s+12 vs 4s+20 vs minimal 2s+8 → IDENTICAL
  (f(s) needs core mod 3^(f−s) = 3^(2s+2..2s+3), so 2s+8 is already 5–6 trits of margin — the row is genuinely class-determined).
- Ratio f/s: 3.120 at s = 25 (↓ 3.071 at s = 28), alternating up-ticks on odd s — consistent with A07's "never above 3.7 after s = 3, → 3".

## 2. Doomed lifts die at generation s+1, window row 2s+3 — VERIFIED s = 1..28 (A07 had ≤ 10)
Closed form: core_doomed = pin + 3^(s+1)·Λ^(−1) (mod 3^(s+2)) — trits 1..s = pin's, trit_(s+1) = 2.
Anchored against A07-P5's enumeration at s ≤ 8 (|SURV| = 4 and doomed sets match exactly, re-derived).
Per s = 1..28, direct digit checks: (a) survives generations 1..s — every row g+1..2g+2 of
4^(3^g·core_d) clean for g ≤ s; (b) dies at gen s+1 — FIRST digit-2 row of 4^(3^(s+1)·core_d)
is exactly 2s+3 (spot rows: s=10→23, s=17→37, s=20→43, s=25→53, s=28→59). All pass; 2 doomed
lifts per level, one above each pin. (Rows ≤ 2s+3 need core mod 3^(s+2) — checks are class-exact.)

## VERDICT
**BOTH LAWS EXTENDED AND EXACT.** Staircase f(s) = 3s+2+(s mod 2) now proved-by-computation
through s = 28 (was 17) for both pinned classes (≡ 58, 43 mod 243); the two doomed lifts die at
generation s+1, window row 2s+3, now through s = 28 (was 10). No corrections to A07. Next
actions: (i) the general-s zone-boundary kill lemma (one-line binomial-carry argument at the
zone-2/zone-3 seam) remains the sharp target — pattern now solid to s = 28; (ii) upgrade
`omega_lane_dispatch_exact` (∃ p ≤ 2s+3) to the pinned-class formula f(s) = 3s+2+(s mod 2), s ≥ 3.
