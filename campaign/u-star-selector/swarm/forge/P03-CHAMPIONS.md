# P03-CHAMPIONS.md — The j-Socket Champion Table, Final (Wave P; V05's compact relaunch, Operation 128)

**Scope.** V05's champion extension, compact relaunch: (1) u\* = log(4)/3 by the
**fast modular lteCoeff ladder** `u_L = (4^(3^L)−1)/3^(L+1)` (stabilization: digits of
u\* = digits of u_L for rows < L+1) — the instructed rung `u_70 mod 3^75` via big-int
`pow(4, 3^L, ·)`, and 100 digit rows; (2) the **j-socket champions** j ≤ 2·10^6, batched
by **digit-level decimation** — j survives level w ⟺ `digit_w(j) + digit_w(u*·(j mod 3^w))
≢ 2 (mod 3)` — max clean depth D(j) per j, champions = new-record D; (3) the chain law
`D(3j) = D(j)+1` on the champions; (4) the growth fit vs `log_{3/2}(j)`.
**Engine:** `swarm/forge/p03_champions_final.py` (exact big-int + numpy; log `p03_output.txt`).
**Sources:** V05 (`v05_champions.py`, `v05_results.json`), A19 (m_w 1..61), V14 §0/B.4.

## 1 — u\* by fast modular ladder (lteCoeff stabilization), 100 rows

- `u_L = (4^(3^L)−1)/3^(L+1)` mod `3^K` computed exactly by `pow(4, 3^L, 3^(L+1+K))` with the
  modulus **lifted by L+1 rows** (LTE: v₃(4^(3^L)−1) = L+1), then exact division by `3^(L+1)`.
- Stabilization **tight**: `v₃(u_L − u_{L−1}) = L` exact (L = 1..59 checked) — rungs first
  diverge exactly at row L, so **u_70 carries u\* on rows 0..70 (71 rows) and row 71 is already
  unstable**: `u_70 mod 3^75 = 419938065916720361946417004576594918`, whose row 71 is 1 while u\* row 71 = 2.
- 100 rows via `u_100 mod 3^101 = 79542728300108260269642213640611567864276448732` (u\* mod 3^101); head pins
  u\* ≡ 1, 7, 16, 664 (mod 3, 9, 27, 3^7); first 12 digits `121022010212…₃` (banked).
- **Dual engine:** the LTE ladder == V05's log-series `log(4)/3 = Σ(−1)^(n+1) 3^(n−1)/n`
  at all 101 rows (V05 banked L ≤ 30); banked rung lists [7,16,16,178,664,664,2851,2851]
  (A13) and [7,16,16,178,664,664,2851,2851,42217,101266] (V05) reproduced.

The 100 ternary digit rows of u\* (row w = coefficient of 3^w):

```
rows   0–  9: 1 2 1 0 2 2 0 1 0 2
rows  10– 19: 1 2 1 0 1 1 2 1 0 0
rows  20– 29: 0 1 2 0 0 1 2 0 1 0
rows  30– 39: 0 0 2 1 2 0 1 1 2 1
rows  40– 49: 0 2 0 0 0 1 1 1 1 0
rows  50– 59: 2 1 1 0 1 0 2 2 0 1
rows  60– 69: 1 0 2 1 1 2 1 2 0 2
rows  70– 79: 2 2 2 0 0 1 0 1 0 1
rows  80– 89: 1 1 2 1 1 1 2 2 1 1
rows  90– 99: 2 1 1 1 1 1 0 1 1 0
```

## 2 — The digit-level decimation sieve (j = 1..2·10^6)

- 14 vector levels (w = 0..13, digits of j still varying) then the big-int tail (w ≥ 14:
  j < 3^14 so `digit_w(j) = 0` and `j mod 3^w = j`); D(j) recorded at each j's death level.
- **Residue census:** the survivor-prefix sets satisfy |R_w| = 2^w exactly (w = 0..13) —
  among every three children exactly one is killed at each row (the `t* = (2−d) mod 3` law).
- **Survivor curve** N_w = #{j ≤ 2·10^6 : D(j) ≥ w} ≈ N·(2/3)^w: N_14 = 6,855, N_20 = 608, N_26 = 53, N_30 = 7, N_31 = 4, N_32 = 2 — then N_33 = 0 (extinction).
- **Extinction:** every 1 ≤ j ≤ 2·10^6 hits a ternary digit 2 in u\*·j by **row 32** —
  M_∞ ∩ [1, 2·10^6] = ∅ (the socket's 2·10^6-scale extinction receipt).
- D(j) = 0 census: **666,667** (exactly the j ≡ 2 mod 3 — death at level 0). Deep tail
  D ≥ 30: 140,805 (D=30), 422,415 (D=31), 1,171,318 (D=30), 1,205,986 (D=30), 1,258,933 (D=31), 1,267,245 (D=32), 1,356,052 (D=32) —
  the 3^t·5215 chain holds the records; the four fresh riders past 10^6 merely tie them.

## 3 — THE CHAMPION TABLE (records of D; = the m_w staircase of the socket)

| # | j | D(j) | j (base 3) | form | holds m_w | log_{3/2} j | D − log_{3/2} j | D(3j) |
|--:|--:|--:|:--|:--|:--|--:|--:|--:|
| 1 | 1 | 1 | 1 | FRESH | w = 1 | 0.00 | +1.00 | 2 |
| 2 | 3 | 2 | 10 | 3^1·1 | w = 2 | 2.71 | -0.71 | 3 |
| 3 | 4 | 3 | 11 | FRESH | w = 3 | 3.42 | -0.42 | 4 |
| 4 | 7 | 14 | 21 | FRESH | w = 4..14 | 4.80 | +9.20 | 15 |
| 5 | 21 | 15 | 210 | 3^1·7 | w = 15 | 7.51 | +7.49 | 16 |
| 6 | 63 | 16 | 2100 | 3^2·7 | w = 16 | 10.22 | +5.78 | 17 |
| 7 | 189 | 17 | 21000 | 3^3·7 | w = 17 | 12.93 | +4.07 | 18 |
| 8 | 567 | 18 | 210000 | 3^4·7 | w = 18 | 15.64 | +2.36 | 19 |
| 9 | 679 | 19 | 221011 | FRESH | w = 19 | 16.08 | +2.92 | 20 |
| 10 | 2,037 | 20 | 2210110 | 3^1·679 | w = 20 | 18.79 | +1.21 | 21 |
| 11 | 4,111 | 22 | 12122021 | FRESH | w = 21..22 | 20.52 | +1.48 | 23 |
| 12 | 5,215 | 27 | 21011011 | FRESH | w = 23..27 | 21.11 | +5.89 | 28 |
| 13 | 15,645 | 28 | 210110110 | 3^1·5215 | w = 28 | 23.82 | +4.18 | 29 |
| 14 | 46,935 | 29 | 2101101100 | 3^2·5215 | w = 29 | 26.53 | +2.47 | 30 |
| 15 | 140,805 | 30 | 21011011000 | 3^3·5215 | w = 30 | 29.24 | +0.76 | 31 |
| 16 | 422,415 | 31 | 210110110000 | 3^4·5215 | w = 31 | 31.95 | -0.95 | 32 |
| 17 | 1,267,245 | 32 | 2101101100000 | 3^5·5215 | w = 32 | 34.66 | -2.66 | 33 ⋆ |

All 17 champions == V05's banked 1e7-sieve prefix ≤ 2·10^6 (17/17); the m_w
staircase w = 1..32 == the A19/V05 table (32/32) and `v05_results.json` byte-for-byte;
D_max(10, 100, 10³, 10⁴, 10⁵, 10⁶) = 14, 16, 19, 27, 29, 31 (V05 decades) and
**D_max(2·10^6) = 32**; the next fresh record j = 2,729,236 (D = 33) sits past the
2·10^6 wall. ⋆ = D(3j) beyond the sieve, by exact big-int walk. The /3 chains are the
engine the socket plan ports as `div3_chain`: 7→21→63→189→567 (D 14→18), 679→2037 (19→20),
5215→15645→…→1267245 (27→32).

## 4 — Chain law D(3j) = D(j)+1

Proof shape (banked `div3_chain`): `u*·3j = 3·(u*·j)` — multiplication by 3 shifts ternary
digits up one row, and `digit_w(3j) = digit_{w−1}(j)`, `3j mod 3^w = 3·(j mod 3^(w−1))`; level w
for 3j is level w−1 for j, and level 0 always survives (digit₀(3j) = 0). Receipts:

- **Exhaustive in-range:** all 666,666 pairs (j, 3j ≤ 2·10^6) — **0 violations**.
- **Champions:** 17/17 verified — 16 read from the sieve, plus the top
  champion's extension by big-int walk: D(3,801,735) = 33 = 32 + 1.
- Dual-engine spot battery: D_direct ≡ D_decim ≡ sieve on the 17 champions + 2,000 consecutive
  + 2,000 randoms (4,017 j, 0 mismatches); banked A19 D-values reproduced (7→14, 679→19,
  5215→27, 1267245→32).

## 5 — Growth fit vs log_{3/2}(j)

- **Champion fit (17 points): D = 0.8958·log_(3/2)(j) +4.31, R² = 0.911,
  max|resid| = 5.39. Tail fit (j ≥ 7, 14 points): D = 0.6944·x +9.13,
  R² = 0.935, max|resid| = 3.21.
- Slope 0.896 (vs 1) with O(1) sawtooth — consistent with V05's decade fit
  D_max = 0.9180·log_(3/2)(J) + 5.20 (J = 10..10¹²); implied survivor-decay base
  1.5^(1/0.896) = **1.5724** vs the exact 2/3-per-row kill rate (base 3/2).
- Mechanism: the (2/3)^w density of survivors makes #{j ≤ J : D ≥ w} ≈ J·(2/3)^w cross 1 at
  w ≈ log_(3/2) J — log_(3/2)(2·10^6) = 35.78 vs D_max = 32.
- m_w/(3/2)^w band over w = 1..32: [0.0240, 2.9372] (V05's
  w = 4..71 band [0.0240, 4.2173] shares the same floor 0.0240 — the flat 7-run at w = 14);
  per-level growth ratios m_w/m_{w−1}: x1 (15 levels), x3 (11 levels), x1.33333 (1 level), x1.75 (1 level), x1.19753 (1 level), x2.01816 (1 level), x1.26855 (1 level).

## Verdict

**PASS.** u\* certified to 100 rows by the fast modular ladder (tight stabilization, dual
engine, `u_70 mod 3^75` rung as instructed); the 2·10^6 decimation sieve reproduces V05's
banked champion table and m_w staircase exactly (17 champions, 32/32 m_w, decades match);
the chain law holds on every champion and exhaustively in-range; the champion ladder rides
log_(3/2)(j) with slope ≈ 0.90 and O(1) sawtooth — the quantitative shadow of the
survivor density (2/3)^w behind the socket's gap law (V14 §B.4).

**Three-line summary for BOSS:**

1. TOP CHAMPION: j = 1,267,245, D = 32 (last of 17 records;
   next record j = 2,729,236, D = 33, is past the 2·10^6 wall).
2. CHAIN LAW D(3j) = D(j)+1: verified 17/17 champions (top one extended
   by big-int walk) + exhaustive 666,666 in-range pairs — 0 violations.
3. GROWTH FIT: D = 0.896·log_(3/2)(j) +4.31 (R² = 0.911, max|resid| = 5.39);
   implied decay base 1.572 vs exact 3/2 — sawtooth O(1) around the log_(3/2) line.
