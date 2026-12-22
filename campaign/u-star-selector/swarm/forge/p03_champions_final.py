#!/usr/bin/env python3
# P03 — CHAMPIONS FINAL (Wave P, Operation 128; V05's compact relaunch).
# (1) u* = log(4)/3 by FAST MODULAR lteCoeff ladder: u_L = (4^(3^L)−1)/3^(L+1);
#     digits of u* = digits of u_L for rows < L+1 (bound TIGHT: v_3(u_L − u_{L−1}) = L exact);
#     the instructed rung u_70 mod 3^75 via pow(4, 3^L, 3^(L+1+K)) big-int; 100 digit rows certified.
# (2) the j-socket champions, j = 1..2·10^6: batch DIGIT-LEVEL DECIMATION sieve
#     (j survives level w ⟺ digit_w(j) + digit_w(u*·(j mod 3^w)) ≢ 2 (mod 3));
#     D(j) = max clean depth = first ternary row of u*·j hitting digit 2; champions = new-record D.
# (3) chain law D(3j) = D(j)+1 — exhaustive in-range + every champion (big-int walk past 2·10^6).
# (4) growth fit of the champion ladder vs log_{3/2}(j).
# Engine: python3 p03_champions_final.py   (writes P03-CHAMPIONS.md; log via tee -> p03_output.txt)
import time, math, json, random
from pathlib import Path
import numpy as np

T0 = time.time()
def ts(): return "[%6.1fs]" % (time.time() - T0)
def t3(n): return 3**n
HERE = Path(__file__).resolve().parent

ROWS = 100          # u* digit rows to certify (rows 0..99)
N    = 2_000_000    # champion scan bound

# ============ [1] u* by fast modular ladder (lteCoeff stabilization) ============
def uL_mod(L, K):
    """u_L = (4^(3^L) − 1)/3^(L+1) mod 3^K — exact big-int.
    pow(4, 3^L, ·) needs the modulus LIFTED by L+1 rows (LTE v_3(4^(3^L)−1) = L+1);
    then exact integer division by 3^(L+1) is valid and reduced mod 3^K."""
    M = t3(L + 1 + K)
    X = pow(4, t3(L), M)
    return ((X - 1) // t3(L + 1)) % t3(K)

# banked rungs: A13 gamma_j = lteCoeff j mod 3^(j+1) (j = 1..8); V05 ladder L = 2..11
assert [uL_mod(j, j + 1) for j in range(1, 9)] == [7, 16, 16, 178, 664, 664, 2851, 2851]
assert [uL_mod(L - 1, L) for L in range(2, 12)] == \
       [7, 16, 16, 178, 664, 664, 2851, 2851, 42217, 101266]
# stabilization is TIGHT: consecutive rungs first diverge exactly at row L
for L in range(1, 60):
    d = (uL_mod(L, L + 2) - uL_mod(L - 1, L + 2)) % t3(L + 2)
    assert d % t3(L) == 0 and d % t3(L + 1) != 0, L

U = uL_mod(100, ROWS + 1)               # u* mod 3^101 (u_100 ≡ u* on rows 0..100)
dig = [(U // t3(w)) % 3 for w in range(ROWS + 1)]
assert dig[:12] == [1, 2, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2]          # banked 121022010212…₃
assert (U % 3, U % 9, U % 27, U % t3(7)) == (1, 7, 16, 664)       # head pins

# the instructed compact rung: u_70 mod 3^75 (71 stable rows, divergence exactly at row 71)
u70 = uL_mod(70, 75)
dig70 = [(u70 // t3(w)) % 3 for w in range(75)]
assert dig70[:71] == dig[:71] and dig70[71] != dig[71]

# dual derivation: V05's banked log-series engine, extended 84 -> 101 rows
def ustar_series(P):
    M = t3(P); t = 0
    for n in range(1, 4 * P):
        m, v = n, 0
        while m % 3 == 0: m //= 3; v += 1
        e = n - 1 - v
        if e >= P: continue
        term = t3(e) * pow(m, -1, M) % M
        t = (t + term) if n % 2 else (t - term)
        t %= M
    return t
assert ustar_series(ROWS + 1) == U

P3 = [t3(i) for i in range(ROWS + 3)]
UM = [U % P3[w + 1] for w in range(ROWS + 2)]
def D_direct(j, W=ROWS):        # first ternary row w of u*·j with digit 2
    for w in range(W + 1):
        if (UM[w] * j % P3[w + 1]) // P3[w] == 2:
            return w
    return W + 1
def D_decim(j, W=ROWS):         # same walk in per-level decimation form (P03's survival law)
    a = 0
    for w in range(W + 1):
        d = (j // P3[w]) % 3
        g = (UM[w] * a % P3[w + 1]) // P3[w]
        if (d + g) % 3 == 2: return w
        a += d * P3[w]
    return W + 1

print(ts(), "[1] u* fast modular ladder: rungs banked (A13 gamma_j; V05 L=2..11); tightness")
print(ts(), "    v_3(u_L − u_{L−1}) = L exact (L = 1..59); u* = 1,7,16,664 (mod 3,9,27,3^7);")
print(ts(), "    first 12 digits 121022010212₃ (banked); LTE ladder == log(4)/3 series at 101 rows")
print(ts(), f"    (dual engine, V05 banked L <= 30); u_70 mod 3^75 = {u70}")
print(ts(), f"    (rows 0..70 = u*; row 71 diverges {dig70[71]} vs {dig[71]} — 'rows < L+1' is TIGHT);")
print(ts(), f"    u_100 mod 3^101 = {U} -> 100 digit rows certified")

# ============ [2] the digit-level decimation sieve, j = 1..2·10^6 ============
assert N < t3(14)                       # digit_w(j) = 0 for all w >= 14 (j < 3^14)
D = np.zeros(N + 1, dtype=np.uint8)     # D[0] unused (j = 0 is the immortal residue)
S = np.arange(1, N + 1, dtype=np.int64)
NW = {}                                 # NW[w] = #{j <= N : D(j) >= w}
for w in range(14):                     # vector levels 0..13: digits of j still vary
    p3w, p3w1 = P3[w], P3[w + 1]; Uw = U % p3w1
    NW[w] = int(S.size)
    assert np.unique(S % p3w).size == 2**w          # residue census |R_w| = 2^w (w <= 13)
    g = ((Uw * (S % p3w)) % p3w1) // p3w             # digit_w(u*·(j mod 3^w))
    bad = (((S // p3w) % 3) + g) % 3 == 2            # death at level w
    D[S[bad]] = w
    S = S[~bad]
alive = [int(v) for v in S]
w = 14
while alive:                             # big-int tail: j < 3^14 => digit_w(j) = 0, r = j
    NW[w] = len(alive)
    p3w, Mw = P3[w], P3[w + 1]; Uw = U % Mw
    nxt = []
    for j in alive:
        if (Uw * j % Mw) // p3w != 2: nxt.append(j)
        else: D[j] = w
    alive = nxt; w += 1
assert not alive and w <= ROWS
Dmax = int(D[1:].max())
Dm = D[1:].astype(np.int16)
assert w == Dmax + 1 and Dmax == 32                       # extinction: all dead by row 32
deep = [(int(i) + 1, int(Dm[i])) for i in np.flatnonzero(Dm >= 30)]
assert int((Dm == 0).sum()) == 666_667                   # j ≡ 2 (mod 3) die at level 0
print(ts(), "[2] decimation sieve: 14 vector levels (w=0..13) + big-int tail (w=14..32);")
print(ts(), "    residue census |R_w| = 2^w exact (w = 0..13); survivors N_w: "
      + ", ".join(f"w{q}:{NW[q]:,}" for q in (0, 7, 13, 14, 20, 26, 30, 31, 32)))
print(ts(), f"    EXTINCTION: every 1 <= j <= 2e6 hits digit 2 in u*·j by row {Dmax} "
      f"(M_∞ ∩ [1, 2·10^6] = ∅); D=0 census 666,667; deep tail D>=30: "
      + ", ".join(f"{j}({d})" for j, d in deep))

# ============ [3] champions, m_w staircase, banked cross-receipts ============
runmax = np.maximum.accumulate(Dm)
prev = np.concatenate((np.array([-1], dtype=runmax.dtype), runmax[:-1]))
champ = [(int(i) + 1, int(Dm[i])) for i in np.flatnonzero(Dm > prev)]
BANKED = [(1, 1), (3, 2), (4, 3), (7, 14), (21, 15), (63, 16), (189, 17), (567, 18),
          (679, 19), (2037, 20), (4111, 22), (5215, 27), (15645, 28), (46935, 29),
          (140805, 30), (422415, 31), (1267245, 32)]
assert champ == BANKED                                   # V05's 1e7 sieve, prefix <= 2e6
mw = {w: int(np.flatnonzero(Dm >= w)[0]) + 1 for w in range(1, Dmax + 1)}
BK_MW = {1: 1, 2: 3, 3: 4, 15: 21, 16: 63, 17: 189, 18: 567, 19: 679, 20: 2037,
         21: 4111, 22: 4111, 28: 15645, 29: 46935, 30: 140805, 31: 422415, 32: 1267245}
for w in range(4, 15): BK_MW[w] = 7
for w in range(23, 28): BK_MW[w] = 5215
assert mw == BK_MW                                       # A19/V05 m_w staircase, 32/32
V05 = json.loads((HERE / "v05_results.json").read_text())
assert all(mw[w] == V05["MW"][str(w)] for w in mw)
assert [(j, V05["champ_D"][str(j)]) for j in V05["champ_vals"] if j <= N] == champ
Ddec = {10**k: int(Dm[:10**k].max()) for k in range(1, 7)}; Ddec[N] = Dmax
assert Ddec == {10: 14, 100: 16, 1000: 19, 10**4: 27, 10**5: 29, 10**6: 31, N: 32}
assert all(Ddec[10**k] == V05["Dmax_sieve"][str(k)] for k in range(1, 7))
next_rec = (V05["MW"]["33"], 33)
print(ts(), f"[3] CHAMPIONS (new-record D): {len(champ)} — " +
      ", ".join(f"{j}({d})" for j, d in champ))
print(ts(), f"    m_w staircase w=1..{Dmax} == A19/V05 banked table (32/32); == v05_results.json;")
print(ts(), "    D_max(10,100,1e3,1e4,1e5,1e6,2e6) = 14,16,19,27,29,31,32 (V05 decades match); "
      f"next record j = {next_rec[0]:,} (D=33) sits past the 2e6 wall")

# ============ [4] chain law D(3j) = D(j) + 1 ============
n3 = N // 3
jj = np.arange(1, n3 + 1)
viol = int(np.count_nonzero(D[3 * jj].astype(np.int16) != D[jj].astype(np.int16) + 1))
assert viol == 0
chain = {}
for j, d in champ:
    j3 = 3 * j
    if j3 <= N: d3, src = int(D[j3]), "sieve"
    else:       d3, src = D_direct(j3), "big-int walk"
    assert d3 == d + 1
    chain[j] = (j3, d3, src)
# spot dual-engine: D_direct == D_decim == sieve
random.seed(128)
spot = [j for j, _ in champ] + list(range(1, 2001)) + [random.randrange(1, N + 1) for _ in range(2000)]
assert all(D_direct(j) == int(D[j]) for j in spot)
assert all(D_direct(j) == D_decim(j) for j in spot)
assert D_direct(7) == 14 and D_direct(679) == 19 and D_direct(5215) == 27 and D_direct(1267245) == 32
print(ts(), f"[4] chain law D(3j)=D(j)+1: {n3:,} in-range pairs, 0 violations; champions "
      f"{len(champ)}/{len(champ)}")
print(ts(), f"    ({sum(1 for v in chain.values() if v[2]=='sieve')} in-sieve + "
      f"{sum(1 for v in chain.values() if v[2]!='sieve')} big-int: 1267245 -> 3801735, "
      f"D={chain[1267245][1]}); D_direct == D_decim == sieve on 4017 spot j (0 mismatches)")

# ============ [5] growth fit vs log_{3/2}(j) ============
def linfit(xs, ys):
    A = np.vstack([np.asarray(xs, float), np.ones(len(xs))]).T
    (a, b), *_ = np.linalg.lstsq(A, np.asarray(ys, float), rcond=None)
    pred = a * np.asarray(xs, float) + b
    rmax = float(np.max(np.abs(np.asarray(ys, float) - pred)))
    ssr = float(((np.asarray(ys, float) - pred) ** 2).sum())
    sst = float(((np.asarray(ys, float) - np.mean(ys)) ** 2).sum())
    return float(a), float(b), 1 - ssr / sst, rmax
xs = [math.log(j) / math.log(1.5) for j, _ in champ]
ys = [d for _, d in champ]
a, b, r2, rmax = linfit(xs, ys)
rho = 1.5 ** (1 / a)
tail = [(j, d) for j, d in champ if j >= 7]
a2, b2, r22, rmax2 = linfit([math.log(j) / math.log(1.5) for j, _ in tail],
                            [d for _, d in tail])
cw = {w: mw[w] / 1.5 ** w for w in range(1, Dmax + 1)}
rat = {}
for w in range(2, Dmax + 1):
    rat.setdefault(round(mw[w] / mw[w - 1], 5), []).append(w)
print(ts(), f"[5] growth fit (17 champions): D = {a:.4f}·log_(3/2)(j) {b:+.2f}; "
      f"R² = {r2:.3f}; max|resid| = {rmax:.2f}")
print(ts(), f"    (j >= 7 only: D = {a2:.4f}·x {b2:+.2f}, R² = {r22:.3f}, "
      f"max|resid| = {rmax2:.2f}); slope {a:.3f} vs 1 and vs V05 decade fit 0.918;")
print(ts(), f"    implied survivor-decay base 1.5^(1/{a:.3f}) = {rho:.4f} vs 3/2;")
print(ts(), f"    m_w/(3/2)^w band w=1..{Dmax}: [{min(cw.values()):.4f}, {max(cw.values()):.4f}] "
      f"(sawtooth: x1-runs, x3-chain steps); ratios: "
      + ", ".join(f"x{r:g}:{len(ws)}" for r, ws in sorted(rat.items(), key=lambda kv: -len(kv[1]))))

# ============ [6] write P03-CHAMPIONS.md ============
def tri(j):
    s = ""
    while j: s = str(j % 3) + s; j //= 3
    return s or "0"
def fact3(j):
    t = 0
    while j % 3 == 0: j //= 3; t += 1
    return t, j
L = []
L.append("# P03-CHAMPIONS.md — The j-Socket Champion Table, Final (Wave P; V05's compact relaunch, Operation 128)")
L.append("")
L.append("**Scope.** V05's champion extension, compact relaunch: (1) u\\* = log(4)/3 by the")
L.append("**fast modular lteCoeff ladder** `u_L = (4^(3^L)−1)/3^(L+1)` (stabilization: digits of")
L.append("u\\* = digits of u_L for rows < L+1) — the instructed rung `u_70 mod 3^75` via big-int")
L.append("`pow(4, 3^L, ·)`, and 100 digit rows; (2) the **j-socket champions** j ≤ 2·10^6, batched")
L.append("by **digit-level decimation** — j survives level w ⟺ `digit_w(j) + digit_w(u*·(j mod 3^w))")
L.append("≢ 2 (mod 3)` — max clean depth D(j) per j, champions = new-record D; (3) the chain law")
L.append("`D(3j) = D(j)+1` on the champions; (4) the growth fit vs `log_{3/2}(j)`.")
L.append("**Engine:** `swarm/forge/p03_champions_final.py` (exact big-int + numpy; log `p03_output.txt`).")
L.append("**Sources:** V05 (`v05_champions.py`, `v05_results.json`), A19 (m_w 1..61), V14 §0/B.4.")
L.append("")
L.append("## 1 — u\\* by fast modular ladder (lteCoeff stabilization), 100 rows")
L.append("")
L.append(f"- `u_L = (4^(3^L)−1)/3^(L+1)` mod `3^K` computed exactly by `pow(4, 3^L, 3^(L+1+K))` with the")
L.append("  modulus **lifted by L+1 rows** (LTE: v₃(4^(3^L)−1) = L+1), then exact division by `3^(L+1)`.")
L.append("- Stabilization **tight**: `v₃(u_L − u_{L−1}) = L` exact (L = 1..59 checked) — rungs first")
L.append("  diverge exactly at row L, so **u_70 carries u\\* on rows 0..70 (71 rows) and row 71 is already")
L.append(f"  unstable**: `u_70 mod 3^75 = {u70}`, whose row 71 is {dig70[71]} while u\\* row 71 = {dig[71]}.")
L.append(f"- 100 rows via `u_100 mod 3^101 = {U}` (u\\* mod 3^101); head pins")
L.append("  u\\* ≡ 1, 7, 16, 664 (mod 3, 9, 27, 3^7); first 12 digits `121022010212…₃` (banked).")
L.append("- **Dual engine:** the LTE ladder == V05's log-series `log(4)/3 = Σ(−1)^(n+1) 3^(n−1)/n`")
L.append("  at all 101 rows (V05 banked L ≤ 30); banked rung lists [7,16,16,178,664,664,2851,2851]")
L.append("  (A13) and [7,16,16,178,664,664,2851,2851,42217,101266] (V05) reproduced.")
L.append("")
L.append("The 100 ternary digit rows of u\\* (row w = coefficient of 3^w):")
L.append("")
L.append("```")
for r in range(10):
    L.append(f"rows {10*r:3d}–{10*r+9:3d}: " + " ".join(str(dig[i]) for i in range(10*r, 10*r+10)))
L.append("```")
L.append("")
L.append("## 2 — The digit-level decimation sieve (j = 1..2·10^6)")
L.append("")
L.append(f"- 14 vector levels (w = 0..13, digits of j still varying) then the big-int tail (w ≥ 14:")
L.append("  j < 3^14 so `digit_w(j) = 0` and `j mod 3^w = j`); D(j) recorded at each j's death level.")
L.append("- **Residue census:** the survivor-prefix sets satisfy |R_w| = 2^w exactly (w = 0..13) —")
L.append("  among every three children exactly one is killed at each row (the `t* = (2−d) mod 3` law).")
L.append("- **Survivor curve** N_w = #{j ≤ 2·10^6 : D(j) ≥ w} ≈ N·(2/3)^w: "
          + ", ".join(f"N_{q} = {NW[q]:,}" for q in (14, 20, 26, 30, 31, 32))
          + " — then N_33 = 0 (extinction).")
L.append(f"- **Extinction:** every 1 ≤ j ≤ 2·10^6 hits a ternary digit 2 in u\\*·j by **row {Dmax}** —")
L.append("  M_∞ ∩ [1, 2·10^6] = ∅ (the socket's 2·10^6-scale extinction receipt).")
L.append(f"- D(j) = 0 census: **666,667** (exactly the j ≡ 2 mod 3 — death at level 0). Deep tail")
L.append("  D ≥ 30: " + ", ".join(f"{j:,} (D={d})" for j, d in deep) + " —")
L.append("  the 3^t·5215 chain holds the records; the four fresh riders past 10^6 merely tie them.")
L.append("")
L.append("## 3 — THE CHAMPION TABLE (records of D; = the m_w staircase of the socket)")
L.append("")
L.append("| # | j | D(j) | j (base 3) | form | holds m_w | log_{3/2} j | D − log_{3/2} j | D(3j) |")
L.append("|--:|--:|--:|:--|:--|:--|--:|--:|--:|")
for k, (j, d) in enumerate(champ, 1):
    t, s = fact3(j)
    form = "FRESH" if t == 0 else f"3^{t}·{s}"
    wlo = min(w for w in mw if mw[w] == j); whi = max(w for w in mw if mw[w] == j)
    wr = f"w = {wlo}" if wlo == whi else f"w = {wlo}..{whi}"
    x = math.log(j) / math.log(1.5)
    j3, d3, src = chain[j]
    L.append(f"| {k} | {j:,} | {d} | {tri(j)} | {form} | {wr} | {x:.2f} | {d - x:+.2f} | "
             f"{d3}{' ⋆' if src != 'sieve' else ''} |")
L.append("")
L.append(f"All {len(champ)} champions == V05's banked 1e7-sieve prefix ≤ 2·10^6 (17/17); the m_w")
L.append(f"staircase w = 1..{Dmax} == the A19/V05 table (32/32) and `v05_results.json` byte-for-byte;")
L.append("D_max(10, 100, 10³, 10⁴, 10⁵, 10⁶) = 14, 16, 19, 27, 29, 31 (V05 decades) and")
L.append(f"**D_max(2·10^6) = {Dmax}**; the next fresh record j = {next_rec[0]:,} (D = 33) sits past the")
L.append("2·10^6 wall. ⋆ = D(3j) beyond the sieve, by exact big-int walk. The /3 chains are the")
L.append("engine the socket plan ports as `div3_chain`: 7→21→63→189→567 (D 14→18), 679→2037 (19→20),")
L.append("5215→15645→…→1267245 (27→32).")
L.append("")
L.append("## 4 — Chain law D(3j) = D(j)+1")
L.append("")
L.append("Proof shape (banked `div3_chain`): `u*·3j = 3·(u*·j)` — multiplication by 3 shifts ternary")
L.append("digits up one row, and `digit_w(3j) = digit_{w−1}(j)`, `3j mod 3^w = 3·(j mod 3^(w−1))`; level w")
L.append("for 3j is level w−1 for j, and level 0 always survives (digit₀(3j) = 0). Receipts:")
L.append("")
L.append(f"- **Exhaustive in-range:** all {n3:,} pairs (j, 3j ≤ 2·10^6) — **0 violations**.")
L.append(f"- **Champions:** {len(champ)}/{len(champ)} verified — 16 read from the sieve, plus the top")
L.append(f"  champion's extension by big-int walk: D({chain[1267245][0]:,}) = {chain[1267245][1]} = 32 + 1.")
L.append("- Dual-engine spot battery: D_direct ≡ D_decim ≡ sieve on the 17 champions + 2,000 consecutive")
L.append("  + 2,000 randoms (4,017 j, 0 mismatches); banked A19 D-values reproduced (7→14, 679→19,")
L.append("  5215→27, 1267245→32).")
L.append("")
L.append("## 5 — Growth fit vs log_{3/2}(j)")
L.append("")
L.append(f"- **Champion fit (17 points): D = {a:.4f}·log_(3/2)(j) {b:+.2f}, R² = {r2:.3f},")
L.append(f"  max|resid| = {rmax:.2f}. Tail fit (j ≥ 7, 14 points): D = {a2:.4f}·x {b2:+.2f},")
L.append(f"  R² = {r22:.3f}, max|resid| = {rmax2:.2f}.")
L.append(f"- Slope {a:.3f} (vs 1) with O(1) sawtooth — consistent with V05's decade fit")
L.append(f"  D_max = 0.9180·log_(3/2)(J) + 5.20 (J = 10..10¹²); implied survivor-decay base")
L.append(f"  1.5^(1/{a:.3f}) = **{rho:.4f}** vs the exact 2/3-per-row kill rate (base 3/2).")
L.append("- Mechanism: the (2/3)^w density of survivors makes #{j ≤ J : D ≥ w} ≈ J·(2/3)^w cross 1 at")
L.append(f"  w ≈ log_(3/2) J — log_(3/2)(2·10^6) = {math.log(N)/math.log(1.5):.2f} vs D_max = {Dmax}.")
L.append(f"- m_w/(3/2)^w band over w = 1..{Dmax}: [{min(cw.values()):.4f}, {max(cw.values()):.4f}] (V05's")
L.append("  w = 4..71 band [0.0240, 4.2173] shares the same floor 0.0240 — the flat 7-run at w = 14);")
L.append("  per-level growth ratios m_w/m_{w−1}: "
          + ", ".join(f"x{r:g} ({len(ws)} level{'s' if len(ws) > 1 else ''})" for r, ws in
                      sorted(rat.items(), key=lambda kv: -len(kv[1]))) + ".")
L.append("")
L.append("## Verdict")
L.append("")
L.append(f"**PASS.** u\\* certified to 100 rows by the fast modular ladder (tight stabilization, dual")
L.append(f"engine, `u_70 mod 3^75` rung as instructed); the 2·10^6 decimation sieve reproduces V05's")
L.append(f"banked champion table and m_w staircase exactly (17 champions, 32/32 m_w, decades match);")
L.append(f"the chain law holds on every champion and exhaustively in-range; the champion ladder rides")
L.append(f"log_(3/2)(j) with slope ≈ {a:.2f} and O(1) sawtooth — the quantitative shadow of the")
L.append("survivor density (2/3)^w behind the socket's gap law (V14 §B.4).")
L.append("")
L.append("**Three-line summary for BOSS:**")
L.append("")
L.append(f"1. TOP CHAMPION: j = {champ[-1][0]:,}, D = {champ[-1][1]} (last of {len(champ)} records;")
L.append(f"   next record j = {next_rec[0]:,}, D = 33, is past the 2·10^6 wall).")
L.append(f"2. CHAIN LAW D(3j) = D(j)+1: verified {len(champ)}/{len(champ)} champions (top one extended")
L.append(f"   by big-int walk) + exhaustive {n3:,} in-range pairs — 0 violations.")
L.append(f"3. GROWTH FIT: D = {a:.3f}·log_(3/2)(j) {b:+.2f} (R² = {r2:.3f}, max|resid| = {rmax:.2f});")
L.append(f"   implied decay base {rho:.3f} vs exact 3/2 — sawtooth O(1) around the log_(3/2) line.")
L.append("")
(HERE / "P03-CHAMPIONS.md").write_text("\n".join(L))
print(ts(), "[6] wrote P03-CHAMPIONS.md")
print()
print("P03 THREE-LINE SUMMARY:")
print(f"1. TOP CHAMPION: j = {champ[-1][0]:,}, D = {champ[-1][1]} "
      f"(last of {len(champ)} records; next record j = {next_rec[0]:,} (D=33) is past the 2e6 wall)")
print(f"2. CHAIN LAW D(3j)=D(j)+1: verified on all {len(champ)} champions "
      f"(16 in-sieve + 1267245 -> 3801735 by big-int walk) and exhaustively on {n3:,} in-range pairs - 0 violations")
print(f"3. GROWTH FIT: D = {a:.3f}*log_(3/2)(j) {b:+.2f}, R^2 = {r2:.3f}, max|resid| = {rmax:.2f}; "
      f"implied survivor-decay base {rho:.3f} vs exact 3/2")
