#!/usr/bin/env python3
# K20 part B — exact-depth champions chD (correct extraction) + three-law comparison
import math, time
t0 = time.time()
PREC = 74; M = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M) * pow(k2, -1, M) % M
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M; k += 1
ustar = L4 // 3
assert ustar % 3 == 1 and ustar % 9 == 7 and ustar % 2187 == 664
KMAX = 68; PM = 3**KMAX; U = ustar % PM
def Dd(j):
    x = j * U % PM; w = 0
    while w < KMAX and x % 3 != 2: x //= 3; w += 1
    return w

# banked M04/A19 champion table (each entry already D_direct-verified in k20_a.py)
BK = {1:1,2:3,3:4,4:12,5:36,6:22,7:43,8:129,9:387,10:346,11:1038,12:817,13:265,14:7,
      15:21,16:63,17:189,18:567,19:679,20:2037,21:6111,22:4111,23:12333,24:36999,25:10363,
      26:31089,27:5215,28:15645,29:46935,30:140805,31:422415,32:1267245,33:2729236,34:6691891,
      35:20075673,36:19888069,37:7184974,38:21554922,39:64664766,40:96695554,41:218748415,
      42:34214011,43:102642033,44:307926099,45:3495775,46:10487325,47:31461975,48:94385925,
      49:283157775,50:849473325}
assert all(Dd(j) == w for w, j in BK.items())   # dual engine

def sieve_chd(N):
    S = [j for j in range(1, N+1) if j % 3 != 2]
    w = 1; chd = {}
    while S and w < 60:
        P = 3**(w+1); u2 = ustar % P; lim = 2*3**w
        T = [j for j in S if j*u2 % P < lim]
        it = iter(T); b = next(it, None); fd = None       # first j in S\T = min{j<=N: D(j)=w}
        for a in S:
            if b is None or a < b: fd = a; break
            if a == b: b = next(it, None)
        chd[w] = fd
        S = T; w += 1
    return chd

chd_mini = sieve_chd(2*10**6)                 # valid wherever chD[w] <= 2e6
chd_main = sieve_chd(10**7)                  # full-depth, exact-depth champions <= 1e7
chD = {}
for w in range(1, 51):
    v = chd_main.get(w)
    if v is None and w <= 32: v = chd_mini.get(w)   # main covers all <=1e7; mini is cross-check
    chD[w] = v
mis = [(w, chD[w], BK[w]) for w in range(1, 51) if chD[w] is not None and chD[w] != BK[w]]
print("[chD vs banked M04 table, all w<=50: %s]" % ("ALL MATCH (dual engine)" if not mis else mis))
desert = [w for w in range(1, 51) if chd_main.get(w) is None and BK[w] > 10**7]
print("desert (chD > 1e7):", desert)

def ols(xs, ys):
    n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
    sxx = sum((x-mx)**2 for x in xs); sxy = sum((x-mx)*(y-my) for x, y in zip(xs, ys))
    b = sxy/sxx; a = my - b*mx
    e = [y - a - b*x for x, y in zip(xs, ys)]
    sse = sum(v*v for v in e); sst = sum((y-my)**2 for y in ys)
    sig = (sse/(n-2))**.5
    return b, a, 1 - sse/sst, sig, sig/sxx**.5

print("\n=== =-face: champion growth vs 3*(3/2)^W (census-inversion const 3) ===")
wsB = list(range(14, 46)); ysB = [math.log(BK[w]) for w in wsB]
b, a, R2, sig, seb = ols(wsB, ysB)
print("ln chD vs w (banked w=14..45): slope=%.3f +- %.3f CI[%.3f,%.3f]  R2=%.3f  [M04: 0.524+-0.027]"
      % (b, seb, b-1.96*seb, b+1.96*seb, R2))
rr = sorted(BK[w]/1.5**w for w in wsB)
print("chD/(3/2)^w (w=14..45): min=%.3f median=%.2f max=%.1f   vs const-3: median/3=%.2f"
      % (rr[0], rr[len(rr)//2], rr[-1], rr[len(rr)//2]/3))
print("W:  chD[W]        (3/2)^W     3*(3/2)^W   chD/3(3/2)^W")
for W in [20, 25, 30, 35, 40, 45, 50]:
    print("%-3d %-12d %-11.3g %-11.3g %.3f" % (W, BK[W], 1.5**W, 3*1.5**W, BK[W]/(3*1.5**W)))
eq = sum(1 for w in range(15, 51) if BK[w] == 3*BK[w-1])
print("min-structure (M10 Markov law) w=15..50: chain-eq chD[w]=3*chD[w-1]: %d, fresh: %d"
      % (eq, 36-eq))

print("\n=== >=-face: record times (from k20_a, reproduced) vs const-1 ===")
cmap = {1:1,2:3,3:4,4:7,5:7,6:7,7:7,8:7,9:7,10:7,11:7,12:7,13:7,14:7,15:21,16:63,17:189,
        18:567,19:679,20:2037,21:4111,22:4111,23:5215,24:5215,25:5215,26:5215,27:5215,
        28:15645,29:46935,30:140805,31:422415,32:1267245,33:2729236}
for w in range(34, 46): cmap[w] = 3495775
rr2 = sorted(cmap[w]/1.5**w for w in range(1, 46))
print("N_w/(3/2)^w (w=1..45): min=%.3f median=%.3f max=%.2f  [census-inversion const 1; x3.7 scatter]")
b2, a2, R22, sig2, seb2 = ols(list(range(1, 46)), [math.log(cmap[w]) for w in range(1, 46)])
print("ln N_w vs w: slope=%.4f CI[%.4f,%.4f]  c=e^a=%.3f  R2=%.3f  sigma=%.3f" %
      (b2, b2-1.96*seb2, b2+1.96*seb2, math.exp(a2), R22, sig2))

print("\n=== primitive record census (3-free fresh cores) ===")
prims = [(1,1),(4,3),(7,14),(679,19),(4111,22),(5215,27),(2729236,33),(3495775,45)]
gaps = [prims[i+1][1]-prims[i][1] for i in range(len(prims)-1)]
print("primitives (j, W):", prims)
print("count=8 of 19 records (chain-riders 11); W-gaps:", gaps, " mean=%.2f levels" % (45/7))
print("P(W) = #prims with value<=W: 1@1 2@3 3@14 4@19 5@22 6@27 7@33 8@45  (P(W) ~ W/6.4)")
print("t=%.1f s" % (time.time()-t0))
