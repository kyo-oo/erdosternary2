#!/usr/bin/env python3
# K20 — THE RECORD PROCESS: full sweep N=1..10^7, div3-chains, record-time law, three-law check
import math, time, bisect
t0 = time.time()

# ---------- u* ladder (DOSSIER §1, exact) ----------
PREC = 74; M = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * pow(k2, -1, M) % M
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M; k += 1
ustar = L4 // 3
assert ustar % 3 == 1 and ustar % 9 == 7 and ustar % 2187 == 664

KMAX = 68; PM = 3**KMAX; U = ustar % PM
def Dd(j):                      # direct depth: leading {0,1}-digits of j*u* (LSB first)
    x = j * U % PM; w = 0
    while w < KMAX and x % 3 != 2: x //= 3; w += 1
    return w

# banked M04/A19 champions + deep cores (cross-engine check)
BANKED = [(1,1),(3,2),(4,3),(12,4),(36,5),(22,6),(43,7),(129,8),(387,9),(346,10),(1038,11),
          (817,12),(265,13),(7,14),(21,15),(63,16),(189,17),(567,18),(679,19),(2037,20),
          (6111,21),(4111,22),(12333,23),(36999,24),(10363,25),(31089,26),(5215,27),
          (15645,28),(46935,29),(140805,30),(422415,31),(1267245,32),(2729236,33),
          (6691891,34),(20075673,35),(19888069,36),(7184974,37),(21554922,38),(64664766,39),
          (96695554,40),(218748415,41),(34214011,42),(102642033,43),(307926099,44),
          (3495775,45),(10487325,46),(31461975,47),(94385925,48),(283157775,49),
          (849473325,50),(1515312610,57),(4545937830,58),(68728276381,61)]
bad = [(j, w, Dd(j)) for j, w in BANKED if Dd(j) != w]
print("[banked table: D_direct matches ALL]" if not bad else ("MISMATCH", bad))

# ---------- generic sieve: rows[w-1] = (w, |S_w|, min S_w) over j in [1,N] ----------
def sieve_rows(N, maxw=60):
    S = [j for j in range(1, N + 1) if j % 3 != 2]      # S_1 (u* = 1 mod 3)
    w = 1; rows = []
    while S and w < maxw:
        rows.append((w, len(S), S[0]))
        P = 3**(w + 1); u2 = ustar % P; lim = 2 * 3**w  # digit_w in {0,1} <=> j*u* mod 3^{w+1} < 2*3^w
        S = [j for j in S if j * u2 % P < lim]
        w += 1
    return rows

# ---------- MAIN SIEVE N = 10^7 (keeps decade counts + exact-depth champions) ----------
N = 10**7
DECS = [10**d for d in range(8)]
S = [j for j in range(1, N + 1) if j % 3 != 2]
w = 1; rows = []; chd = {}
while S and w < 60:
    rows.append((w, len(S), S[0], [bisect.bisect_right(S, d) for d in DECS]))
    P = 3**(w + 1); u2 = ustar % P; lim = 2 * 3**w
    T = [j for j in S if j * u2 % P < lim]
    if len(S) <= 300000:                                  # two-pointer: first j in S \ T  (chD[w])
        it = iter(T); b = next(it, None); fd = None
        for a in S:
            if b is None or a < b: fd = a; break
            if a == b: b = next(it, None)
        chd[w] = fd
    S = T; w += 1
print("[main sieve 1e7 done] levels=%d  Dmax(1e7)=%d  t=%.1f" % (len(rows), rows[-1][0], time.time()-t0))

# mini sieve for chD[w], w<=9 (chD small there)
mini = sieve_rows(2 * 10**6)
for ww in range(1, 10): chd[ww] = next((c for _, _, c in mini if _ == ww), None)
# cross-check overlap w=10.. with mini
for ww, l, c in mini:
    if ww in chd and chd[ww] is not None and c is not None and ww >= 10 and c != chd[ww]:
        print("chD DISAGREE w=%d mini=%d main=%s" % (ww, c, chd[ww]))

cmap = {r[0]: r[2] for r in rows}; szmap = {r[0]: r[1] for r in rows}; decmap = {r[0]: r[3] for r in rows}
Dmax = rows[-1][0]
assert all(cmap[w] <= cmap[w+1] for w in range(1, Dmax))

# ---------- record setters (value, holder=time, block) ----------
setters = []
for w in range(1, Dmax + 1):
    if setters and setters[-1][0] == cmap[w]: setters[-1][2] = w
    else: setters.append([cmap[w], w, w])
for j, lo, hi in setters:
    assert Dd(j) == hi, (j, hi, Dd(j))      # block top = D(j): record value check
    k = 0; core = j
    while core % 3 == 0: core //= 3; k += 1
    assert Dd(j) == Dd(core) + k            # div3-chain law on every setter
print("[setters verified: D(3^k*core)=D(core)+k on all %d setters]" % len(setters))

print("\n=== RECORD HISTORY (value w, holder j=time, type) ===")
for j, lo, hi in setters:
    k = 0; core = j
    while core % 3 == 0: core //= 3; k += 1
    typ = "PRIM" if k == 0 else "3^%d*%d" % (k, core)
    print("w=%-3d j=%-9d block=[%d,%d] %s" % (hi, j, lo, hi, typ))
prims = [s for s in setters if s[0] % 3 != 0]
print("total records=%d  primitives=%d  chain-riders=%d" % (len(setters), len(prims), len(setters)-len(prims)))

print("\n=== DECADE TABLE ===")
print("N      Dmax  holder      #rec  #prim   log_1.5(N)  slack")
for d in range(8):
    X = 10**d
    dm = max(w for w in cmap if cmap[w] <= X)
    nr = sum(1 for s in setters if s[0] <= X); np_ = sum(1 for s in prims if s[0] <= X)
    print("10^%-2d  %-4d  %-10d  %-4d  %-5d  %-9.2f  %+.2f" % (d, dm, cmap[dm], nr, np_, d*math.log(10)/math.log(1.5), dm - d*math.log(10)/math.log(1.5)))

print("\n=== CENSUS (law 1): |S_w| vs N*(2/3)^w, N=10^7 ===")
for w in [1,2,3,4,5,6,8,10,12,14,16,18,20]:
    exp = N * (2/3)**w
    print("w=%-3d |S|=%-9d exp=%-12.1f ratio=%.4f" % (w, szmap[w], exp, szmap[w]/exp))
print("decade census ratios |S_w cap 10^d| / (10^d (2/3)^w):")
for w in [4, 8, 12, 16]:
    print("  w=%-3d " % w + "  ".join("d%d:%.3f" % (d, decmap[w][d]/(10**d*(2/3)**w)) for d in range(3, 8)))

print("\n=== exact/=>= census identities (arithmetic core) ===")
for L in range(1, 14):
    r = sieve_rows(3**L - 1, maxw=L+2)
    got = r[L-1][1] if len(r) >= L else 0
    assert got == 2**L - 1, (L, got)
print(">=-census #{1<=j<3^L: D>=L} = 2^L - 1 verified L=1..13 (banked 2^L incl. j=0)")
for W in range(1, 8):
    r = sieve_rows(3**(W+1) - 1, maxw=W+3)
    a = r[W-1][1] if len(r) >= W else 0
    b = r[W][1] if len(r) >= W+1 else 0
    assert a - b == 2**W, (W, a, b)
print("=-census  #{1<=j<3^(W+1): D=W} = 2^W verified W=1..7  (density 2^W/3^(W+1) = (2/3)^W/3)")

print("\n=== RECORD-TIME LAW (joint law (w, N_w)); N_w = chR[w] = m_w ===")
def ols(xs, ys):
    n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
    sxx = sum((x-mx)**2 for x in xs); sxy = sum((x-mx)*(y-my) for x, y in zip(xs, ys))
    b = sxy/sxx; a = my - b*mx
    e = [y - a - b*x for x, y in zip(xs, ys)]
    sse = sum(v*v for v in e); sst = sum((y-my)**2 for y in ys)
    sig = (sse/(n-2))**.5
    return b, a, 1 - sse/sst, sig, sig/sxx**.5
ws = list(range(1, Dmax+1)); ys = [math.log(cmap[w]) for w in ws]
b, a, R2, sig, seb = ols(ws, ys)
print("ln N_w = a + b*w, w=1..%d: b=%.4f +- %.4f  CI[%.4f,%.4f]  ln(3/2)=%.4f %s" %
      (Dmax, b, seb, b-1.96*seb, b+1.96*seb, math.log(1.5), "OK" if b-1.96*seb <= math.log(1.5) <= b+1.96*seb else "OUT"))
print("  c = e^a = %.3f   R2=%.3f  resid sigma=%.3f  (x%.2f lognormal scatter)" % (math.exp(a), R2, sig, math.exp(sig)))
rat = [cmap[w]/1.5**w for w in ws]
rat.sort()
print("  N_w/(3/2)^w: min=%.4f  q1=%.3f  median=%.3f  q3=%.3f  max=%.2f" % (rat[0], rat[len(rat)//4], rat[len(rat)//2], rat[3*len(rat)//4], rat[-1]))
gr = [cmap[w+1]/cmap[w] for w in range(1, Dmax)]
print("  per-level growth N_(w+1)/N_w: min=%.2f max=%.2f  geo-mean(w=2..%d)=%.3f  [ln(3/2)=>1.500]" %
      (min(gr), max(gr), Dmax, math.exp(sum(math.log(g) for g in gr)/len(gr))))
b2, a2, R22, sig2, seb2 = ols(ws[19:], ys[19:])
print("  tail fit w=20..%d: b=%.4f CI[%.4f,%.4f]  c=e^a=%.3f" % (Dmax, b2, b2-1.96*seb2, b2+1.96*seb2, math.exp(a2)))
b3, a3, R23, sig3, seb3 = ols(ys, ws)
print("  log-log value~time: w = %.3f*ln(N_w) + %.2f   [1/ln(3/2) = %.4f]" % (b3, a3, 1/math.log(1.5)))

print("\n=== CHAMPIONS chD (=-face) vs 3*(3/2)^W (census-inversion const 3) ===")
cw = sorted(w for w in chd if chd[w] is not None and w <= 37)
rr = [chd[w]/1.5**w for w in cw]; rr.sort()
print("chD[w] defined w<=37 (+45): median chD/(3/2)^w = %.3f  range [%.3f, %.2f]" % (rr[len(rr)//2], rr[0], rr[-1]))
print("  median chD/(3*(3/2)^w) = %.3f  (chain-cap min-deform pulls below 1)" % (rr[len(rr)//2]/3))
by = [math.log(chd[w]) for w in cw]; bx = cw
b4, a4, R24, sig4, seb4 = ols(bx, by)
print("  ln chD vs w (w<=%d, excl 45): slope=%.4f CI[%.4f,%.4f]  [M04 banked 0.524+-0.027 w=14..45]" % (cw[-1], b4, b4-1.96*seb4, b4+1.96*seb4))
mis = [(w, chd[w], dict((j, ww) for ww, j in [(v, k) for k, v in chd.items()]).get(w)) for w in cw if False]
BK = dict(BANKED)
diffs = [(w, chd[w], BK.get(w)) for w in chd if chd[w] is not None and BK.get(w) not in (None, chd[w]) and chd[w] <= 10**7]
print("  chD vs M04 banked (where <=1e7): %s" % ("ALL MATCH" if not diffs else diffs))
none_lv = [w for w in range(1, 46) if chd.get(w) is None and BK.get(w, 10**8) <= 10**7]
print("  levels with chD>1e7 (desert check): %s" % [w for w in range(1, 46) if chd.get(w) is None])

print("\n=== deep cores / chain extension (D_direct, no range limit) ===")
for core, v0 in [(3495775, 45), (1515312610, 57), (4545937830, 58), (68728276381, 61)]:
    ks = [(k, Dd(core*3**k)) for k in range(0, 7 if core*3**6 < 3*10**10 else 3)]
    ok = all(d == v0 + k for k, d in ks)
    print("core %d: D(3^k*core) = %s  law D=%d+k: %s" % (core, [d for _, d in ks], v0, "OK" if ok else "FAIL"))

print("\n=== records vs iid-record theory ===")
print("#records(1e7)=%d  vs H_N = ln N + gamma = %.1f   #primitives=%d  mean chain length=%.2f" %
      (len(setters), math.log(10**7) + 0.5772, len(prims), len(setters)/len(prims)))
print("t=%.1f s" % (time.time()-t0))
