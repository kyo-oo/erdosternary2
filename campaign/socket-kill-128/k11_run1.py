#!/usr/bin/env python3
# K11 — THE Z2 CALIBRATION LAB, RUN 1 (Operation SK-128, wave K, Lane 4)
# Carriers: (a) champion clean residues w=4..12; (b) 9^j exp face (LTE); (c) IFS fixed-point riders.
import time, math
from fractions import Fraction
from math import lcm

t0 = time.time()
def v2(x):
    x = abs(int(x))
    return 10**9 if x == 0 else (x & -x).bit_length() - 1
def log2i(x):
    x = abs(int(x))
    if x == 0: return -1e9
    bl = x.bit_length()
    if bl <= 62: return math.log2(x)
    top = x >> (bl - 64)
    return (bl - 64) + math.log2(top)

# ============ 1. soul: u2 = log2(9)/8 in Z_2, to 2^120+ ============
W = 132; M = 1 << W
L9 = 0; k = 1
while 3*k - v2(k) < W + 2:
    v = v2(k); kod = k >> v          # factor 2s out of k (DOSSIER ladder style)
    t = pow(2, 3*k - v, M) * pow(kod, -1, M) % M
    if k % 2 == 0: t = (-t) % M
    L9 = (L9 + t) % M; k += 1
u2 = L9 // 8                      # exact division: v2(log2(9))=3, u2 odd unit; u2 mod 2^129
assert L9 % 8 == 0 and (u2 % 2 == 1)
uinv = pow(u2, -1, M)
digs = [(u2 >> (2*i)) & 3 for i in range(30)]
print("R-u2: u2 mod 16 =", u2 % 16, "(M15 R3 says 13)")
print("R-u2: digits LSB:", ''.join(map(str, digs)))
print("R-u2: match M15 stream:", digs[:29] == [1,3,3,0,2,2,3,2,0,1,2,2,0,2,0,3,0,2,3,2,2,3,1,3,1,0,3,2,2])
print("R-u2: u2 odd (unit):", u2 % 2 == 1)

# ============ 2. census |M_{2,d}| = 2^d ============
S = [0]; cens = {}
for d in range(1, 13):
    m = 4**d; ui = uinv % m
    S = sorted({(4*x) % m for x in S} | {(ui + 4*x) % m for x in S})
    cens[d] = len(S)
print("R-census: |M2,d| = 2^d for d=1..12:", all(cens[d] == 2**d for d in cens), cens)

# ============ 3. champions (first j reaching level w), j <= 10^6 ============
N = 10**6
u40 = int(u2 % (1 << 40))
try:
    import numpy as np
    jj = np.arange(1, N+1, dtype=np.int64)
    cur = jj * u40
    alive = np.ones(N, dtype=bool)
    champ = {}
    for w in range(1, 21):
        dig = (cur % np.int64(1 << (2*w))) >> (2*(w-1)) & 3
        alive &= (dig <= 1)
        if alive.any(): champ[w] = int(np.argmax(alive)) + 1
except Exception:
    champ = {}; alive = list(range(1, N+1))
    for w in range(1, 21):
        sh = 2*(w-1)
        alive = [j for j in alive if (((u40*j) >> sh) & 3) <= 1]
        if alive: champ[w] = alive[0]
print("R-champ:", {w: champ.get(w) for w in range(1, 20)})
print("R-champ: 486740@19 ok:", champ.get(19) == 486740, "| 121685@18:", champ.get(18) == 121685)

# ============ helpers: Vandermonde ledger ============
def vdm(ps):
    n = len(ps); v = 0; L = 0.0; oddsum = 0.0
    for a in range(n):
        for b in range(a+1, n):
            d = abs(int(ps[b]) - int(ps[a]))
            assert d > 0, "degenerate grid (equal points)"
            vv = v2(d); v += vv; L += log2i(d); oddsum += math.log2(d >> vv)
    return v, L, -oddsum   # sep == -sum log2(odd) identity

# ============ 4. CARRIER (a): champion clean residues, levels 4..12 ============
# champion set = DISTINCT level-setters; residue of each at its own level (<=12).
chset = []   # (j, level, residue mod 4^lev)
seen = set()
for w in range(4, 20):
    j = champ[w]
    if j not in seen:
        seen.add(j)
        lev = min(w, 12) if w <= 12 else 12
        r = int(j * u2 % (4**lev))
        assert all(((r >> (2*i)) & 3) <= 1 for i in range(lev)), "not clean"
        chset.append((j, lev, r))
print("R-cA: champion set (j, level, clean residue j*u2 mod 4^lev):")
for t in chset[:9]: print("   ", t)
ptsA = [r for (j, lev, r) in chset[:9]]
print("R-cA: Vandermonde grids over champion residues (levels 4..12 span):")
for n in range(3, 10):
    ps = ptsA[:n]
    if len(set(ps)) < n: break
    v, L, led = vdm(ps)
    print("   n=%d v2=%3d log2=%8.1f sep=%8.1f  ledger=%8.1f" % (n, v, L, v-L, led))

# ============ 5. CARRIER (b): exp face 9^j mod 2^(2w) ============
print("R-LTE receipts: v2(9^a - 9^b) == 3 + v2(a-b)")
for (a, b) in [(champ[4], champ[5]), (champ[5], champ[6]), (champ[7], champ[8]), (champ[9], champ[10]), (champ[15], champ[16]), (champ[17], champ[19])]:
    d = (pow(9, a, 1 << 80) - pow(9, b, 1 << 80)) % (1 << 80)
    print("   a=%7d b=%7d: v2=%2d  LTE=%2d" % (a, b, v2(d), 3 + v2(a-b)))
js6 = [champ[w] for w in range(4, 10)]
try:
    ps = [pow(9, j, 1 << 8) for j in js6]
    print("R-cB: Wp=8 (8 bits): ord(9) mod 2^8 = 32 < j-spread -> grid DEGENERATES:", len(set(ps)), "distinct of 6")
except Exception: pass
print("R-cB: exp Vandermonde over 9^(champ[4..9]), matched bits Wp=2w:")
for Wp in (16, 24, 32):
    ps = [pow(9, j, 1 << Wp) for j in js6]
    v, L, led = vdm(ps)
    print("   Wp=%2d: v2=%3d log2=%8.1f sep=%8.1f ledger=%8.1f" % (Wp, v, L, v-L, led))
Wp = 40; s = 3   # tight cluster: j = 1 + 2^(Wp-4-s)*t
jsc = [1 + (1 << (Wp-4-s))*t for t in range(6)]
ps = [pow(9, j, 1 << Wp) for j in jsc]
v, L, led = vdm(ps)
print("R-cB: clustered exp grid (j=1+2^33 t, slack 3): v2=%d log2=%.1f sep=%.1f ledger=%.1f" % (v, L, v-L, led))
# near-degenerate cluster (slack 0): pairs with even t-diff collapse
ps = [pow(9, 1 + (1 << (Wp-4))*t, 1 << Wp) for t in range(4)]
print("R-cB: slack-0 cluster residues (t=0..3):", ps, "-> distinct:", len(set(ps)) < 4, "(collapse)")

# ============ 6. CARRIER (c): IFS fixed-point riders ============
# M2 = 4*M2 |_| (u2^-1 + 4*M2).  Address s (LSB-first, length k):
# x_s = u2^-1 * N_s/(1-4^k), N_s = sum s_i 4^i;  e_s = x_s*u2 = N_s/(1-4^k).
print("R-cC: fixed points at depth k are ETERNAL (periodic 0/1 base-4 digits):")
for k in (1, 2, 3, 4):
    ok = True
    for sN in range(2**k):
        Ns = sum(((sN >> i) & 1) << (2*i) for i in range(k))
        e = Ns * pow((1 - 4**k) % M, -1, M) % M
        dd = [(e >> (2*i)) & 3 for i in range(24)]
        ok &= all(dd[i] == dd[i % k] and dd[i] <= 1 for i in range(24))
        x = uinv * e % M
        ok &= (x * u2 - e) % M == 0                       # x in M2: x*u2 in E4
        ok &= (x - (uinv*Ns + (4**k)*x)) % (1 << 60) == 0  # fixed point of T_s
    print("   depth %d: all %d points eternal-clean + fixed: %s" % (k, 2**k, ok))
e_all = pow((1-4) % M, -1, M)   # -1/3, all-ones rider
print("R-cC: -1/3 digits (all ones):", [(e_all >> (2*i)) & 3 for i in range(8)])
# honest integer rider grid = N-grid (e_s scaled by odd common denominator 4^k-1)
print("R-cC: FULL fixed-point grids (= N-grids, depth k): (k, n, v2, closed-form v2, log2|D|, sep)")
for k in range(2, 7):
    pts = [sum(((s >> i) & 1) << (2*i) for i in range(k)) for s in range(2**k)]
    v, L, led = vdm(pts)
    cf = sum(2*t*(1 << (2*k - t - 2)) for t in range(1, k))
    print("   k=%d n=%2d v2=%5d cf=%5d log2=%9.1f sep=%9.1f" % (k, len(pts), v, cf, L, v-L))
print("R-cC: TRUNCATION CHAIN of the eternal rider -1/3: e_i=(4^i-1)/3:")
for n in range(3, 9):
    pts = [(4**i - 1)//3 for i in range(1, n+1)]
    v, L, led = vdm(pts)
    print("   n=%d v2=%3d log2=%8.1f sep=%8.1f  (-n^3/3 = %5.0f)" % (n, v, L, v-L, -n**3/3))
v, L, _ = vdm([0, 4]); print("R-cC: 2x2 TIE {0,4}: v2=%d log2=%.3f sep=%.3f" % (v, L, v-L))
v, L, _ = vdm([1, 5, 17]); print("R-cC: 3x3 WALL {1,5,17}: v2=%d log2=%.4f sep=%.4f (cap -log2(3)=%.4f)" % (v, L, v-L, -math.log2(3)))
# FALSE WINNER: unscaled rational rider grid (grave-12 exhibit)
k = 3
es = [Fraction(sum(((s >> i) & 1) << (2*i) for i in range(k)), 4**k - 1) * -1 for s in range(2**k)]  # -N/(4^k-1)
vv = 0; sz = Fraction(1)
for a in range(len(es)):
    for b in range(a+1, len(es)):
        d = es[b] - es[a]; vv += v2(d.numerator); sz *= abs(d)
vN = vv; lograt = log2i(sz.numerator) - log2i(sz.denominator)
print("R-cC: FALSE WINNER (unscaled rationals, k=3, n=8): v2=%d log2|D|=%.2f sep=+%.1f" % (vv, lograt, vv - lograt))
print("       (denominator odd -> v2 unchanged; |D|<1: sep>0 is the real-number smuggle)")
pts = [sum(((s >> i) & 1) << (2*i) for i in range(k)) for s in range(2**k)]
v, L, _ = vdm(pts)
print("       honest N-grid same points: v2=%d log2=%.1f sep=%.1f  <- restored wall" % (v, L, v-L))

# ============ 7. THE PADE 1-FORM LEDGER (the MahlerSharp engine, in bits) ============
def pade_ln(m):
    if m == 0: return [1], [0], 1
    l = [Fraction(0)] + [Fraction((-1)**(kk-1), kk) for kk in range(1, 4*m+8)]
    A = [[l[kk-i] for i in range(m)] + [Fraction(-l[kk-m])] for kk in range(m+1, 2*m+1)]
    for c in range(m):
        piv = next(r for r in range(c, m) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        for r in range(m):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [a - f*b for a, b in zip(A[r], A[c])]
    q = [A[i][m] / A[i][i] for i in range(m)] + [Fraction(1)]
    p = [Fraction(0)] + [sum(q[i]*l[kk-i] for i in range(0, min(m, kk)+1)) for kk in range(1, m+1)]
    for kk in range(1, 2*m+1):   # Padé check
        lhs = sum(q[i]*l[kk-i] for i in range(0, min(m, kk)+1)) - (p[kk] if kk <= m else Fraction(0))
        assert lhs == 0
    D = 1
    for c in q + p: D = lcm(D, c.denominator)
    return [int(c*D) for c in q], [int(c*D) for c in p], D

from mpmath import mp as MP, mpf as mpf, log as mplog
MP.dps = 420
Wp = 400; Mp = 1 << Wp
U = int(u2 % Mp)
def pade_forms(m, j):
    qi, pi, D = pade_ln(m)
    x = 8*j
    Qv = sum(c * x**i for i, c in enumerate(qi)); Pv = sum(c * x**i for i, c in enumerate(pi))
    alpha = 8*j*D*int(qi and 1)  # placeholder not used
    # 2-adic value: D*(Q(x)*log(1+x) - P(x)) mod 2^Wp ; log(1+8j) series (2s factored out)
    Lj = 0; kk = 1
    while 3*kk - v2(kk) < Wp + 4:
        vv = v2(kk); kod = kk >> vv
        t = (pow(x % Mp, kk, Mp) >> vv) * pow(kod, -1, Mp) % Mp
        if kk % 2 == 0: t = (-t) % Mp
        Lj = (Lj + t) % Mp; kk += 1
    val = D * (Qv % Mp) * Lj - D * Pv
    val %= Mp
    # real value
    Lr = mplog(mpf(x) + 1)
    valR = mpf(D) * (mpf(Qv)*Lr - mpf(Pv))
    return int(val), valR, D, Qv, Pv

print("R-P1: 1-FORM LEDGER  Lambda_m = D_m(Q_m(8)*log(9) - P_m(8)), log9=8*u2:")
print("   m:  v2(Lambda)  log2|Lambda|_R  log2height(D*max|Q(8)|,|P(8)|)  rho-r (raw surplus)  rho-h")
for m in range(1, 9):
    val, valR, D, Qv, Pv = pade_forms(m, 1)
    rho = v2(val); r = float(MP.log10(abs(valR))/MP.log10(2)) if abs(valR) > 0 else -999
    h = log2i(max(abs(8*D*Qv), abs(D*Pv)))
    print("   %d:  %6d  %12.1f  %12.1f  %+10.1f  %+10.1f" % (m, rho, r, h, rho-r, rho-h))

# ---- ARTANH family: log9 = 2*artanh(4/5); h(w)=artanh(z)/z, w=z^2=16/25.
# [m/m] Pade of h: Q(w)h(w) - P(w) = O(w^{2m+1}); Lambda_m = A*log9 - B, A,B integers.
def pade_artanh(m):
    b = [Fraction(1, 2*k+1) for k in range(4*m+4)]
    if m == 0: return 1, 0, int(L9 % Mp), mpf(0), 1
    A = [[b[k-i] for i in range(m)] + [-b[k-m]] for k in range(m+1, 2*m+1)]
    for c in range(m):
        piv = next(r for r in range(c, m) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        for r in range(m):
            if r != c and A[r][c] != 0:
                f = A[r][c]/A[c][c]
                A[r] = [x - f*y for x, y in zip(A[r], A[c])]
    q = [A[i][m]/A[i][i] for i in range(m)] + [Fraction(1)]
    p = [sum(q[i]*b[k-i] for i in range(0, min(m, k)+1)) for k in range(0, m+1)]
    for k in range(0, 2*m+1):   # Pade check on h(w)
        assert sum(q[i]*b[k-i] for i in range(0, min(m, k)+1)) - (p[k] if k <= m else Fraction(0)) == 0
    w = Fraction(16, 25); z2 = Fraction(8, 5)   # 2z
    Qw = sum(c*w**i for i, c in enumerate(q)); Pw = sum(c*w**i for i, c in enumerate(p))
    Aw = Qw; Bw = z2*Pw                       # Lambda = Aw*log9 - Bw (rationals, odd dens)
    D = lcm(Aw.denominator, Bw.denominator)
    AZ = int(Aw*D); BZ = int(Bw*D)           # integer form
    L9v = int(L9 % Mp)
    val2 = ((AZ % Mp)*L9v - (BZ % Mp)) % Mp
    valR = mpf(AZ)*mplog(mpf(9)) - mpf(BZ)
    return AZ, BZ, int(val2), valR, D

print("R-P2: ARTANH 1-FORM LEDGER  Lambda_m = A_m*log(9) - B_m, z=4/5 (log9 = 2 artanh(4/5)):")
print("   m:  v2(Lambda)  log2|Lambda|_R  log2height(max|A|,|B|)  v2-r (raw surplus)  v2-h")
for m in range(1, 9):
    AZ, BZ, val2, valR, D = pade_artanh(m)
    rho = v2(val2); r = float(MP.log10(abs(valR))/MP.log10(2)) if abs(valR) > 0 else -999
    h = log2i(max(abs(AZ), abs(BZ)))
    print("   %d:  %6d  %12.1f  %12.1f  %+10.1f  %+10.1f" % (m, rho, r, h, rho-r, rho-h))

# ============ 8. THE 3-COLUMN PADÉ GRID (Theorem-B shape, Z2) ============
def grid(cols, name):
    n = len(cols); mat = []; Hrow = []
    for m in range(n):
        row = []; rmax = mpf(0)
        for j in cols:
            val, valR, D, Qv, Pv = pade_forms(m, j)
            row.append(val)
            if abs(valR) > rmax: rmax = abs(valR)
        mat.append(row); Hrow.append(float(MP.log10(rmax)/MP.log10(2)) if rmax > 0 else -999)
    # Bareiss det over Z (entries are lifts in [0,2^Wp))
    A = [r[:] for r in mat]; sgn = 1; prev = 1
    for i in range(n-1):
        if A[i][i] == 0:
            for rr in range(i+1, n):
                if A[rr][i] != 0: A[i], A[rr] = A[rr], A[i]; sgn *= -1; break
            else:
                return None  # zero row
        for rr in range(i+1, n):
            for cc in range(i+1, n):
                num = A[rr][cc]*A[i][i] - A[rr][i]*A[i][cc]
                A[rr][cc] = num // prev
            A[rr][i] = 0
        prev = A[i][i]
    det = sgn * A[-1][-1]
    vd = v2(det) if det else Wp
    H = sum(Hrow) + (n/2.0)*math.log2(n)
    print("   %-22s v2(det)=%5d  Hadamard-log2=%9.1f  sep=%+9.1f" % (name, vd, H, vd - H))
    return vd - H

print("R-GRID: n=6 Padé grids (rows m=0..5, cols=j; entry=Lambda_m(8j)):")
ch = [champ[w] for w in range(4, 10)]
clu = [1 + 256*t for t in range(6)]
chn = [(4**i - 1)//3 for i in range(1, 7)]
sep_a = grid(ch, "(a) champions")
sep_b = grid(clu, "(b) 2^8-cluster")
sep_c = grid(chn, "(c) E4-chain j's")
print("R-GRID: winners:", {"a": round(sep_a,1), "b": round(sep_b,1), "c": round(sep_c,1)})
print("TIME: %.1fs" % (time.time()-t0))
