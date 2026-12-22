#!/usr/bin/env python3
# D07 — adversarial audit: (1) K11 +6.5 cluster Padé grid n=6,8 + smuggle audit;
# (2) K28 T3 inversion arithmetic + honest Z3 Pade mirror; (3) fresh IFS stream cubic.
import time, math
from fractions import Fraction
from math import lcm, gcd
t0 = time.time()
def v2(x):
    x = abs(int(x)); return 10**9 if x == 0 else (x & -x).bit_length() - 1
def v3(x):
    if x == 0: return 10**9
    x = abs(int(x)); v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v
def log2i(x):
    x = abs(int(x))
    if x == 0: return -1e9
    bl = x.bit_length()
    if bl <= 62: return math.log2(x)
    return (bl - 64) + math.log2(x >> (bl - 64))
def log3i(x):
    x = abs(int(x))
    if x == 0: return -1e9
    return math.log(x, 3) if x < 3**300 else (math.log(x >> 600, 3) + 600*math.log(2,3))

# ================= A. K11 cluster Pade grid (exact re-run) =================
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
    for kk in range(1, 2*m+1):
        assert sum(q[i]*l[kk-i] for i in range(0, min(m, kk)+1)) - (p[kk] if kk <= m else Fraction(0)) == 0
    D = 1
    for c in q + p: D = lcm(D, c.denominator)
    return [int(c*D) for c in q], [int(c*D) for c in p], D

from mpmath import mp as MP, mpf as mpf, log as mplog, mpmathify
MP.dps = 420
Wp = 400; Mp = 1 << Wp

def pade_forms(m, j):
    qi, pi, D = pade_ln(m)
    x = 8*j
    Qv = sum(c * x**i for i, c in enumerate(qi)); Pv = sum(c * x**i for i, c in enumerate(pi))
    Lj = 0; kk = 1
    while 3*kk - v2(kk) < Wp + 4:
        vv = v2(kk); kod = kk >> vv
        t = (pow(x % Mp, kk, Mp) >> vv) * pow(kod, -1, Mp) % Mp
        if kk % 2 == 0: t = (-t) % Mp
        Lj = (Lj + t) % Mp; kk += 1
    val = (D * (Qv % Mp) * Lj - D * Pv) % Mp
    Lr = mplog(mpf(x) + 1)
    valR = mpf(D) * (mpf(Qv)*Lr - mpf(Pv))
    return int(val), valR, D, Qv, Pv

def bareiss_det(Ain):
    n = len(Ain); A = [r[:] for r in Ain]; sgn = 1; prev = 1
    for i in range(n-1):
        if A[i][i] == 0:
            for rr in range(i+1, n):
                if A[rr][i] != 0: A[i], A[rr] = A[rr], A[i]; sgn *= -1; break
            else: return None
        for rr in range(i+1, n):
            for cc in range(i+1, n):
                A[rr][cc] = (A[rr][cc]*A[i][i] - A[rr][i]*A[i][cc]) // prev
            A[rr][i] = 0
        prev = A[i][i]
    return sgn * A[-1][-1]

def grid_audit(n, KK=None):
    cols = [1 + 256*t for t in range(n)]
    mat = []; Hrow = []; cont = []
    for m in range(n):
        row = []; rmax = mpf(0)
        for j in cols:
            val, valR, D, Qv, Pv = pade_forms(m, j)
            row.append(val)
            if abs(valR) > rmax: rmax = abs(valR)
        mat.append(row); Hrow.append(float(MP.log10(rmax)/MP.log10(2)) if rmax > 0 else -999)
        # odd content of the integer form row (A=D*D*Q(x)? actual integer coeffs: A=D*Qv,B=D*Pv scaled)
        cont.append(0)
    det = bareiss_det(mat)
    vd = v2(det)
    H = sum(Hrow) + (n/2.0)*math.log2(n)
    print("A: n=%d cluster j=1+256t: v2(det)=%d  Hadamard-log2=%.1f  sep=%+.1f" % (n, vd, H, vd - H))
    # true real determinant of avatars
    Rmat = [[pade_forms(m, j)[1] for j in cols] for m in range(n)]
    import mpmath as mpm
    dR = mpm.det(mpm.matrix(Rmat))
    print("A:   real |det_R| = 2^%.1f  -> honest two-face gap v2-log2|detR| = %+.1f" %
          (float(mpm.log(abs(dR))/mpm.log(2)), vd - float(mpm.log(abs(dR))/mpm.log(2))))
    if KK:
        # integrality price: truncated integer lifts mod 2^K
        matK = [[val % (1 << KK) for val in row] for row in mat]
        detK = bareiss_det(matK)
        print("A:   truncated-lift integer grid (K=%d): v2=%d log2|det|=%.1f sep_int=%+.1f" %
              (KK, v2(detK), log2i(detK), v2(detK) - log2i(detK)))
    return vd - H

print("=== AUDIT 1: K11 cluster grid (b), exact re-run ===")
s6 = grid_audit(6, KK=260)
s8 = grid_audit(8, KK=260)

# FALSE-WINNER anchor (K11's +119.9 -> -47.4 restoration), re-checked
k = 3
es = [Fraction(sum(((s >> i) & 1) << (2*i) for i in range(k)), 4**k - 1) * -1 for s in range(2**k)]
vv = 0; sz = Fraction(1)
for a in range(len(es)):
    for b in range(a+1, len(es)):
        d = es[b] - es[a]; vv += v2(d.numerator); sz *= abs(d)
lograt = log2i(sz.numerator) - log2i(sz.denominator)
pts = [sum(((s >> i) & 1) << (2*i) for i in range(k)) for s in range(2**k)]
vv2 = 0; L2 = 0.0
for a in range(len(pts)):
    for b in range(a+1, len(pts)):
        d = pts[b]-pts[a]; vv2 += v2(d); L2 += log2i(d)
print("A: FALSE-WINNER anchor: unscaled sep=%+.1f -> honest N-grid sep=%+.1f (K11 said +119.9 -> -47.4)" %
      (vv - lograt, vv2 - L2))
print("A: time %.1fs" % (time.time()-t0))

# ================= B. K28 T3 re-run + honest Pade mirror =================
print("=== AUDIT 2: K28 T3 re-run (partial sums) ===")
PREC = 60; Mp3 = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, Mp3) * pow(k2, -1, Mp3) % Mp3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % Mp3; k += 1
ustar = L4 // 3
# receipt: artanh(-3) = -3u*/4 mod 3^12
Sser = Fraction(0); rows = []
for m in range(0, 11):
    Sser += Fraction((-3)**(2*m+1), 2*m+1)
    if m == 0: continue
    Dn = 1
    for j in range(m+1):
        d = 2*j+1; Dn = Dn*d//gcd(Dn, d)
    N = Sser*Dn; assert N.denominator == 1
    N = N.numerator
    rows.append((m, v3(N), math.log(abs(N), 3)))
print("B: K28 T3 table (m, v3(N_m), log3|N_m|):", [(m, a, round(b,2)) for m,a,b in rows])
xs = [r[0] for r in rows]; ys = [r[1]-r[2] for r in rows]
mx = sum(xs)/len(xs); my = sum(ys)/len(ys)
slope = sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
print("B: T3 LSQ slope = %+.3f trits/order (K28 said -3.32) | v3(N_m): %s" %
      (slope, [r[1] for r in rows]))

# ---- honest Z3 artanh Pade: [m/m] of h(w)=sum w^k/(2k+1), evaluated w=9, z=-3 ----
print("B: honest Z3 Pade 1-forms (the object K11's Z2 ledger measured):")
atan3 = (-3*ustar*pow(4,-1,Mp3)) % Mp3     # artanh(-3) = -3u*/4 in Z_3
atanR = 0.5*mplog(mpf(-0.5))               # complex real avatar
def pade_artanh_forms(m, z, wv):
    b = [Fraction(1, 2*k+1) for k in range(4*m+4)]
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
    for kk in range(0, 2*m+1):
        assert sum(q[i]*b[kk-i] for i in range(0, min(m, kk)+1)) - (p[kk] if kk <= m else Fraction(0)) == 0
    Qw = sum(c*wv**i for i, c in enumerate(q)); Pw = sum(c*wv**i for i, c in enumerate(p))
    z2 = Fraction(2)*z
    Aw = Qw; Bw = z2*Pw
    D = lcm(Aw.denominator, Bw.denominator)
    return int(Aw*D), int(Bw*D), D
print("B:   m: v3(Lambda)  log3|Lambda_R|  sep    height-log3  (surplus slope at end)")
seps3 = []
for m in range(1, 9):
    AZ, BZ, D = pade_artanh_forms(m, Fraction(-3), Fraction(9))
    val3 = (AZ*atan3 - BZ) % Mp3
    vr = AZ*atanR - mpf(BZ)
    r = float(MP.log10(abs(vr))/MP.log10(3)) if abs(vr) > 0 else -999
    h = log3i(max(abs(AZ), abs(BZ)))
    seps3.append((m, v3(val3), r))
    print("B:   %d:  %4d  %10.2f  %+9.2f   %8.2f  (D: v3=%d log3=%.2f)" %
          (m, v3(val3), r, v3(val3)-r, h, v3(D), log3i(D)))
xs = [s[0] for s in seps3]; ys = [s[1]-s[2] for s in seps3]
mx = sum(xs)/len(xs); my = sum(ys)/len(ys)
sl3 = sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
print("B:   Z3 honest Pade slope = %+.3f trits/order = %+.2f bits/order" % (sl3, sl3*math.log(3,2)))

# ---- Z2 mirror re-verified (K11 pade_artanh ledger) ----
print("B: Z2 mirror (K11 artanh ledger, w=16/25, z=4/5, log9=8*u2):")
W2 = 132; M2 = 1 << W2
L9 = 0; k = 1
while 3*k - v2(k) < W2 + 2:
    v = v2(k); kod = k >> v
    t = pow(2, 3*k - v, M2) * pow(kod, -1, M2) % M2
    if k % 2 == 0: t = (-t) % M2
    L9 = (L9 + t) % M2; k += 1
u2 = L9 // 8
Wp2 = 300; Mp2 = 1 << Wp2
L9v = int(L9 % Mp2)
seps2 = []
for m in range(1, 9):
    AZ, BZ, D = pade_artanh_forms(m, Fraction(4,5), Fraction(16,25))
    val2 = ((AZ % Mp2)*L9v - (BZ % Mp2)) % Mp2
    vr = mpf(AZ)*mplog(mpf(9)) - mpf(BZ)
    r = float(MP.log10(abs(vr))/MP.log10(2)) if abs(vr) > 0 else -999
    seps2.append((m, v2(val2), r))
    print("B:   %d:  v2=%3d  log2|L_R|=%8.1f  sep=%+8.1f" % (m, v2(val2), r, v2(val2)-r))
xs = [s[0] for s in seps2]; ys = [s[1]-s[2] for s in seps2]
mx = sum(xs)/len(xs); my = sum(ys)/len(ys)
sl2 = sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
print("B:   Z2 slope = %+.3f bits/order (K11 said +6.6)" % sl2)
print("B: time %.1fs" % (time.time()-t0))

print("A: 1024-cluster variant (j=1+1024t), n=6/8 room check:")
def grid_alt(n, step):
    cols = [1 + step*t for t in range(n)]
    mat = []; Hrow = []
    for m in range(n):
        row = []; rmax = mpf(0)
        for j in cols:
            val, valR, D, Qv, Pv = pade_forms(m, j)
            row.append(val)
            if abs(valR) > rmax: rmax = abs(valR)
        mat.append(row); Hrow.append(float(MP.log10(rmax)/MP.log10(2)))
    det = bareiss_det(mat); vd = v2(det)
    H = sum(Hrow) + (n/2.0)*math.log2(n)
    print("A:   step=%d n=%d: v2(det)=%d H=%.1f sep=%+.1f" % (step, n, vd, H, vd-H))
grid_alt(6, 1024); grid_alt(8, 1024)
print("A: time %.1fs" % (time.time()-t0))

# ================= C. fresh eternal stream: e = -5/13 (address 101, period 3) =================
print("=== AUDIT 3: fresh war-IFS fixed point e = N/(1-3^k), address s=101 (period 3) ===")
kper = 3; Ns = 10   # digits 1,0,1 -> N = 1 + 9
E = (-5 * pow(13, -1, 3**60)) % 3**60     # 3-adic residue of e = N/(1-27) = -5/13
assert (E * 13 + 5) % 3**60 == 0 and (E - Ns - 27*E) % 3**60 == 0   # e = N + 27e  (period-3 digits)
digs = [(E // (3**i)) % 3 for i in range(15)]
print("C: e=-5/13 digits:", digs, "(1,0,1,1,0,1..., all in {0,1}: %s)" % all(d <= 1 for d in digs))
xM = (E * pow(int(ustar % 3**60), -1, 3**60)) % 3**60
print("C: socket-side x=e*u*-1 is IFS fixed pt (x=u*-1*N+27x):",
      (xM - (pow(int(ustar % 3**60), -1, 3**60) * Ns + 27 * xM)) % 3**60 == 0)
cs = [E % 3**w for w in range(1, 16)]
zero_at = [w for w in range(14) if digs[w] == 0]
print("C: consecutive residues c_w:", cs[:6], "| zero digits at:", zero_at[:4],
      "| first collapse c_{w+1}=c_w at w=%d" % zero_at[0])
from itertools import combinations
def vdm3(pts):
    v = 0; L = 0.0
    for a, b in combinations(range(len(pts)), 2):
        d = pts[b] - pts[a]
        if d == 0: return None, None
        v += v3(d); L += math.log(abs(d), 3)
    return v, L
print("C: consecutive grid (W=3,4,5):", [vdm3(cs[:W]) for W in (3, 4, 5)],
      "(None = Delta=0: K09 collapse law on the fresh point)")
seen = {}; dd = []
for w in range(1, 40):
    c = E % 3**w
    if c not in seen:
        seen[c] = 1; dd.append((w, c))
print("C: de-dup (level, residue) first 11:", dd[:11])
def next_one(i):  # first pos >= i with digit 1 (digits 1,0,1 periodic)
    return i if i % 3 != 1 else i + 1
for W in (8, 10):
    pts = [c for (w, c) in dd[:W]]; levs = [w for (w, c) in dd[:W]]
    v, L = vdm3(pts)
    okpairs = all(v3(pts[b]-pts[a]) == next_one(levs[a]) for a, b in combinations(range(W), 2))
    cubic = (W**3 - W) // 6
    print("C: W=%d de-dup: v3(Delta)=%d  rider-cubic=%d (x%.2f) | log3|D|=%.2f sep=%+.2f | pairwise next-one law (K12): %s"
          % (W, v, cubic, v/cubic, L, v-L, okpairs))
print("C: rider seps at same W (K09): -62.88 (W=8), -132.10 (W=10)")
print("C: time %.1fs" % (time.time()-t0))
