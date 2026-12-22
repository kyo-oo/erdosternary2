#!/usr/bin/env python3
# S03 — BLOCK COMPOUND DETERMINANTS (Operation SK-128, Wave S: K01 open core).
# Faces measured: (A) chain Vandermonde anchor; (B) Newton block-Hankel compound with
# window families (cross-block v3 table); (Y) level-shift engine y=1-3x; (C) Schur
# level-doubled degree grid (block interaction); (BD) block-diagonal baseline.
import math, itertools, random

def v3(x):
    x = int(x)
    if x == 0: return 10**6
    x = abs(x); v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

def log3(x):
    x = abs(int(x))
    if x == 0: return float('-inf')
    bl = x.bit_length()
    return (math.log2(x / (1 << bl)) + bl) / math.log2(3)

def det_bareiss(Mat):
    n = len(Mat)
    M = [[int(Mat[i][j]) for j in range(n)] for i in range(n)]
    if n == 0: return 1
    sign = 1; prev = 1
    for k in range(n-1):
        if M[k][k] == 0:
            piv = next((r for r in range(k+1, n) if M[r][k] != 0), None)
            if piv is None: return 0
            M[k], M[piv] = M[piv], M[k]; sign = -sign
        for i in range(k+1, n):
            for j in range(k+1, n):
                M[i][j] = (M[i][j]*M[k][k] - M[i][k]*M[k][j]) // prev
            M[i][k] = 0
        prev = M[k][k]
    return sign * M[n-1][n-1]

# ---- u*, riders, tree (K01 lab recipe, extended precision) ----
P = 80; M3 = 3**P
L4 = 0
for k in range(1, P+8):
    v, k2 = 0, k
    while k2 % 3 == 0: k2 //= 3; v += 1
    L4 = (L4 + (1 if k % 2 == 1 else -1)*pow(3, k-v, M3)*pow(k2, -1, M3)) % M3
ustar = L4 // 3
assert ustar % 9 == 7 and ustar % 3**20 == 235352482

def rho(m, w):
    Mw = 3**w
    return (m * pow((2*ustar) % Mw, -1, Mw)) % Mw

def tree_res(eps, d):
    Md = 3**d
    u = pow(ustar % Md, -1, Md)
    r = 0; up = 1
    for k in range(d):
        up = up * u % Md
        r = (r + eps[k]*pow(3, k, Md)*up) % Md
    return r

def chain_pts(eps, N):
    pts = []
    for d in range(1, N+1):
        x = tree_res(eps[:d], d)
        if x in pts: x += 3**d
        pts.append(x)
    assert len(set(pts)) == N
    return pts

def rider_chain(m, N):
    pts = []
    for d in range(1, N+1):
        x = rho(m, d)
        if x in pts: x += 3**d
        pts.append(x)
    assert len(set(pts)) == N
    return pts

random.seed(3)
_r = [random.randint(0, 1) for _ in range(24)]
_r[0] = 1   # x_1 = 0 (eps[0]=0) gives a zero row in power faces: avoid root residue
EPS24 = {
    'ones': [1]*24,
    'rand': _r,
}
def chains(N):
    return {
        'ones': chain_pts(EPS24['ones'], N),
        'rand': chain_pts(EPS24['rand'], N),
        'rid+1': rider_chain(1, N),
        'rid-7': rider_chain(-7, N),
    }

# ---- Face A: chain Vandermonde (pairs; det = prod of pair diffs) ----
def faceA(pts):
    N = len(pts); v = 0; l = 0.0
    for i in range(N):
        for j in range(i+1, N):
            d = pts[j] - pts[i]
            v += v3(d); l += log3(d)
    return v, l

# ---- Face Y: level-shift engine y_d = 1 - 3 x_d ----
def faceY(pts):
    N = len(pts); v = 0; l = 0.0
    for i in range(N):
        for j in range(i+1, N):
            d = (1-3*pts[j]) - (1-3*pts[i])
            v += v3(d); l += log3(d)
    return v, l

# ---- Face B: Newton block-Hankel compound ----
# rows: (i,a) point at level is+a+1 ; cols: (j,b) family-j Newton jet
# nu_{j,b}(x) = prod_{m=1}^{js+b} (x - x_m)   [x_m = pts[m-1]]
def newton_entry(pts, rowlevel, j, b):
    x = pts[rowlevel-1]; r = 1
    for m in range(1, j*(len(pts)//0+1) + 0):  # placeholder, replaced below
        pass
    return r

def nu_val(pts, level1, mmax):
    x = pts[level1-1]; r = 1
    for m in range(1, mmax+1):
        r *= (x - pts[m-1])
    return r

def faceB(pts, kappa, s):
    N = kappa*s
    cols = [(j, b) for j in range(kappa) for b in range(s)]
    Mat = [[nu_val(pts, i*s + a + 1, j*s + b) for (j, b) in cols]
           for i in range(kappa) for a in range(s)]
    D = det_bareiss(Mat)
    return v3(D), log3(D), Mat, cols

# block table: for each block (i,j): min entry v3, mean entry net (v3 - log3|.|)
def block_table(pts, kappa, s):
    N = kappa*s
    T = {}
    for i in range(kappa):
        for j in range(kappa):
            vs = []; nets = []; zeros = 0
            for a in range(s):
                for b in range(s):
                    e = nu_val(pts, i*s+a+1, j*s+b)
                    if e == 0: zeros += 1; continue
                    vs.append(v3(e)); nets.append(v3(e) - log3(e))
            T[(i, j)] = (min(vs) if vs else None,
                         sum(nets)/len(nets) if nets else None,
                         len(vs), zeros)
    return T

# ---- Face C: Schur level-doubled / plus-j degree grids ----
def faceC(pts, kappa, s, pat):
    N = kappa*s
    if pat == 'double':
        E = sorted(set(2*j*s + b + 1 for j in range(kappa) for b in range(s)))
    elif pat == 'plusj':
        E = sorted(set(j*s + b + j + 1 for j in range(kappa) for b in range(s)))
    if len(E) != N: return None
    Mat = [[p**e for e in E] for p in pts]
    D = det_bareiss(Mat)
    return v3(D), log3(D)

# ---- Face BD: block-diagonal baseline (per-window nets) ----
def faceBD(pts, kappa, s):
    tot_v = 0; tot_l = 0.0
    for j in range(kappa):
        w = pts[j*s:(j+1)*s]
        v, l = faceA(w)
        tot_v += v; tot_l += l
    return tot_v, tot_l

C = lambda n: math.comb(n+1, 3)
c1 = 0.93   # K01 banked 1-form engine coefficient (per unit)

print("=== ANCHOR: chain Vandermonde (K01 grid (c)) ===")
print("chain    N   v3(dD)  C(N+1,3)  v3/C   log3|D|   net     net/C")
anch = {}
for N in (8, 12, 16, 20, 24):
    for nm, pts in chains(N).items():
        v, l = faceA(pts)
        anch[(nm, N)] = (v, l)
        if N in (12, 24):
            print(f"{nm:7s} {N:3d} {v:7d} {C(N):8d} {v/C(N):6.3f} {l:9.1f} {v-l:8.1f} {(v-l)/C(N):+6.3f}")

print("\n=== Face Y: level-shift engine y_d = 1-3x_d (+1/pair divisibility) ===")
for N in (12, 24):
    for nm, pts in chains(N).items():
        if nm != 'ones': continue
        vA, lA = anch[(nm, N)]
        vY, lY = faceY(pts)
        print(f"ones N={N}: vA={vA} vY={vY} (+{vY-vA}, C(N,2)={math.comb(N,2)})  netA={vA-lA:+.2f} netY={vY-lY:+.2f} (D={vY-lY-(vA-lA):+.4f})")

print("\n=== Face B: Newton block-Hankel compound (interaction term) ===")
for (kappa, s) in ((2, 3), (4, 4), (5, 4)):
    N = kappa*s
    pts = chains(N)['ones']
    vA, lA = faceA(pts)
    vB, lB, Mat, cols = faceB(pts, kappa, s)
    print(f"kappa={kappa} s={s} N={N} (ones): v3(dN)={vB} v3(dV)={vA} interaction={vB-vA}  |dN|=|dV|? {abs(lB-lA)<1e-6}  net/C={(vB-lB)/C(N):+.3f}")

print("\ncross-block table (ones, kappa=4, s=4): [min-entry v3 (mean entry net)] x=zero-entry block")
T = block_table(chains(16)['ones'], 4, 4)
print("i\\j " + "".join(f"{j:>18d}" for j in range(4)))
for i in range(4):
    row = f"{i:3d} "
    for j in range(4):
        mn, net, n, z = T[(i, j)]
        if mn is None: row += f"{'ZERO('+str(z)+')':>18s}"
        else: row += f"  {mn:6d}({net:+6.1f})" + ("z" if z else " ")
    print(row)
print("law (i>j): min v3 = C(js+1,2): measured",
      [T[(i, j)][0] for i in range(1, 4) for j in range(0, i)],
      " formula", [j*4*(j*4+1)//2 for i in range(1, 4) for j in range(0, i)])
print("cross-block min-v3 vs column window depth j (i>j): grows quadratically in js")

print("\n=== Face C: Schur (level-doubled degree grid) — the interaction lever ===")
print("chain  k  s   N   v3(dC)  v3(dV)  v3(schur)  |l| schur  net(dC)/C   kappa_int=v3schur/C")
best = {}
for kappa in (2, 3, 4, 5):
    for s in (3, 4, 5, 6):
        N = kappa*s
        if N > 24: continue
        for nm, pts in chains(N).items():
            vA, lA = anch.get((nm, N), faceA(pts))
            r = faceC(pts, kappa, s, 'double')
            if r is None: continue
            vC, lC = r
            sv = vC - vA
            print(f"{nm:7s} {kappa} {s:2d} {N:4d} {vC:7d} {vA:7d} {sv:8d} {lC-lA:10.1f} {(vC-lC)/C(N):+8.3f} {sv/C(N):8.3f}")
            best.setdefault(nm, []).append((sv/C(N), kappa, s))

print("\nplus-j pattern (milder):")
for kappa in (3, 4):
    for s in (4, 5):
        N = kappa*s
        pts = chains(N)['ones']
        vA, lA = faceA(pts)
        r = faceC(pts, kappa, s, 'plusj')
        if r:
            vC, lC = r
            print(f"ones k={kappa} s={s}: v3(schur)={vC-vA} net/C={(vC-lC)/C(N):+.3f}")

print("\n=== Face BD: block-diagonal baseline vs full chain (ones) ===")
for (kappa, s) in ((4, 4), (5, 4), (4, 6)):
    N = kappa*s
    pts = chains(N)['ones']
    vA, lA = faceA(pts)
    vD, lD = faceBD(pts, kappa, s)
    print(f"kappa={kappa} s={s}: sum-window v3={vD} ({vD/vA:.3f} of chain v3)  window net/C(full)={(vD-lD)/C(N):+.3f} vs chain {(vA-lA)/C(N):+.3f}")

print("\n=== kappa*c1 VERDICT (c1=0.93 K01 banked; need kappa*c1>1.02, i.e. kappa>1.10) ===")
for nm, rows in best.items():
    mx = max(rows)
    print(f"{nm}: max interaction kappa_int = {mx[0]:.3f} at (k,s)=({mx[1]},{mx[2]})  -> kappa*c1 = {mx[0]*c1:.3f}")
print("pair-shift engine kappa_pair = C(N,2)/C(N+1,3) = 3/(N+1): N=12: %.2f  N=24: %.2f" % (3/13, 3/25))

print("\n=== ADDENDUM: rider cross-block table + BD own-cubic normalization ===")
T = block_table(chains(16)['rid+1'], 4, 4)
print("rid+1 kappa=4 s=4: [min v3 (mean entry net)]")
for i in range(4):
    row = f"{i:3d} "
    for j in range(4):
        mn, net, n, z = T[(i, j)]
        row += ("  ZERO(16)      " if mn is None else f"  {mn:4d}({net:+6.1f})")
    print(row)
print("law (i>j) formula C(js+1,2)+jumps: 0,10,36 -> measured:",
      [T[(i, j)][0] for i in range(1, 4) for j in range(0, i)])
for (kappa, s) in ((4, 4), (5, 4), (4, 6)):
    N = kappa*s
    pts = chains(N)['ones']
    vA, lA = faceA(pts)
    vD, lD = faceBD(pts, kappa, s)
    own = kappa*math.comb(s+1, 3)
    print(f"BD kappa={kappa} s={s}: own cubic sum kC(s+1,3)={own}  net={vD-lD:+.1f}  net/own={(vD-lD)/own:+.3f}  (chain net/own-cubic={(vA-lA)/own:+.3f})")
# jump harvest: extra div vs net improvement, riders vs ones
for N in (12, 24):
    vo, lo = faceA(chains(N)['ones']); vr, lr = faceA(chains(N)['rid+1'])
    print(f"N={N}: rid+1 extra div/C={(vr-vo)/C(N):+.3f}  extra net/C={(vr-lr)-(vo-lo):+.3f}/C={((vr-lr)-(vo-lo))/C(N):+.4f} (mirror eats {1-((vr-lr)-(vo-lo))/(vr-vo):.0%})")
