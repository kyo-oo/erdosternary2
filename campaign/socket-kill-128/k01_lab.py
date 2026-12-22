#!/usr/bin/env python3
# K01 — Pade surplus hunt lab. Read discipline: BRIEF/DOSSIER/M-INTEL/GSTMahlerSixExclusions only.
import math, random, itertools
from fractions import Fraction
import mpmath as mp
mp.mp.dps = 80

def v3(x):
    x = int(x)
    if x == 0: return 10**6
    x = abs(x); v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

def log3i(x):
    x = abs(int(x))
    if x == 0: return float('-inf')
    return float(mp.log(mp.mpf(x)))

def det_bareiss(Mat):
    n = len(Mat)
    M = [[int(Mat[i][j]) for j in range(n)] for i in range(n)]
    if n == 0: return 1
    sign = 1; prev = 1
    for k in range(n-1):
        if M[k][k] == 0:
            piv = None
            for r in range(k+1, n):
                if M[r][k] != 0: piv = r; break
            if piv is None: return 0
            M[k], M[piv] = M[piv], M[k]; sign = -sign
        for i in range(k+1, n):
            for j in range(k+1, n):
                M[i][j] = (M[i][j]*M[k][k] - M[i][k]*M[k][j]) // prev
            M[i][k] = 0
        prev = M[k][k]
    return sign * M[n-1][n-1]

# ---------------- Stage 0: u*, log(-2), riders, tree ----------------
P = 60; M3 = 3**P
L4 = 0
for k in range(1, P+8):
    v, k2 = 0, k
    while k2 % 3 == 0: k2 //= 3; v += 1
    L4 = (L4 + (1 if k % 2 == 1 else -1) * pow(3, k-v, M3) * pow(k2, -1, M3)) % M3
ustar = L4 // 3
assert ustar % 9 == 7 and ustar % 3**7 == 664 and ustar % 3**20 == 235352482
print("[S0] u* ok: %9=7, 3^7=664, 3^20=235352482")

K3 = 90; MK = 3**K3
logm2 = 0
for k in range(1, K3+8):
    v, k2 = 0, k
    while k2 % 3 == 0: k2 //= 3; v += 1
    logm2 = (logm2 - pow(3, k-v, MK) * pow(k2, -1, MK)) % MK
chk = (3*(ustar % MK) - 2*logm2) % MK
print("[S0] v3(3u*-2log(-2)) =", v3(chk), "(exact to precision)")

RIDERS = [1, -1, 5, -5, 7, -7]
def rho(m, w):
    Mw = 3**w
    return (m * pow((2*ustar) % Mw, -1, Mw)) % Mw

def tree_res(eps, d):
    Md = 3**d
    u = pow(ustar % Md, -1, Md)
    r = 0; up = 1
    for k in range(d):
        up = up * u % Md
        r = (r + eps[k] * pow(3, k, Md) * up) % Md
    return r
for d in (4, 8):
    S = set(tree_res(e, d) for e in itertools.product([0,1], repeat=d))
    print(f"[S0] census |M_{d}| = {len(S)}")

# ---------------- Stage 1: the 1-form Pade decode ----------------
def solve_frac(A, b):
    n = len(b)
    Aug = [row[:] + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if Aug[r][c] != 0)
        Aug[c], Aug[p] = Aug[p], Aug[c]
        pv = Aug[c][c]
        Aug[c] = [x / pv for x in Aug[c]]
        for r in range(n):
            if r != c and Aug[r][c] != 0:
                f = Aug[r][c]
                Aug[r] = [x - f*y for x, y in zip(Aug[r], Aug[c])]
    return [Aug[i][n] for i in range(n)]

def pade_log_coefs(n):
    A = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    b = [Fraction(0) for _ in range(n)]
    for idx, m in enumerate(range(n+1, 2*n+1)):
        for j in range(1, m+1):
            kq = m - j
            t = Fraction((-1)**(j+1), j)
            if kq == n: b[idx] -= t
            elif 0 <= kq < n: A[idx][kq] += t
    q = solve_frac(A, b) + [Fraction(1)]
    p = []
    for m in range(n+1):
        s = Fraction(0)
        for j in range(1, m+1):
            if m - j <= n: s += q[m-j] * Fraction((-1)**(j+1), j)
        p.append(s)
    return q, p

print("\n=== STAGE 1: 1-form decode: [n/n] Pade of log(1+z) at z=-3 ===")
print("n : v3(R) : [2n+1+v3(c_n)] : log3|R| : S1=v3-log3|R| : v3(D) : log3 D : S1_int=v3(DR)-log3|DR| : S1/n")
s1rows = []
for n in range(1, 9):
    q, p = pade_log_coefs(n)
    Q = sum(q[k]*Fraction((-3)**k) for k in range(n+1))
    P = sum(p[k]*Fraction((-3)**k) for k in range(n+1))
    den = 1
    for c in q + p: den = den*c.denominator // math.gcd(den, c.denominator)
    DQ = int(Q*den); DP = int(P*den)
    DR3 = (DQ*logm2 - DP) % MK
    vDR = v3(DR3); vR = vDR - v3(den)
    Qm = mp.mpf(Q.numerator)/mp.mpf(Q.denominator)
    Pm = mp.mpf(P.numerator)/mp.mpf(P.denominator)
    Rcm = Qm*(mp.log(2) + mp.pi*1j) - Pm
    aR = abs(Rcm)
    lR = float(mp.log(aR)/mp.log(3))
    lD = log3i(den)
    S1 = vR - lR
    S1i = vDR - (lD + lR)
    s1rows.append((n, vR, lR, S1, S1i))
    print(f"{n} : {vR:3d} : [{2*n+1}+{vR-(2*n+1):3d}] : {lR:9.3f} : {S1:9.3f} : {v3(den):2d} : {lD:7.2f} : {S1i:10.3f} : {S1/n:7.3f}")
# rates: v3-side vs size-side vs surplus
ns = [r[0] for r in s1rows]
rv = [r[1] for r in s1rows]; rs = [r[2] for r in s1rows]; ys = [r[3] for r in s1rows]
lin = lambda xs, yy: ((len(xs)*sum(x*y for x, y in zip(xs, yy)) - sum(xs)*sum(yy)) / (len(xs)*sum(x*x for x in xs) - sum(xs)**2))
a_v = lin(ns, rv); a_s = lin(ns, rs); a_1 = lin(ns, ys)
print(f"RATES: v3(R_n) ~ {a_v:.3f}n   log3|R_n| ~ {a_s:.3f}n   S1(n) ~ {a_1:.3f}n + c")
print(f"1-FORM SURPLUS FORMULA: c1 = v3-rate - size-rate = {a_v - a_s:.3f} per unit of Pade order (theory: 2*v3(z)-2*log3|z/(1+z)| = {2-2*math.log(1.5,3):.3f} at z=-3)")

# ---------------- Stage 2: grids, SYS-POLY (Vandermonde) ----------------
def grid_stats(points, label):
    n = len(points); div = 0; size = 0.0
    for i in range(n):
        for j in range(i+1, n):
            d = points[j] - points[i]
            div += v3(d); size += log3i(d)
    S = div - size
    print(f"{label:28s} N={n} v3={div:5d} log3|D|={size:9.2f} surplus={S:9.2f}  target n^3/6={(n**3)/6:7.1f}  S+Nest.reb={S+(n*n/2)*(math.log(n,3)-1.385):9.2f}")
    return n, div, size, S

print("\n=== STAGE 2: grid (a) rider Hermite (flat + multiplicity), SYS-POLY ===")
A1 = []
for w in range(4, 9):
    pts = [rho(m, w) for m in RIDERS]
    A1.append((w,) + grid_stats(pts, f"A1 riders-6 flat w={w}"))
sl = (A1[-1][4] - A1[0][4])/(A1[-1][0]-A1[0][0])
print(f"A1 slope = {sl:.2f} surplus/level  (M12 rider anchor: -15.39)")

ptsA2 = []
for m in (1, -1, 5, -5):
    r = rho(m, 8)
    ptsA2 += [r, r + 3**8]
grid_stats(ptsA2, "A2 riders-4 x2 coalescent w=8")

print("\n=== STAGE 3: grid (b) two-level (w and w/2) ===")
for (w, h) in ((6,3), (8,4)):
    ms = (1, -1, 5, -5)
    ptsB = [rho(m, h) for m in ms] + [rho(m, w) for m in ms]
    assert len(set(ptsB)) == 8
    grid_stats(ptsB, f"B-rider streams w={w} h={h}")
# tree two-level: y in M_h, x = min level-w descendant DIFFERING from y
for (w, h) in ((6,3), (8,4)):
    Mh = sorted(set(tree_res(e, h) for e in itertools.product([0,1], repeat=h)))
    ysel = [y for y in Mh if y != 0][:4]
    Mw = sorted(set(tree_res(e, w) for e in itertools.product([0,1], repeat=w)))
    ptsB = []
    for y in ysel:
        ptsB.append(y)
        ptsB.append(min(x for x in Mw if x % 3**h == y % 3**h and x != y))
    assert len(set(ptsB)) == 8, ptsB
    grid_stats(ptsB, f"B-tree w={w} h={h}")

print("\n=== STAGE 4: grid (c) tree-forced chains (truncations of one stream) ===")
def chain_exact(pts):
    n = len(pts); bad = 0; bonus = 0
    for i in range(n):
        for j in range(i+1, n):
            e = v3(pts[j]-pts[i]) - min(i+1, j+1)
            if e < 0: bad += 1
            if e > 0: bonus += e
    return bad, bonus

def chain_pts(eps, N):
    # truncations of the M_inf-limit xi=Sum eps_k 3^k u*^-(k+1); lift x_d += 3^d on integer
    # coincidence (zero ternary digit) so all N points stay DISTINCT, v3 >= min(d,d') preserved.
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

CH = {}
for N in range(4, 9):
    pts = chain_pts([1]*N, N)
    CH.setdefault('ones', []).append((N,) + grid_stats(pts, f"C all-ones chain N={N}"))
for name, eps in (("rand1", [1,0,1,1,0,0,1,0]), ("rand2", [0,1,0,0,1,1,0,1])):
    pts = chain_pts(eps, 8)
    CH[name] = [(8,) + grid_stats(pts, f"C {name} chain N=8")]
for m in RIDERS:
    pts = rider_chain(m, 8)
    CH.setdefault('riders', []).append((8,) + grid_stats(pts, f"C rider m={m:2d} chain N=8"))
# no-zero-digit control: search tree paths whose xi has no zero ternary digit in pos 1..7
_clean = []
for e in itertools.product([0,1], repeat=8):
    ok = True
    for d in range(2, 9):
        if (tree_res(e[:d], d) - tree_res(e[:d-1], d-1)) % 3**d == 0 or tree_res(e[:d], d) == tree_res(e[:d-1], d-1):
            pass
    xds = [tree_res(e[:d], d) for d in range(1, 9)]
    if len(set(xds)) == 8: _clean.append(e)
print(f"no-lift-needed (no zero-digit) tree paths: {len(_clean)}/256; example: {_clean[0] if _clean else None}")
if _clean:
    CH['clean'] = []
    for N in range(4, 9):
        pts = [tree_res(_clean[0][:d], d) for d in range(1, N+1)]
        CH['clean'].append((N,) + grid_stats(pts, f"C clean path chain N={N}"))
# exactness checks (levels 1-based: v3(x_i-x_j) vs min(i,j))
ones8 = chain_pts([1]*8, 8); rand8 = chain_pts([0,1,0,0,1,1,0,1], 8)
print("chain v3==min(i,j) exactness (bad,bonus): all-ones:", chain_exact(ones8), " rand:", chain_exact(rand8),
      " rider m=1:", chain_exact(rider_chain(1, 8)), " rider m=-5:", chain_exact(rider_chain(-5, 8)))
print("chain C(N+1,3) target: ", [math.comb(N+1, 3) for N in range(4, 9)])
# branch bundle: two paths splitting at level 2
e1 = [1,1] + [0]*6; e2 = [1,0] + [1]*6
p1 = [tree_res(e1[:d], d) for d in (5,6,7,8)]; p2 = [tree_res(e2[:d], d) for d in (5,6,7,8)]
ptsC2 = p1 + p2
if len(set(ptsC2)) < 8:
    ptsC2 = p1 + [x + 3**d for x, d in zip(p2, (5,6,7,8))]
grid_stats(ptsC2, "C2 branch-bundle (2 paths)")

print("\n=== STAGE 5: collapse law + census tax (literal grids) ===")
grid_stats([7, 21, 63, 97, 189, 265, 291], "CHAMPIONS literal (M12∩Z∩[0,300])")
M8 = sorted(set(tree_res(e, 8) for e in itertools.product([0,1], repeat=8)))
div = 0; size = 0.0; n = len(M8)
for i in range(n):
    for j in range(i+1, n):
        d = M8[j]-M8[i]; div += v3(d); size += log3i(d)
print(f"FULL TREE level 8: N=256 v3={div} log3|D|={size:.1f} surplus={div-size:.1f} (census tax)")
# j=7 own chain collapses
print("literal j=7 chain: 7 mod 3^d = ", [7 % 3**d for d in range(1, 5)], " -> CONSTANT (det=0): the Collapse Law")

# ---------------- Stage 6: SYS-TOWER (exp face) ----------------
print("\n=== STAGE 6: SYS-TOWER determinants f_i(x)=x^(i%3)*(4^(3^(i//3)x)-1)/3^(i//3+1) ===")
def T_s(s, x):
    return (pow(4, (3**s)*x) - 1) // 3**(s+1)
def tower_grid(points, label):
    N = len(points)
    Mat = [[points[j]**(i % 3) * T_s(i//3, points[j]) for j in range(N)] for i in range(N)]
    D = det_bareiss(Mat)
    v = v3(D); sz = log3i(D)
    divp = 0
    for i in range(N):
        for j in range(i+1, N):
            divp += v3(points[j]-points[i])
    srow = sum((i//3)+1 for i in range(N))
    print(f"{label:26s} N={N} v3(dD)={v:6d} [poly-div {divp} + row-tower {srow} = {divp+srow}] log3|D|={sz:12.1f} surplus={v-sz:12.1f}")
    return v, sz

pts = [rho(m, 6) for m in RIDERS]
tower_grid(pts, "TOWER A1 riders w=6")
pts = chain_pts([1]*6, 6)
tower_grid(pts, "TOWER C all-ones chain 6 (lifted)")
pts = [rho(m, 3) for m in (1,-1,5,-5)] + [rho(m, 6) for m in (1,-1,5,-5)]
tower_grid(pts, "TOWER B-rider w=6 h=3")

# ---------------- Stage 7: reflection rows (the banked compounding step) ----------------
print("\n=== STAGE 7: reflection law psi_s(x)=2T_2s(x)+T_(s+1)(x)-3T_s(x): v3 at x=1 and chain pts ===")
for s in (1, 2, 3):
    psi1 = 2*T_s(2*s, 1) + T_s(s+1, 1) - 3*T_s(s, 1)
    print(f"sigma={s}: v3(psi(1)) = {v3(psi1)}  (banked: >= {2*s+1})")
ch = chain_pts([1]*6, 6)
for s in (1, 2):
    vals = [v3(2*T_s(2*s, x) + T_s(s+1, x) - 3*T_s(s, x)) for x in ch]
    print(f"sigma={s}: v3(psi(x_d)) d=1..6: {vals} (banked floor {2*s+1}: universal?)")

# ---------------- Stage 8: fits for the conjectural lemma ----------------
print("\n=== STAGE 8: chain fits: S(N) = -a*C(N+1,3) + b*C(N,2) ===")
def comb(n, k): return math.comb(n, k)
print("chain  N : div/C(N+1,3) : net/C(N+1,3) : div/size : per-level loss")
for r in CH['ones'] + CH['clean']:
    N, nn, dv, sz, S = r
    print(f"        {N} : {dv/comb(N+1,3):.3f} : {S/comb(N+1,3):+.3f} : {dv/sz:.3f} : {S}")
rid = CH['riders']
print("riders N=8 div range:", min(r[2] for r in rid), "-", max(r[2] for r in rid),
      " net range:", min(r[4] for r in rid), "-", max(r[4] for r in rid),
      " mean net/C(9,3):", f"{sum(r[4] for r in rid)/6/84:+.3f}",
      f" mean div/C: {sum(r[2] for r in rid)/6/84:.3f}")
print("\n[done]")
