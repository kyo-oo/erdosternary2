#!/usr/bin/env python3
# S01 — AUX-FORM INTEGRALITY: (A) why prod i!j! fails to divide the Laurent determinant;
# (B) the composite = aux binomial forms x tree-cluster grids. All exact big-int.
import math, time
T0 = time.time()

def v3i(x):
    x = abs(x); v = 0
    while x and x % 3 == 0: x //= 3; v += 1
    return v if x else 10**6

def log3i(x):
    x = abs(x)
    b = x.bit_length()
    if b > 200: return ((b-200) + math.log2(x >> (b-200))) / math.log2(3)
    return math.log(x, 3) / 1 if x else float('-inf')

def vp(x, p):
    x = abs(x); v = 0
    while x and x % p == 0: x //= p; v += 1
    return v if x else 10**6

def bareiss(mat):
    n = len(mat); mat = [r[:] for r in mat]
    if n == 1: return mat[0][0]
    sign = 1; prev = 1
    for i in range(n-1):
        if mat[i][i] == 0:
            for r in range(i+1, n):
                if mat[r][i] != 0:
                    mat[i], mat[r] = mat[r], mat[i]; sign = -sign; break
            else: return 0
        mi = mat[i]
        for r in range(i+1, n):
            mr = mat[r]
            for c in range(i+1, n):
                mr[c] = (mr[c]*mi[i] - mr[i]*mi[c]) // prev
            mr[i] = 0
        prev = mat[i][i]
    return sign*mat[-1][-1]

# ---- u* ladder (DOSSIER §1) ----
PREC = 70; MM = 3**PREC
L4 = 0
for k in range(1, PREC+10):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    t = pow(3, k-v, MM) * pow(k2, -1, MM) % MM
    L4 = (L4 + (t if k % 2 else -t)) % MM
ustar = L4 // 3
assert ustar % 3**20 == 235352482

def plog(u, W):
    M = 3**W; u %= M
    assert u % 3 == 1
    x = u - 1
    if x == 0: return 0
    vx = v3i(x); xu = x // 3**vx
    s = 0; t = 1
    while True:
        vt = v3i(t); e = t*vx - vt
        if e >= W: break
        tu = t // 3**vt
        term = pow(3, e, M) * pow(xu, t, M) % M * pow(tu, -1, M) % M
        if t % 2 == 0: term = -term
        s = (s + term) % M
        t += 1
    return s

def depth(j, cap=45):
    d = 0
    for w in range(1, cap+1):
        t = (j*ustar) % 3**w; ok = True
        for _ in range(w):
            if t % 3 == 2: ok = False; break
            t //= 3
        if ok: d = w
        else: break
    return d

# ============ PART A: THE DIAGNOSIS — why prod(i!j!) fails to divide ============
print("=== A. B2 Laurent grid (t=1..N, nodes 4^t, l=u*t), W=8: integrality audit ===")
print(" n  N | v3(D)  fv   v3N  | l3|D|  fl    R   | sepN | integral? | per-prime fail (v_p(prod)-v_p(D)) p=2,5,7,13 | 3free-fail= R-l3f(D)")
from math import factorial
for n in range(4, 11):
    N = (n+1)*(n+2)//2; W = 8; M = 3**W
    cols = [(i, j) for i in range(n+1) for j in range(n+1-i)]
    nodes = [pow(4, t, M) for t in range(1, N+1)]
    logs = [ustar*t % M for t in range(1, N+1)]
    D = bareiss([[pow(nodes[v], i, M)*pow(logs[v], j, M) % M for (i, j) in cols] for v in range(N)])
    PROD = 1
    for (i, j) in cols: PROD *= factorial(i)*factorial(j)
    fv = sum(v3i(factorial(i))+v3i(factorial(j)) for (i, j) in cols)
    fl = sum(log3i(factorial(i))+log3i(factorial(j)) for (i, j) in cols)
    R = fl - fv
    sepN = (v3i(D)-fv) - (log3i(D)-fl)
    integ = (D % PROD == 0)
    fails = [vp(PROD, p) - vp(D, p) for p in (2, 5, 7, 13)]
    print(f"{n:2d} {N:2d} | {v3i(D):5d} {fv:4d} {v3i(D)-fv:5d} | {log3i(D):7.1f} {fl:6.1f} {R:5.1f} | {sepN:6.1f} | {'YES' if integ else 'NO ':>3s} | 2:{fails[0]:4d} 5:{fails[1]:3d} 7:{fails[2]:3d} 13:{fails[3]:3d} | {R-(log3i(D)-v3i(D)):6.1f}")

# partial normalizations at n=8: which block fails
print("\n A2. n=8 W=8 partial normalizations (does the i-block / j-block alone divide?)")
n = 8; N = (n+1)*(n+2)//2; W = 8; M = 3**W
cols = [(i, j) for i in range(n+1) for j in range(n+1-i)]
nodes = [pow(4, t, M) for t in range(1, N+1)]
logs = [ustar*t % M for t in range(1, N+1)]
D = bareiss([[pow(nodes[v], i, M)*pow(logs[v], j, M) % M for (i, j) in cols] for v in range(N)])
Pi = 1; Pj = 1
for (i, j) in cols: Pi *= factorial(i); Pj *= factorial(j)
print(f"  v2(D)={vp(D,2)} v5={vp(D,5)} v7={vp(D,7)} | demand v2(Pi)={vp(Pi,2)} v2(Pj)={vp(Pj,2)} v3(Pi)={vp(Pi,3)} v3(Pj)={vp(Pj,3)}")
print(f"  i-block alone divides: {D % Pi == 0} | j-block alone divides: {D % Pj == 0} | v3(D)-v3(Pi)-v3(Pj)={v3i(D)-vp(Pi,3)-vp(Pj,3)}")

# rider + champion 6x6 Lau2 (K04's A/C grids)
print("\n A3. rider (4^m, m in +-1,+-5,+-7) & champion 5215 Lau2 6x6, W=16: integrality")
for name, tvals in [("rider", [1, -1, 5, -5, 7, -7])]:
    W = 16; M = 3**W
    nodes = [pow(4, t, M) for t in tvals]
    logs = [ustar*t % M for t in tvals]
    colsb = [(0,0),(1,0),(2,0),(0,1),(1,1),(0,2)]
    DL = bareiss([[pow(nodes[v], i, M)*pow(logs[v], j, M) % M for (i, j) in colsb] for v in range(6)])
    P = 4
    print(f"  {name}: Lau2 v3={v3i(DL)} |4 div D: {DL % 4 == 0}| v2(DL)={vp(DL,2)} (demand 2)")
W = 16; M = 3**W
e = 5215*ustar % M
nodesC, levC = [], []
for w in range(2, W+1):
    if (e // 3**(w-1)) % 3 != 0:
        nodesC.append(e % 3**w); levC.append(w)
logsC = [plog(x, W) for x in nodesC]
colsb = [(0,0),(1,0),(2,0),(0,1),(1,1),(0,2)]
DL = bareiss([[pow(nodesC[v], i, M)*pow(logsC[v], j, M) % M for (i, j) in colsb] for v in range(6)])
print(f"  champ 5215 Lau2 6x6: v3={v3i(DL)} |4 div D: {DL % 4 == 0}| v3(log nodes)={[v3i(l) for l in logsC]}")

# ============ PART B: THE COMPOSITE — aux binomial forms x E-tree window grids =====
print("\n=== B. COMPOSITE: aux forms C(x,i)*C(ltilde/3^z, j) on E-tree windows ===")
CH = [(5215, 27), (10363, 25), (4111, 22)]
for j, W in CH: assert depth(j) >= W, (j, depth(j))

def etree_window(j, W, s, doomed=True):
    e = j*ustar % 3**W
    Ls = list(range(W-s+1, W+1)); pts = []
    for v in Ls:
        parent = e % 3**(v-1); dp = (e // 3**(v-1)) % 3
        pts.append(e % 3**v)                       # path node
        pts.append(parent + (1-dp)*3**(v-1))       # clean sibling
        if doomed: pts.append(parent + 2*3**(v-1))  # doomed child
    seen = []
    for p in pts:
        if p not in seen: seen.append(p)
    return seen

def families(m):
    # column families of size m: Lau order then corners
    allc = [(i, jj) for i in range(9) for jj in range(9)]
    fam = sorted([c for c in allc if c[0]+c[1] <= 4], key=lambda c: (c[0]+c[1], -c[1]))
    fam = fam + [(5,0),(0,5),(6,0),(0,6)]
    return fam[:m]

print(" champ    W  s  m  z | AUX: v3(D)  l3|D|   sep  nz? | rawVdM sep | rawLau sepN(rat) | Polya[C(x,k)] sep | K05 -0.18s^3")
for j, W in CH:
    for s in ((4, 6, 8) if j == 5215 else (6,)):
        nodes = etree_window(j, W, s)
        m = len(nodes)
        if m < 6: continue
        logsN = [plog(x, W) for x in nodes]
        z = min(v3i(l) for l in logsN)
        cols = families(m)
        # AUX composite (integral by construction)
        A = [[math.comb(x, i)*math.comb(l//3**z, jj) for (i, jj) in cols] for x, l in zip(nodes, logsN)]
        DA = bareiss(A)
        sepA = v3i(DA) - log3i(DA)
        # raw VdM
        DV = bareiss([[x**k for k in range(m)] for x in nodes])
        sepV = v3i(DV) - log3i(DV)
        # raw Laurent normalized (rational promise) on same nodes+cols
        DL = bareiss([[x**i * l**jj for (i, jj) in cols] for x, l in zip(nodes, logsN)])
        fv = sum(v3i(factorial(i))+v3i(factorial(jj)) for (i, jj) in cols)
        fl = sum(log3i(factorial(i))+log3i(factorial(jj)) for (i, jj) in cols)
        sepN = (v3i(DL)-fv) - (log3i(DL)-fl)
        integL = (DL % (math.prod(factorial(i)*factorial(jj) for (i, jj) in cols)) == 0)
        # Polya repair
        DP = bareiss([[math.comb(x, k) for k in range(m)] for x in nodes])
        sepP = v3i(DP) - log3i(DP)
        print(f" {j:6d} {W:3d} {s:2d} {m:2d} {z:2d} | {v3i(DA):6d} {log3i(DA):8.1f} {sepA:7.1f} {DA!=0:d}   | {sepV:8.1f}   | {sepN:7.1f} int={'Y' if integL else 'N'} | {sepP:8.1f}        | {-0.18*s**3:6.1f}")

# B2: order ladder on 5215 s=8 grid: aux sep vs order n (i+j<=n), square families
print("\n B2. aux order ladder (champ 5215, s=8 window): families Lau(n) as far as m allows")
nodes = etree_window(5215, 27, 8)
logsN = [plog(x, 27) for x in nodes]
z = min(v3i(l) for l in logsN)
m = len(nodes)
print(f"  m={m} nodes, z={z}")
for n in range(2, 5):
    fam = [(i, jj) for i in range(n+1) for jj in range(n+1-i)]
    if len(fam) > m: break
    A = [[math.comb(x, i)*math.comb(l//3**z, jj) for (i, jj) in fam] for x, l in zip(nodes, logsN)]
    sub = nodes[:len(fam)]
    A = [[math.comb(x, i)*math.comb(l//3**z, jj) for (i, jj) in fam] for x, l in zip(sub, logsN[:len(fam)])]
    DA = bareiss(A)
    DL = bareiss([[x**i * l**jj for (i, jj) in fam] for x, l in zip(sub, logsN[:len(fam)])])
    fv = sum(v3i(factorial(i))+v3i(factorial(jj)) for (i, jj) in fam)
    fl = sum(log3i(factorial(i))+log3i(factorial(jj)) for (i, jj) in fam)
    print(f"  Lau({n}) m={len(fam)}: aux v3={v3i(DA):5d} l3={log3i(DA):8.1f} sep={v3i(DA)-log3i(DA):7.1f} nz={DA!=0} | raw sepN={((v3i(DL)-fv)-(log3i(DL)-fl)):7.1f} raw-int={DL % math.prod(factorial(i)*factorial(jj) for i,jj in fam)==0}")

# B3: carry profile — the built-in v3 of the aux columns (Kummer dividend)
print("\n B3. aux column carry profile (5215, s=6): mean v3 per column type over rows")
nodes = etree_window(5215, 27, 6)
logsN = [plog(x, 27) for x in nodes]
z = min(v3i(l) for l in logsN)
for (i, jj) in [(1,0),(2,0),(3,0),(0,1),(0,2),(0,3),(1,1),(2,2),(0,4)]:
    vals = [math.comb(x, i)*math.comb(l//3**z, jj) for x, l in zip(nodes, logsN)]
    print(f"  C(x,{i})*C(l/9,{jj}): mean v3 = {sum(v3i(v) for v in vals)/len(vals):5.2f}  (k={i},j={jj})")
print("elapsed", round(time.time()-T0, 1), "s")
