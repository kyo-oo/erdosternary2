#!/usr/bin/env python3
# K04 — Laurent interpolation-determinant port (SK-128, wave K). All numbers exact big-int.
import math, time
T0 = time.time()

def v3i(x):
    x = abs(x)
    if x == 0: return 10**6
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

def log3i(x):
    x = abs(x)
    if x == 0: return float('-inf')
    b = x.bit_length()
    if b > 200: return ((b-200) + math.log2(x >> (b-200))) / math.log2(3)
    return math.log(x, 3)

# ---- u* ladder (DOSSIER §1 verbatim structure) ----
PREC = 135; MM = 3**PREC
L4 = 0
for k in range(1, PREC+5):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    t = pow(3, k-v, MM) * pow(k2, -1, MM) % MM
    L4 = (L4 + (t if k % 2 else -t)) % MM
ustar = L4 // 3
assert ustar % 3**20 == 235352482, "u* mod 3^20 mismatch"

def pexp(x, W):
    M = 3**W; x %= M
    if x == 0: return 1 % M
    vx = v3i(x); xu = x // 3**vx
    s = 1 % M; k = 1; vfac = 0; kfu = 1
    while True:
        kp = k
        while kp % 3 == 0: kp //= 3; vfac += 1
        kfu = kfu * kp % M
        e = k*vx - vfac
        if e >= W: break
        s = (s + pow(3, e, M) * pow(xu, k, M) % M * pow(kfu, -1, M)) % M
        k += 1
    return s

def plog(u, W):
    # Iwasawa log on Z_3^x; for u = 2 mod 3, log u := log(u^2)/2 = log(-u)
    M = 3**W; u %= M
    if u % 3 == 0: raise ValueError("non-unit")
    if u % 3 != 1: return plog(u*u % M, W) * pow(2, -1, M) % M
    x = (u-1) % M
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

def detL(nodes, logs, cols, W):
    M = 3**W
    return bareiss([[pow(nodes[v], i, M) * pow(logs[v], j, M) % M for (i, j) in cols]
                    for v in range(len(nodes))])

RIDERS = [1, -1, 5, -5, 7, -7]
FAM6 = {'VdM6': [(i,0) for i in range(6)],
        'Lau2': [(0,0),(1,0),(2,0),(0,1),(1,1),(0,2)],
        'lgmx': [(0,0),(1,0),(0,1),(0,2),(0,3),(0,4)],
        'lgVd': [(0,j) for j in range(6)]}

print("== receipts ==")
print("u* mod 3^20 =", ustar % 3**20, "| exp(3u*)=4 mod 3^40:", pexp(3*ustar, 40) == 4)

# ================= GRID A: pi-riders =================
print("\n== GRID A: pi_a=m/(2u*) (M12 C3 nodes), 6x6, W=8..16 ==")
for W in range(8, 17):
    M = 3**W; inv2u = pow(2*ustar % M, -1, M)
    nodes = [m*inv2u % M for m in RIDERS]
    logs = [plog(x, W) for x in nodes]
    if W == 16:
        print(" v3(log pi_a):", [v3i(l) for l in logs])
        print(" sum v3(pi_a-pi_b):", sum(v3i(nodes[b]-nodes[a]) for a in range(6) for b in range(a+1,6)),
              "| sum v3(log_a-log_b):", sum(v3i((logs[b]-logs[a]) % M) for a in range(6) for b in range(a+1,6)))
        print(" dual exp(2log(pi))=pi^2 mod 3^14:", all(pexp(2*logs[a], W-2) == nodes[a]*nodes[a] % 3**(W-2) for a in range(6)))
    out = []
    for nm, cols in FAM6.items():
        D = detL(nodes, logs, cols, W)
        out.append(f"{nm} v3={v3i(D):2d} l3={log3i(D):7.2f} sep={v3i(D)-log3i(D):7.2f}")
    print(f"W={W:2d} " + " | ".join(out))

# ================= GRID B1: exp-riders =================
print("\n== GRID B1: nodes 4^m, log-entries u**m (=log3(4^m)/3, I29), 6x6, W=8..16 ==")
for W in range(8, 17):
    M = 3**W
    nodes = [pow(4, t, M) for t in RIDERS]
    logs = [ustar*t % M for t in RIDERS]
    if W == 16:
        print(" sum v3(4^a-4^b) [LTE 1+v3(m_ab)]:", sum(v3i((nodes[b]-nodes[a]) % M) for a in range(6) for b in range(a+1,6)),
              "| sum v3(log_a-log_b):", sum(v3i((logs[b]-logs[a]) % M) for a in range(6) for b in range(a+1,6)))
    out = []
    for nm, cols in FAM6.items():
        D = detL(nodes, logs, cols, W)
        out.append(f"{nm} v3={v3i(D):2d} l3={log3i(D):7.2f} sep={v3i(D)-log3i(D):7.2f}")
    print(f"W={W:2d} " + " | ".join(out))

# ================= GRID B2: n-family, t=1..N =================
print("\n== GRID B2: exp face t=1..N, cols all (i,j) i+j<=n; N=(n+1)(n+2)/2 ==")
print(" refs per n: VdMsum=Sum(1+v3(tb-ta)) [power-cluster grade], logsum=Sum v3(tb-ta), rc=logsum/(N-1) [row-cong lemma]")
for n in range(3, 9):
    N = (n+1)*(n+2)//2
    cols = [(i, j) for i in range(n+1) for j in range(n+1-i)]
    vcols = [(i,0) for i in range(N)]
    lcols = [(0,j) for j in range(N)]
    vdmsum = sum(1 + v3i(b-a) for a in range(1, N+1) for b in range(a+1, N+1))
    logsum = vdmsum - N*(N-1)//2
    fv = sum(v3i(math.factorial(i)) + v3i(math.factorial(j)) for (i,j) in cols)
    fl = sum(log3i(math.factorial(i)) + log3i(math.factorial(j)) for (i,j) in cols)
    Ws = range(8, 17) if n <= 5 else (8, 11, 14, 16)
    for W in Ws:
        M = 3**W
        nodes = [pow(4, t, M) for t in range(1, N+1)]
        logs = [ustar*t % M for t in range(1, N+1)]
        DL = detL(nodes, logs, cols, W)
        DV = detL(nodes, logs, vcols, W)
        DN = detL(nodes, logs, lcols, W)
        sL, sV, sN = v3i(DL)-log3i(DL), v3i(DV)-log3i(DV), v3i(DN)-log3i(DN)
        sepN = (v3i(DL)-fv) - (log3i(DL)-fl)
        print(f"n={n} N={N:2d} W={W:2d} | Lau v3={v3i(DL):3d} l3={log3i(DL):8.2f} sep={sL:8.2f} sepN={sepN:8.2f}"
              f" | VdM v3={v3i(DV):3d} sep={sV:8.2f} | lgVd v3={v3i(DN):3d} sep={sN:8.2f}")
    print(f"   refs n={n}: VdMsum={vdmsum} logsum={logsum} rc={logsum/(N-1):.2f} facdiv v3={fv} l3={fl:.2f}")

# ================= GRID B2c: clustered t = 1+9s =================
print("\n== GRID B2c: clustered t=1+9s (s=0..N-1), Laurent cols, W=12,16 ==")
for n in (3, 4, 5):
    N = (n+1)*(n+2)//2
    cols = [(i, j) for i in range(n+1) for j in range(n+1-i)]
    for W in (12, 16):
        M = 3**W
        nodes = [pow(4, 1+9*s, M) for s in range(N)]
        logs = [ustar*(1+9*s) % M for s in range(N)]
        DL = detL(nodes, logs, cols, W)
        DV = detL(nodes, logs, [(i,0) for i in range(N)], W)
        print(f"n={n} N={N:2d} W={W:2d} | Lau v3={v3i(DL):3d} l3={log3i(DL):8.2f} sep={v3i(DL)-log3i(DL):8.2f}"
              f" | VdM v3={v3i(DV):3d} sep={v3i(DV)-log3i(DV):8.2f}")

# ================= GRID C: champion 5215 =================
print("\n== GRID C: champion 5215 (unit-clean), truncation cluster, W=16 ==")
W = 16; M = 3**W
e = 5215*ustar % M
dig = [(e // 3**w) % 3 for w in range(W)]
print("digits 5215*u*:", "".join(map(str, dig)))
nodesD, lev = [], []
for w in range(2, W+1):
    nd = e % 3**w
    if dig[w-1] != 0: nodesD.append(nd); lev.append(w)
print("distinct truncation nodes at levels:", lev)
logsC = [plog(x, W) for x in nodesD]
print("v3(node-1) (=zero-run):", [v3i(x-1) for x in nodesD])
print("v3(log node):          ", [v3i(l) for l in logsC])
k = min(6, len(nodesD))
if k >= 3:
    for nm, cols in [('Lau2', FAM6['Lau2'][:k]), ('VdM', FAM6['VdM6'][:k])]:
        if len(cols) == k:
            D = detL(nodesD[:k], logsC[:k], cols, W)
            print(f"  {nm}({k}x{k}) v3={v3i(D)} l3={log3i(D):.2f} sep={v3i(D)-log3i(D):.2f}")
# log-Vdm on champion nodes
if k >= 3:
    D = detL(nodesD[:k], logsC[:k], [(0,j) for j in range(k)], W)
    print(f"  lgVd({k}x{k}) v3={v3i(D)} l3={log3i(D):.2f} sep={v3i(D)-log3i(D):.2f}")

# other unit champions quick receipt
for j in (4111, 10363):
    x = j*ustar % M
    d0 = x % 3
    print(f"champion {j}: digit0={d0} unit={'yes' if d0==1 else 'no'}")
print("elapsed", round(time.time()-T0, 1), "s")
