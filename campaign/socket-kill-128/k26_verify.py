#!/usr/bin/env python3
# K26 verification: independent det engine (sympy Berkowitz) on flagged cells + log-diff law census.
from math import log, lgamma
import sympy

PREC = 131; M = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * inv(k2, M) % M
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M; k += 1
ustar = L4 // 3
assert ustar % 3**20 == 235352482

def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

def clean_depth(j, cap):
    E = (j * ustar) % 3**cap; d = 0; x = E
    while d < cap and x % 3 <= 1: x //= 3; d += 1
    return d, E

uchamp = {}
for j in range(1, 4001):
    if j % 3 != 1: continue
    d, _ = clean_depth(j, 18)
    for w in range(1, d + 1): uchamp.setdefault(w, j)

def plog(z, P):
    Mp = 3**P; t = (z - 1) % Mp
    if t == 0: return 0
    lam = v3(t); tot = 0; k = 1
    while True:
        e = 0; k2 = k
        while k2 % 3 == 0: k2 //= 3; e += 1
        if k * lam - e >= P: break
        m2 = 3**(P + e + 2)
        num = pow(t, k, m2); num //= 3**e
        tot = (tot + num * inv(k2, Mp)) % Mp if k % 2 == 1 else (tot - num * inv(k2, Mp)) % Mp
        k += 1
        if k > 4 * P + 60: break
    return tot % Mp

def ccluster(j, s, w, doom=False):
    E = (j * ustar) % 3**(w + 1)
    nodes = [E % 3**(w - s)]
    for v in range(w - s + 1, w + 1):
        nodes.append((E % 3**(v - 1)) + 3**(v - 1))
        if doom: nodes.append((E % 3**(v - 1)) + 2 * 3**(v - 1))
    return nodes

def fam_vdm(m):  return [(a, 0) for a in range(m)]
def fam_lau(m):
    cols = []; d = 0
    while len(cols) < m:
        for a in range(d, -1, -1):
            cols.append((a, d - a))
            if len(cols) == m: break
        d += 1
    return cols
def fam_rect(m):
    B = max(1, int(round(m**0.5)) - 1); A = (m + B) // (B + 1) - 1
    cols = []; b = 0
    while len(cols) < m:
        for a in range(0, A + 1):
            cols.append((a, b))
            if len(cols) == m: break
        b += 1
    return cols
def fam_logv(m): return [(0, b) for b in range(m)]

def lmat(nodes, cols, P):
    Mp = 3**P
    Ls = [plog(z, P) for z in nodes]
    return [[pow(z, a, Mp) * pow(L, b, Mp) % Mp for (a, b) in cols] for z, L in zip(nodes, Ls)]

def sdet(mat):
    return int(sympy.Matrix(mat).det(method='berkowitz'))

def bareiss(A):
    n = len(A); A = [r[:] for r in A]; sign = 1; prev = 1
    if n == 1: return A[0][0]
    for i in range(n - 1):
        if A[i][i] == 0:
            for r in range(i + 1, n):
                if A[r][i] != 0: A[i], A[r] = A[r], A[i]; sign = -sign; break
            else: return 0
        for r in range(i + 1, n):
            Ai = A[i]; Ar = A[r]
            for c in range(i + 1, n):
                Ar[c] = (Ar[c] * Ai[i] - Ar[i] * Ai[c]) // prev
            Ar[i] = 0
        prev = A[i][i]
    return sign * A[-1][-1]

print("=== A) INDEPENDENT VERIFICATION (sympy berkowitz) of flagged cells ===")
cases = [
    (False,'LOGV',6,12),(False,'LOGV',8,16),(True,'LOGV',6,14),
    (False,'VDM',4,14),(False,'VDM',6,11),(False,'VDM',6,12),(True,'VDM',4,8),(True,'VDM',6,14),(True,'VDM',8,15),
    (False,'LAU',4,14),(False,'LAU',4,16),(False,'LAU',5,14),(True,'LAU',6,11),(True,'LAU',7,12),(True,'LAU',8,13),
    (True,'RECT',4,9),(True,'RECT',6,11),(True,'RECT',8,16),(False,'RECT',6,16),
]
FF = {'VDM':fam_vdm,'LAU':fam_lau,'RECT':fam_rect,'LOGV':fam_logv}
for doom,fname,s,w in cases:
    j = uchamp[w]; nodes = ccluster(j, s, w, doom); m = len(nodes)
    mat = lmat(nodes, FF[fname](m), w)
    D1 = bareiss(mat); D2 = sdet(mat)
    ok = "MATCH" if D1 == D2 else "*** MISMATCH ***"
    if D2 == 0:
        print(f" {'FULL' if doom else 'CLEAN'} {fname} s={s} w={w}: bareiss={D1} sympy=0  {ok}  -> TRUE det=0")
    else:
        print(f" {'FULL' if doom else 'CLEAN'} {fname} s={s} w={w}: v3={v3(D2)} sep={v3(D2)-log(abs(D2),3):+.3f} unit={abs(D2)//3**v3(D2)}  {ok}")

print("\n=== B) LOG-DIFFERENCE LAW CENSUS: v3(log zu - log zv) =? c = v3(zu - zv) ===")
tot = 0; exact = 0; ge = 0
for s in (6, 7, 8):
    for w in (12, 14, 16):
        for doom in (False, True):
            j = uchamp[w]; nodes = ccluster(j, s, w, doom)
            Ls = [plog(z, w) for z in nodes]
            for i in range(len(nodes)):
                for jj in range(i):
                    c = v3(nodes[i] - nodes[jj]); dl = Ls[i] - Ls[jj]
                    if dl == 0: continue
                    tot += 1; g = v3(dl)
                    if g == c: exact += 1
                    if g >= c: ge += 1
print(f" pairs tested {tot}: v3(log-diff) == c exactly {exact}, >= c: {ge}  (law: >= c always, == c typical)")

print("\n=== C) realized v3(reduced det) vs spanning-elimination sum_v(v-1) vs V=SumPairs (FULL s=8) ===")
for s in (4, 6, 8):
    for w in (14, 16):
        j = uchamp[w]; nodes = ccluster(j, s, w, True); m = len(nodes)
        # spanning-elimination dividend: nodes sorted by level; node level = w-s (base), w-s+1..w (two per level)
        # depth of node to base = v3(node - base)
        span = sum(v3(x - nodes[0]) for x in nodes[1:])
        V = sum(v3(nodes[i]-nodes[jj]) for i in range(m) for jj in range(i))
        S = m*w + lgamma(m+1)/log(3)
        for fname in ('VDM','LAU'):
            D = sdet(lmat(nodes, FF[fname](m), w))
            r = f"v3={v3(D)} sep={v3(D)-log(abs(D),3):+.2f}" if D != 0 else "det=0"
            print(f" FULL {fname} s={s} w={w} m={m}: span={span} V={V} S={S:.1f} V-S={V-S:+.1f} | {r}")
