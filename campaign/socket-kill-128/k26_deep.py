#!/usr/bin/env python3
# K26 deep extension: unit-clean deep champions, FULL s=8 windows at w=17..27.
from math import log, lgamma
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
def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v
def clean_depth(j, cap):
    E = (j * ustar) % 3**cap; d = 0; x = E
    while d < cap and x % 3 <= 1: x //= 3; d += 1
    return d, E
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
def lmat(nodes, cols, P):
    Mp = 3**P
    Ls = [plog(z, P) for z in nodes]
    return [[pow(z, a, Mp) * pow(L, b, Mp) % Mp for (a, b) in cols] for z, L in zip(nodes, Ls)]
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
def l3fact(m): return lgamma(m + 1) / log(3)

deep = [4111, 10363, 5215]
for j in deep:
    d, E = clean_depth(j, 40)
    r = 0; i = 1
    while (E // 3**i) % 3 == 0: r += 1; i += 1
    print(f"champion j={j}: D={d} lam0={r+1}")
print()
print("=== FULL s=8 deep windows (reduced P=w): sep / det=0 / V-S margin ===")
for s in (6, 8):
    for w in range(17, 28):
        j = next(x for x in deep if clean_depth(x, 40)[0] >= w)
        nodes = ccluster(j, s, w, True); m = len(nodes)
        V = sum(v3(nodes[i]-nodes[jj]) for i in range(m) for jj in range(i))
        S = m*w + l3fact(m)
        out = []
        for fname, ff in (('VDM', fam_vdm), ('LAU', fam_lau)):
            D = bareiss(lmat(nodes, ff(m), w))
            out.append(f"{fname}: {'det=0' if D==0 else f'sep {v3(D)-log(abs(D),3):+.2f}'}")
        print(f" s={s} w={w:2d} j={j:5d} m={m}: V-S={V-S:+8.1f} | " + " | ".join(out))
