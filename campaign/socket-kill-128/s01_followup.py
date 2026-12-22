#!/usr/bin/env python3
# S01 follow-up: verify aux<->raw identity, degeneracy cause, W-ride at fixed s.
import math
from fractions import Fraction
PREC = 70; MM = 3**PREC
L4 = 0
for k in range(1, PREC+10):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    t = pow(3, k-v, MM) * pow(k2, -1, MM) % MM
    L4 = (L4 + (t if k % 2 else -t)) % MM
ustar = L4 // 3

def v3i(x):
    x = abs(x); v = 0
    while x and x % 3 == 0: x //= 3; v += 1
    return v if x else 10**6
def log3i(x):
    x = abs(x); b = x.bit_length()
    if b > 400: return ((b-400) + math.log2(x >> (b-400))) / math.log2(3)
    return math.log(x, 3)
def bareiss(mat):
    n = len(mat); mat = [r[:] for r in mat]
    if n == 1: return mat[0][0]
    sign = 1; prev = 1
    for i in range(n-1):
        if mat[i][i] == 0:
            for r in range(i+1, n):
                if mat[r][i] != 0: mat[i], mat[r] = mat[r], mat[i]; sign = -sign; break
            else: return 0
        mi = mat[i]
        for r in range(i+1, n):
            mr = mat[r]
            for c in range(i+1, n):
                mr[c] = (mr[c]*mi[i] - mr[i]*mi[c]) // prev
            mr[i] = 0
        prev = mat[i][i]
    return sign*mat[-1][-1]
def plog(u, W):
    M = 3**W; u %= M; x = u-1
    if x == 0: return 0
    vx = v3i(x); xu = x // 3**vx
    s = 0; t = 1
    while True:
        vt = v3i(t); e = t*vx-vt
        if e >= W: break
        tu = t // 3**vt
        term = pow(3, e, M)*pow(xu, t, M) % M * pow(tu, -1, M) % M
        if t % 2 == 0: term = -term
        s = (s+term) % M; t += 1
    return s
def etree_window(j, W, s):
    e = j*ustar % 3**W
    pts = []
    for v in range(W-s+1, W+1):
        parent = e % 3**(v-1); dp = (e // 3**(v-1)) % 3
        pts += [e % 3**v, parent+(1-dp)*3**(v-1), parent+2*3**(v-1)]
    seen = []
    for p in pts:
        if p not in seen: seen.append(p)
    return seen

CH = [(4111, 22), (10363, 25), (5215, 27)]
# 1) identity check: aux components vs raw components (nonzero cases)
print("== 1. aux vs raw identity (v3 and size components) ==")
from math import factorial
cases = [(5215, 27, 8, 17), (4111, 22, 6, 13)]
for j, W, s, m in cases:
    nodes = etree_window(j, W, s)[:m]
    m = len(nodes)
    logsN = [plog(x, W) for x in nodes]
    z = min(v3i(l) for l in logsN)
    fam = sorted([(i, jj) for i in range(9) for jj in range(9) if i+jj <= 4], key=lambda c: (c[0]+c[1], -c[1])) + [(5,0),(0,5),(6,0),(0,6)]
    fam = fam[:m]
    A = bareiss([[math.comb(x, i)*math.comb(l//3**z, jj) for (i, jj) in fam] for x, l in zip(nodes, logsN)])
    DL = bareiss([[x**i*l**jj for (i, jj) in fam] for x, l in zip(nodes, logsN)])
    fv = sum(v3i(factorial(i))+v3i(factorial(jj)) for (i, jj) in fam)
    fl = sum(log3i(factorial(i))+log3i(factorial(jj)) for (i, jj) in fam)
    print(f" champ {j} s={s} m={m} z={z}: v3(aux)={v3i(A)} vs v3(raw)-fv={v3i(DL)-fv} | l3(aux)={log3i(A):.1f} vs l3(raw)-fl={log3i(DL)-fl:.1f} | 3^{z*sum(jj for _,jj in fam)} factor")

# 2) degeneracy: 5215 s=6 m=13 raw Laurent = 0 exactly? rank? via fractions
print("\n== 2. degeneracy diagnosis (5215 s=6, m=13) ==")
nodes = etree_window(5215, 27, 6)[:13]
logsN = [plog(x, 27) for x in nodes]
print(" nodes:", len(set(nodes)), "distinct;", len(set(logsN)), "distinct logs")
fam = sorted([(i, jj) for i in range(9) for jj in range(9) if i+jj <= 4], key=lambda c: (c[0]+c[1], -c[1]))[:13]
Mat = [[x**i*l**jj for (i, jj) in fam] for x, l in zip(nodes, logsN)]
# exact rank via fraction elimination
import copy
F = [[Fraction(e) for e in row] for row in Mat]
rank = 0; rr = 0
for cc in range(13):
    piv = None
    for r in range(rr, 13):
        if F[r][cc] != 0: piv = r; break
    if piv is None: continue
    F[rr], F[piv] = F[piv], F[rr]
    for r in range(rr+1, 13):
        f = F[r][cc]/F[rr][cc]
        for c2 in range(cc, 13): F[r][c2] -= f*F[rr][c2]
    rr += 1; rank += 1
print(" exact rank (raw Laurent, 13x13):", rank)
# is log affine in x on window? check l = a*x+b fit on 4 points
from itertools import combinations
aff = True
for (a1, b1), (a2, b2), (a3, b3) in combinations(range(4), 3):
    if (logsN[a2]-logsN[a1])*(nodes[a3]-nodes[a1]) != (logsN[a3]-logsN[a1])*(nodes[a2]-nodes[a1]):
        aff = False
print(" log affine in x on first 4 nodes:", aff)
# pairwise v3 structure
pv = [v3i(nodes[b]-nodes[a]) for a in range(13) for b in range(a+1, 13)]
lv = [v3i((logsN[b]-logsN[a]) % 3**27) for a in range(13) for b in range(a+1, 13)]
print(" pair v3(x-y) min/mean/max:", min(pv), sum(pv)/len(pv), max(pv), "| pair v3(l-l') min/mean:", min(lv), round(sum(lv)/len(lv), 2))

# 3) W-ride at fixed s=6: square-ish families that survive on all three champions
print("\n== 3. W-ride: fixed s=6, m=13, family Lau(3)+corners; alt families on degenerate ones ==")
for j, W in CH:
    nodes = etree_window(j, W, 6)[:13]
    logsN = [plog(x, W) for x in nodes]
    z = min(v3i(l) for l in logsN)
    for fname, fam in [("Lau3+c", sorted([(i, jj) for i in range(9) for jj in range(9) if i+jj <= 4], key=lambda c: (c[0]+c[1], -c[1]))[:13]),
                       ("sq3+Lau2", [(i, jj) for i in range(3) for jj in range(3)] + [(3,0),(0,3),(2,1),(1,2)])]:
        A = bareiss([[math.comb(x, i)*math.comb(l//3**z, jj) for (i, jj) in fam] for x, l in zip(nodes, logsN)])
        if A != 0:
            print(f" champ {j} W={W} {fname}: v3={v3i(A)} l3={log3i(A):.1f} sep={v3i(A)-log3i(A):.1f} nz")
        else:
            print(f" champ {j} W={W} {fname}: DEGENERATE")
