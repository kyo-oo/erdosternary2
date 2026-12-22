#!/usr/bin/env python3
# S04 part 2 — FIXED exp3 + degeneracy workarounds (Operation SK-128, Wave S)
import math, random
from fractions import Fraction

VINF = 1 << 30
def v3(n):
    if n == 0: return VINF
    n = abs(n); v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v
def inv(a, m): return pow(a, -1, m)
def l3(x): return math.log(abs(x), 3) if x else float('nan')
def sepn(D): return v3(D) - l3(D) if D else float('nan')

PREC = 46; MP = 3**PREC
L4 = 0
for k in range(1, PREC + 5):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    L4 = (L4 + (1 if k % 2 else -1) * pow(3, k - v, MP) * inv(k2, MP)) % MP
ustar = L4 // 3
assert ustar % 3**20 == 235352482

def clean_depth(x, W):
    for t in range(W):
        if (x // 3**t) % 3 > 1: return t
    return W
def digits3(x, W): return [(x // 3**t) % 3 for t in range(W)]
def E_list(w):
    E = [0]
    for t in range(w): E += [e + 3**t for e in E]
    return sorted(E)
def bareiss(mat):
    n = len(mat); A = [row[:] for row in mat]
    sign, prev = 1, 1
    for i in range(n - 1):
        if A[i][i] == 0:
            for r in range(i + 1, n):
                if A[r][i] != 0:
                    A[i], A[r] = A[r], A[i]; sign = -sign; break
            else: return 0
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                A[r][c] = (A[r][c]*A[i][i] - A[r][i]*A[i][c]) // prev
        prev = A[i][i]
    return sign * A[-1][-1]
def vdm(zs):
    p = 1
    for a in range(len(zs)):
        for b in range(a+1, len(zs)): p *= zs[b] - zs[a]
    return p

# ---- FIXED exp_3(3x) mod 3^WM: term = x^k * 3^(k-v3(k!)) * inv(k!/3^v3(k!)) ----
def exp3_3x(x, WM):
    M = 3**WM; s = 1 % M
    f2 = 1; v = 0              # f2 = k!/3^v3(k!), v = v3(k!)
    for k in range(1, 2*WM + 3):
        t = k
        while t % 3 == 0: t //= 3; v += 1
        f2 = (f2 * t) % M
        if k - v < WM:
            s = (s + pow(x % M, k, M) * pow(3, k - v, M) * inv(f2, M)) % M
    return s
print("receipt exp_3(3u*) == 4 mod 3^40:", exp3_3x(ustar, 40) == 4)
print("receipt exp_3(3u*) == 4 mod 3^30:", exp3_3x(ustar, 30) == 4)

ok1 = ok2 = ok3 = True
coef11 = None
for e in E_list(6):
    eps = digits3(e, 6); v = exp3_3x(e, 8)
    ok1 &= ((v//3) % 3 == eps[0])
    ok2 &= ((v//9) % 3 == (eps[1] + 2*eps[0]) % 3)
print("guard: Phi_1(e)=eps_0:", ok1, "| Phi_2(e)=(eps_1+2eps_0)%3:", ok2)
# Phi_3 must contain eps_0*eps_1 (nonlinear intro): fit Phi_3 = a*eps0+b*eps1+c*eps0*eps1+d
import itertools
eqs = []
for e in E_list(2):
    if e == 0: continue
    eps = digits3(e, 2); v = exp3_3x(e, 6)
    eqs.append((eps[0], eps[1], eps[0]*eps[1], (v//27) % 3))
print("Phi_3 on E_2 (eps0,eps1,eps0eps1,Phi3):", eqs)

print("\n=== B3 (fixed): census matrix [Phi_j(e)], rows E_w\\{0}, cols j=1..2^w-1 ===")
prev = None
for w in [2, 3, 4, 5]:
    n = 2**w - 1
    rows = []
    for e in E_list(w):
        if e == 0: continue
        v = exp3_3x(e, n + 2)
        rows.append([(v//3**j) % 3 for j in range(1, n+1)])
    D = bareiss(rows)
    s = f"v3={v3(D)} log3={l3(D):.2f} sep={sepn(D):.2f} |D|={abs(D)}" if D else "det=0 DEGENERATE"
    if prev and D:
        print(f"w={w} n={n}: {s} | dsep/dn={(sepn(D)-prev[1])/(n-prev[0]):.3f}")
    else:
        print(f"w={w} n={n}: {s}")
    if D: prev = (n, sepn(D))

print("\n=== B2fix: survivor window, SHIFTED cols (skip d constant cols), branch 12 mod 81 ===")
K = 15; MK = 3**K; uK = ustar % MK
surv = []; r = 0
for j in range(1, 200001):
    r = (r + uK) % MK
    d = 0; x = r
    while x % 3 <= 1 and d < K: x //= 3; d += 1
    if d >= 8: surv.append((j, d))
survivors = [j for j, d in surv]
win = sorted(j for j in survivors if j % 81 == 12)[:16]
print("window:", win)
V = vdm(win)
print(f"window VdM(16): v3={v3(V)} log3={l3(V):.2f} sep={sepn(V):.2f}")
for n in [8, 12, 16]:
    WM = n + 6
    rows = []
    for m in win[:n]:
        v = pow(4, m, 3**WM)
        rows.append([(v//3**j) % 3 for j in range(5, 5+n)])   # skip 4 constant cols
    D = bareiss(rows)
    s = f"v3={v3(D)} log3={l3(D):.2f} sep={sepn(D):.2f} |D|={abs(D)}" if D else "det=0"
    print(f"shifted-cols n={n}: {s}")

print("\n=== B2c: LADDER grid (one survivor per depth 4..19), cols j=1..n ===")
byd = {}
for j, d in surv:
    if d not in byd: byd[d] = j
ladder = [byd[d] for d in range(4, 20) if d in byd][:16]
print("ladder:", ladder, "depths:", [byd.get(d) for d in range(4,20)])
for n in [8, 12, 16]:
    if n > len(ladder): break
    WM = n + 2
    rows = []
    for m in ladder[:n]:
        v = pow(4, m, 3**WM)
        rows.append([(v//3**j) % 3 for j in range(1, n+1)])
    D = bareiss(rows); Vn = vdm(ladder[:n])
    s = f"v3={v3(D)} log3={l3(D):.2f} sep={sepn(D):.2f} |D|={abs(D)}" if D else "det=0"
    print(f"n={n}: Phi: {s} | VdM: v3={v3(Vn)} log3={l3(Vn):.2f} sep={sepn(Vn):.2f}")

print("\n=== B1: champion grid, det values ===")
champs = [2037,6111,4111,12333,36999,10363,31089,5215,15645,46935,140805]
for n in range(4, 12):
    WM = n + 2
    rows = []
    for m in champs[:n]:
        v = pow(4, m, 3**WM)
        rows.append([(v//3**j) % 3 for j in range(1, n+1)])
    D = bareiss(rows)
    print(f"n={n}: " + (f"det={D} v3={v3(D)} log3={l3(D):.2f} sep={sepn(D):.2f}" if D else "det=0"))

print("\n=== C-iii fix: champion path deduped (distinct residues) ===")
path = [(2037*ustar) % 3**(w+1) for w in range(26)]
ded = []
for w, p in enumerate(path):
    if not ded or p != ded[-1][1]:
        ded.append((w, p))
print("distinct path nodes (w, e):", ded[:14], "... total", len(ded))
dpath = [p for w, p in ded]
for L in [6, 8, 12, 16, 20]:
    if L > len(dpath): break
    V = vdm(dpath[:L])
    print(f"path VdM L={L}: v3={v3(V)} log3={l3(V):.2f} sep={sepn(V):.2f}")
print("-- Phi-matrix on deduped path nodes (rows e_a, cols j=1..n) --")
for n in [6, 8, 12]:
    if n > len(dpath): break
    rows = []
    for e in dpath[:n]:
        v = exp3_3x(e, n + 2)
        rows.append([(v//3**j) % 3 for j in range(1, n+1)])
    D = bareiss(rows)
    print(f"n={n}: " + (f"v3={v3(D)} log3={l3(D):.2f} sep={sepn(D):.2f} |D|={abs(D)}" if D else "det=0"))
print("-- e-grid: Phi-matrix on clean E_8 rows (first n), cols j=1..n, for contrast --")
E8 = E_list(8)
for n in [8, 16]:
    rows = []
    for e in E8[1:n+1]:
        v = exp3_3x(e, n + 2)
        rows.append([(v//3**j) % 3 for j in range(1, n+1)])
    D = bareiss(rows)
    print(f"n={n}: " + (f"v3={v3(D)} log3={l3(D):.2f} sep={sepn(D):.2f} |D|={abs(D)}" if D else "det=0"))
