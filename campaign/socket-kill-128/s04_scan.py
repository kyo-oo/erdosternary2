#!/usr/bin/env python3
# S04 part 3 — marginal sep scans (final)
import math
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
def exp3_3x(x, WM):
    M = 3**WM; s = 1 % M
    f2 = 1; v = 0
    for k in range(1, 2*WM + 3):
        t = k
        while t % 3 == 0: t //= 3; v += 1
        f2 = (f2 * t) % M
        if k - v < WM:
            s = (s + pow(x % M, k, M) * pow(3, k - v, M) * inv(f2, M)) % M
    return s

# ---- E-grid scan: rows = first n clean numbers, cols Phi_1..Phi_n ----
print("=== E-grid (rows first-n clean, cols j=1..n): n, v3, log3|D|, sep ===")
E = E_list(12)
seps = []
for n in range(4, 15):
    rows = []
    for e in E[1:n+1]:
        v = exp3_3x(e, n + 2)
        rows.append([(v//3**j) % 3 for j in range(1, n+1)])
    D = bareiss(rows)
    if D == 0:
        print(f"n={n}: det=0"); seps.append(None); continue
    print(f"n={n}: v3={v3(D)} log3={l3(D):.2f} sep={sepn(D):.2f} |D|={abs(D)}")
    seps.append(sepn(D))
ok = [(n, s) for n, s in zip(range(4, 15), seps) if s is not None]
if len(ok) > 2:
    (n1, s1), (n2, s2) = ok[0], ok[-1]
    print(f"marginal sep/order over n={n1}..{n2}: {(s2-s1)/(n2-n1):.3f}")

# ---- window scan n = 4..16 (branch 12 mod 81 survivors, shifted cols) ----
print("\n=== window scan (branch-12 survivors, cols j=5..4+n) ===")
K = 15; MK = 3**K; uK = ustar % MK
surv = []; r = 0
for j in range(1, 200001):
    r = (r + uK) % MK
    d = 0; x = r
    while x % 3 <= 1 and d < K: x //= 3; d += 1
    if d >= 8: surv.append(j)
win = sorted(j for j in surv if j % 81 == 12)[:16]
for n in range(4, 17):
    WM = n + 6
    rows = []
    for m in win[:n]:
        v = pow(4, m, 3**WM)
        rows.append([(v//3**j) % 3 for j in range(5, 5+n)])
    D = bareiss(rows)
    Vn = vdm(win[:n])
    if D == 0:
        print(f"n={n}: det=0 | VdM sep={sepn(Vn):.2f}"); continue
    print(f"n={n}: v3={v3(D)} log3={l3(D):.2f} sep={sepn(D):.2f} | VdM sep={sepn(Vn):.2f} surplus={sepn(D)-sepn(Vn):+.1f}")

# ---- B3 extended: w=6 (n=63) ----
print("\n=== B3 census w=6 (n=63) ===")
w = 6; n = 2**w - 1
rows = []
for e in E_list(w):
    if e == 0: continue
    v = exp3_3x(e, n + 2)
    rows.append([(v//3**j) % 3 for j in range(1, n+1)])
D = bareiss(rows)
print(f"w={w} n={n}: " + (f"v3={v3(D)} log3={l3(D):.2f} sep={sepn(D):.2f}" if D else "det=0"))
prev = (31, -27.69)
if D:
    print(f"dsep/dn n=31->63: {(sepn(D)-prev[1])/(n-31):.3f}/order")

# ---- ladder: rebuild with proper depths (one per depth 4..15), n=4..8 ----
print("\n=== ladder (one survivor per depth), n scan ===")
byd = {}
r = 0
for j in range(1, 200001):
    r = (r + uK) % MK
    d = 0; x = r
    while x % 3 <= 1 and d < K: x //= 3; d += 1
    if d >= 4 and d not in byd: byd[d] = j
ladder = [byd[d] for d in sorted(byd)]
print("ladder:", ladder)
for n in [4, 6, 8]:
    if n > len(ladder): break
    WM = n + 2
    rows = []
    for m in ladder[:n]:
        v = pow(4, m, 3**WM)
        rows.append([(v//3**j) % 3 for j in range(1, n+1)])
    D = bareiss(rows); Vn = vdm(ladder[:n])
    s = f"v3={v3(D)} log3={l3(D):.2f} sep={sepn(D):.2f}" if D else "det=0"
    print(f"n={n}: Phi {s} | VdM sep={sepn(Vn):.2f}")
