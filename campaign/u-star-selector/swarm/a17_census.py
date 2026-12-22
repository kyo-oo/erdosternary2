#!/usr/bin/env python3
# A17 — CLEAN-DEPTH CENSUS: rho(j) = first dirty digit of j*u* , j <= 10^7.
# Method: survivor cascade on residue classes A_d = u*^-1 * Cantor_d mod 3^d
#   (2^d classes; j clean through d <=> j mod 3^d in A_d), seeded at d0=15 (3^15 > 10^7),
#   then digit checks. Brute-force cross-validation on j <= 10^5 (and base-15 set equality).
# Also: per-decade records (growth law vs log_{3/2} N), |S_d| decay vs N*(2/3)^d,
# exact low-depth distribution via class counting, mirror laws (j vs -j, t≡1 mod 3).
from math import log

D = 64
M3 = 3**D
U = 1
for r in range(D-1):
    U = (U + 3**(r+1)*U*U + 3**(2*r+1)*U*U*U) % M3   # u* mod 3^D
assert U % 243 == 178

def rho_of(x, maxd=D):
    t = x*U
    for d in range(maxd):
        if t % 3 == 2: return d
        t //= 3
    return maxd

def v3(n):
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v

# ---------- brute force j <= 10^5 ----------
NB = 10**5
bf = [rho_of(j) for j in range(1, NB+1)]
rec, recj = 0, 0
for idx, r in enumerate(bf):
    if r > rec: rec, recj = r, idx+1
print(f"[BF] j<=1e5: record rho={rec} at j={recj}")

# ---------- cascade: A_15 classes ----------
d0 = 15; Md0 = 3**d0
v15 = pow(U % Md0, -1, Md0)
C = [0]
for d in range(d0): C = C + [c + 3**d for c in C]        # Cantor numbers < 3^15
assert len(C) == 2**d0
A15 = sorted({(c*v15) % Md0 for c in C})
assert len(A15) == 2**d0
N7 = 10**7
S = [j for j in A15 if 1 <= j <= N7]
print(f"[CASC] base d=15: |A_15|={len(A15)}, survivors<=1e7: {len(S)} (heuristic 1e7*(2/3)^15={N7*(2/3)**15:.0f})")
# cross-validate cascade base vs brute force: every j<=1e5 with rho>=15 must be in S
assert all((j in set(S)) == (bf[j-1] >= 15) for j in range(1, NB+1)), "base mismatch"
print("[CASC] base-15 set == brute-force survivors (j<=1e5): True")

# ---------- cascade loop ----------
sizes = {15: len(S)}
rec_surv = list(S)
d = 15
while S and d < D-2:
    nxt = []
    mask = 3**(d+1)
    for j in S:
        if ((j*U) % mask // 3**d) <= 1: nxt.append(j)
    S = nxt; d += 1
    sizes[d] = len(S)
print(f"[CASC] depth -> count: " + " ".join(f"{k}:{v}" for k, v in sorted(sizes.items())))
last_d = max(sizes)
Sfinal = S
print(f"[CASC] deepest nonempty depth: {last_d}; final survivors: {Sfinal[:10]}")

# records per decade
print("[REC] decade records (all j, incl 3|j):")
for k in range(2, 8):
    N = 10**k
    best = 0; bj = None
    # rho_max(N) = max{d: S_d cap [1,N] nonempty}; rebuild survivor lists
    cur = [j for j in A15 if 1 <= j <= N]
    dd = 15
    while cur and dd < D-2:
        m = 3**(dd+1)
        cur = [j for j in cur if ((j*U) % m // 3**dd) <= 1]
        if cur: best, bj = dd+1, cur[0] if cur else None; dd += 1
        else: break
    # note: 'best' now = deepest d with survivor; the record rho = that d (first dirty at d)
    print(f"   N=1e{k}: rho_max={best} at j~{bj}; log_(3/2) N = {k*2.302585/0.405465:.2f}")

# record holder at 1e7 with exact rho
if Sfinal:
    jr = min(Sfinal)
    print(f"[REC] 1e7-record j={jr} rho={rho_of(jr)}")
# exact rho for the deepest few
deep = sorted(Sfinal)[:5]
for j in deep: print(f"   deep survivor j={j} rho={rho_of(j)}")

# ---------- growth fit: slope of rho_max(10^k) vs k ----------
import numpy as np
xs, ys = [], []
for k in range(2, 8):
    N = 10**k
    cur = [j for j in A15 if 1 <= j <= N]; dd = 15; best = 15 if cur else 0
    while cur and dd < D-2:
        m = 3**(dd+1)
        cur = [j for j in cur if ((j*U) % m // 3**dd) <= 1]
        if cur: best = dd+1
        dd += 1
    xs.append(k); ys.append(best)
slope = np.polyfit(xs, ys, 1)[0]
print(f"[FIT] rho_max(10^k), k=2..7: {ys}; linear slope={slope:.3f} (predicted ln10/ln(3/2)={2.302585/0.405465:.3f})")

# ---------- |S_d| decay ratios (structure factor) ----------
print("[STRUCT] d, |S_d|, N*(2/3)^d, ratio:")
for d in sorted(sizes):
    pred = N7*(2/3)**d
    if pred > 0.5:
        print(f"   {d}: {sizes[d]:6d}  {pred:9.0f}  {sizes[d]/pred:.3f}")

# ---------- exact low-depth distribution via class counting (rho <= 14) ----------
N = N7
prev_cnt = N  # all j in [1,N]
print("[DIST] rho=j -> count (class-exact for <=14, cascade for 15+):")
Ad_next = A15
for r in range(1, 15):
    # A_r classes:
    Mr = 3**r; vr = pow(U % Mr, -1, Mr)
    Cr = [0]
    for dd in range(r): Cr = Cr + [c + 3**dd for c in Cr]
    Ar = sorted({(c*vr) % Mr for c in Cr})
    cnt_r = sum((N - a)//Mr + 1 for a in Ar if a <= N)
    print(f"   rho={r}: {cnt_r - prev_cnt if r>1 else cnt_r - prev_cnt}")
    prev_cnt = cnt_r
# rho >= 15 count from cascade
print(f"   rho=15+: {sizes[16] if 16 in sizes else 0} (S_16 count) etc.")
