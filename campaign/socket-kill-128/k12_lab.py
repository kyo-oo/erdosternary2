#!/usr/bin/env python3
# K12 — Z2 lab run 2: the IFS Vandermonde law (twin rider calibration + Z3 port checks)
import time
from math import log2

def vp(x, p):
    if x == 0: return 1 << 30
    x = abs(x); v = 0
    while x % p == 0: x //= p; v += 1
    return v

LOG2P = {2: 1.0, 3: 1.0/log2(3)}
def grid_measure(pts, p):
    n = len(pts)
    diffs = [pts[b]-pts[a] for a in range(n) for b in range(a+1, n)]
    assert all(d != 0 for d in diffs), "degenerate grid"
    v = sum(vp(d, p) for d in diffs)
    sz = sum(log2(abs(d)) for d in diffs) * LOG2P[p]   # log_p |Delta|
    return v, sz, v - sz, diffs

def cantor_ints(k, base):
    L = [0]
    for i in range(k): L = L + [x + base**i for x in L]
    return L

# ---------- Z2 soul: u2 = log2(9)/8 = log(1+8)/8 ----------
def u2_soul(P):
    Pw = P + 3; M = 1 << Pw; S = 0; j = 1
    while True:
        vj = (j & -j).bit_length() - 1
        e = 3*j - vj
        if e >= Pw: break
        t = (1 << e) * pow(j >> vj, -1, M) % M
        S = (S + (t if j & 1 else -t)) % M
        j += 1
    assert S % 8 == 0
    return S >> 3

P2 = 40
u2 = u2_soul(P2)
t2 = pow(u2, -1, 1 << P2)
assert u2 % 16 == 13 and (t2*u2) % (1 << P2) == 1
d4 = []; x = u2
for _ in range(10): d4.append(x & 3); x >>= 2
print("u2%16 =", u2 % 16, "(M15:13); base4 LSB:", "".join(map(str,d4)), "(M15:1330223201...)")

# ---------- E1/E2: FIXED-address twin rider grids ----------
D6 = [0,1,4,5,16,17]; D8 = D6 + [20,21]
# plateau curiosity check: diffs at k=9 vs k=10
for k in (9, 10):
    mod = 4**k; tk = t2 % mod
    ds = sorted([((tk*D6[b]%mod)-(tk*D6[a]%mod)) for a in range(6) for b in range(a+1,6)])
    print(f"k={k} 6pt diffs sum={sum(abs(d) for d in ds)}")
print("\n== FIXED twin rider grids, t=u2^-1 (k, n, v2, log2|D|, sep) ==")
for k in range(4, 13):
    mod = 4**k; tk = t2 % mod
    row = []
    for name, Ds in (("6pt", D6), ("8pt", D8)):
        pts = [(tk*D) % mod for D in Ds]
        v, sz, sep, _ = grid_measure(pts, 2)
        row.append(f"{name} v2={v} log2={sz:9.3f} sep={sep:9.3f}")
    print(f"k={k:2d}  " + " | ".join(row))
# pairwise law receipt at k=12: v2(x_a-x_b) = 2*i0(a,b)
mod = 4**12; tk = t2 % mod
pts = [(tk*D) % mod for D in D6]
_, _, _, dfs = grid_measure(pts, 2)
i0s = []
for a in range(6):
    for b in range(a+1, 6):
        Da, Db = D6[a], D6[b]; i0 = 0
        while (Da >> 2*i0) % 4 == (Db >> 2*i0) % 4: i0 += 1
        i0s.append(2*i0)
print("pairwise v2 vs 2*i0 (k=12):", [vp(d,2) for d in dfs], "vs", i0s,
      "=> SUM", sum(vp(d,2) for d in dfs))

# ---------- E5: MATCHED-DEPTH grids (window [k-3,k)) ----------
print("\n== MATCHED-DEPTH (window [k-3,k)): v2 slope n(n-1), sep frozen ==")
for name, Ds in (("6pt", D6), ("8pt", D8)):
    n = len(Ds)
    for k in range(4, 13):
        mod = 4**k; tk = t2 % mod
        pts = [(tk * (D * 4**(k-3))) % mod for D in Ds]
        v, sz, sep, _ = grid_measure(pts, 2)
        print(f"{name} k={k:2d} v2={v:5d} pred={2*sum(1 for _ in range(0))+ (n*(n-1))*(k-3) + (16 if n==6 else 32):5d} log2={sz:9.3f} sep={sep:8.3f}")
# frozen-sep constant from t mod 64
t64 = t2 % 64
rs = [(t64*D) % 64 for D in D6]
pred6 = -sum(log2(abs(rs[b]-rs[a]) >> vp(rs[b]-rs[a], 2)) for a in range(6) for b in range(a+1,6))
rs8 = [(t64*D) % 64 for D in D8]
pred8 = -sum(log2(abs(rs8[b]-rs8[a]) >> vp(rs8[b]-rs8[a], 2)) for a in range(8) for b in range(a+1,8))
print(f"predicted frozen sep: 6pt {pred6:.3f}  8pt {pred8:.3f}  (t mod 64 = {t64})")

# ---------- E3: FULL level-k grids ----------
print("\n== FULL grids n=2^k: v2 vs law n(n-1-log2 n); extrapolation ==")
for k in range(2, 11):
    t0 = time.time()
    mod = 4**k; tk = t2 % mod
    Ds = cantor_ints(k, 4); n = len(Ds)
    pts = [(tk*D) % mod for D in Ds]
    v, sz, sep, _ = grid_measure(pts, 2)
    law = n*(n-1-k)
    print(f"k={k:2d} n={n:5d} v2={v:8d} law={law:8d} log2={sz:12.3f} sep={sep:14.3f} "
          f"sep/(n^2 log2n)={sep/(n*n*k):.3f} [{time.time()-t0:.1f}s]")

# ---------- receipts: streams ARE addresses; composition fixed points ----------
mod = 4**12; tk = t2 % mod
assert all(((tk*D) % mod)*u2 % mod == D for D in D8)
print("\nreceipt: x*u2 == D (stream IS address) for all 8 points at k=12: OK")
mod = 4**8; tk = t2 % mod
unit = pow((1-4**8) % mod, -1, mod)
v1 = grid_measure([(tk*D) % mod for D in D6], 2)[0]
v2c = grid_measure([(tk*D*unit) % mod for D in D6], 2)[0]
print("composition-fixed-point grid (x/(1-4^k)) v2:", v2c, "== attractor grid v2:", v1, "(unit rescale)")

# ---------- E4: Z3 PORT CHECKS ----------
print("\n== Z3 PORT: war IFS full grids (p=3,s=1,t=u*^-1) ==")
PREC = 18; M3 = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M3) * pow(k2, -1, M3) % M3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k%2==1 else -1)) % M3; k += 1
ustar = L4 // 3
assert ustar % 2187 == 664
t3 = pow(ustar, -1, M3)
for d in range(2, 6):
    mod = 3**d; td = t3 % mod
    Ds = cantor_ints(d, 3); n = len(Ds)
    pts = [(td*D) % mod for D in Ds]
    v, sz, sep, _ = grid_measure(pts, 3)
    print(f"d={d} n={n:3d} v3={v:5d} law={n*(n-1-d)//2:5d} log3={sz:9.3f} sep={sep:9.3f}")
print("\nrandom-address law check (10 random 12-bit addresses, 10 pts):")
import random
random.seed(7)
RA = random.sample(range(1 << 24), 10)  # use as bit-addresses -> D via base-4 digits? use raw ints as D (digits 0..3!)
# instead: random {0,1}-digit base-4 addresses
def randD(m):
    return sum(((random.getrandbits(1)) << (2*i)) for i in range(m))
RA = [randD(12) for _ in range(10)]
RA = list(dict.fromkeys(RA))
mod = 4**12; tk = t2 % mod
pts = [(tk*D) % mod for D in RA]
v, sz, sep, _ = grid_measure(pts, 2)
Si0 = 0
for a in range(len(RA)):
    for b in range(a+1, len(RA)):
        i0 = 0
        while (RA[a] >> 2*i0) % 4 == (RA[b] >> 2*i0) % 4: i0 += 1
        Si0 += 2*i0
print(f"n={len(RA)} v2={v} 2*Sum(i0)={Si0} match={v==Si0}")

print("\nwar rider receipt (M12 C3): k, v3, log3|D|, sep:")
inv2u = pow(2*ustar % 3**12, -1, 3**12)
ms = [1,-1,5,-5,7,-7]
for k in range(4, 11):
    pts = [((m % 3**k) * (inv2u % 3**k)) % 3**k for m in ms]
    v, sz, sep, _ = grid_measure(pts, 3)
    print(f"k={k:2d} v3={v} log3={sz:8.3f} sep={sep:9.3f}")
print("\nwar FIXED 6-grid {0,1,3,4,9,10} (t=u*^-1): v3=8 k-invariant?")
Dw6 = [0,1,3,4,9,10]
for d in range(4, 11):
    mod = 3**d; td = t3 % mod
    pts = [(td*D) % mod for D in Dw6]
    v, sz, sep, _ = grid_measure(pts, 3)
    print(f"d={d:2d} v3={v} log3={sz:8.3f} sep={sep:9.3f}")
print("\nwar MATCHED-DEPTH 6-grid (window [d-3,d)): v3 slope 15, sep frozen?")
for d in range(4, 11):
    mod = 3**d; td = t3 % mod
    pts = [(td * (D*3**(d-3))) % mod for D in Dw6]
    v, sz, sep, _ = grid_measure(pts, 3)
    print(f"d={d:2d} v3={v:4d} pred={8+15*(d-3):4d} log3={sz:8.3f} sep={sep:8.3f}")
t27 = t3 % 27
rs = [(t27*D) % 27 for D in Dw6]
from math import log
predw = -sum(log(abs(rs[b]-rs[a]) // 3**vp(rs[b]-rs[a], 3), 3) for a in range(6) for b in range(a+1,6))
print(f"predicted frozen war sep (from t3 mod 27): {predw:.3f}")
# and the exact level-3 fixed 6-grid sep (shift-invariance says equal to matched sep at all d)
mod = 27; td = t3 % 27
v3l, szl, sepl, _ = grid_measure([(td*D) % mod for D in Dw6], 3)
print(f"war level-3 fixed 6-grid: v3={v3l} log3={szl:.3f} sep={sepl:.3f}")
